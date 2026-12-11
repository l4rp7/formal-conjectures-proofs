// Independent exact verifier v2 for Erdős Problem #301 divisor-block profiles F_M(t).
// Uses precomputed 2-term Egyptian-fraction conflict bitmasks (u128), C++17 std::thread
// dynamic work-stealing, and explicit witness emission at every F-increment checkpoint.
#include <iostream>
#include <fstream>
#include <sstream>
#include <vector>
#include <cstdint>
#include <algorithm>
#include <chrono>
#include <cstring>
#include <numeric>
#include <atomic>
#include <thread>
#include <mutex>
#include <map>

using u128 = unsigned __int128;

struct IndepSolver {
    int K;
    uint64_t L;
    size_t nw;
    std::vector<uint64_t> divs;
    std::vector<uint64_t> w;
    std::vector<std::vector<int>> conflict_a;

    void init(uint64_t M, uint64_t max_t) {
        divs.clear();
        for (uint64_t d = 1; d * d <= M; ++d) {
            if (M % d == 0) {
                divs.push_back(d);
                if (d * d != M) divs.push_back(M / d);
            }
        }
        std::sort(divs.begin(), divs.end());
        if (max_t > 0) {
            while (!divs.empty() && divs.back() > max_t) divs.pop_back();
        }
        K = (int)divs.size();
        L = 1;
        for (uint64_t d : divs) L = std::lcm(L, d);
        w.resize(K);
        for (int i = 0; i < K; ++i) w[i] = L / divs[i];
        nw = (size_t)(L >> 6) + 1;

        conflict_a.assign(K * K, {});
        for (int i = 0; i < K; ++i) {
            for (int j = i + 1; j < K; ++j) {
                uint64_t s = w[i] + w[j];
                if (s > L) continue;
                auto it = std::lower_bound(w.begin(), w.begin() + i, s, std::greater<uint64_t>());
                if (it != w.begin() + i && *it == s) {
                    int a = (int)(it - w.begin());
                    conflict_a[i * K + j].push_back(a);
                    conflict_a[j * K + i].push_back(a);
                }
            }
        }
    }

    static inline bool get_bit(const uint64_t* buf, uint64_t pos) {
        return (bool)((buf[pos >> 6] >> (pos & 63)) & 1ULL);
    }

    static inline void shift_or64(const uint64_t* __restrict__ src, uint64_t* __restrict__ dst,
                                  uint64_t shift, uint64_t cur_limit, uint64_t max_w, size_t nw) {
        size_t s_hi = (size_t)(cur_limit >> 6);
        uint64_t new_lim = std::min(max_w, cur_limit + shift);
        size_t d_hi = (size_t)(new_lim >> 6);
        std::memcpy(dst, src, (s_hi + 1) * sizeof(uint64_t));
        if (d_hi > s_hi) std::memset(dst + s_hi + 1, 0, (d_hi - s_hi) * sizeof(uint64_t));
        if (shift > max_w) return;

        size_t sw = (size_t)(shift >> 6);
        unsigned sb = (unsigned)(shift & 63);
        if (sb == 0) {
            size_t end = std::min(d_hi, s_hi + sw);
            for (size_t i = sw; i <= end; ++i) dst[i] |= src[i - sw];
        } else {
            unsigned rsb = 64 - sb;
            if (sw <= d_hi) dst[sw] |= (src[0] << sb);
            size_t end1 = std::min(d_hi, s_hi + sw);
            for (size_t i = sw + 1; i <= end1; ++i) {
                size_t s = i - sw;
                dst[i] |= (src[s] << sb) | (src[s - 1] >> rsb);
            }
            if (end1 + 1 <= d_hi && end1 + 1 - sw - 1 <= s_hi) {
                size_t i = end1 + 1;
                dst[i] |= (src[i - sw - 1] >> rsb);
            }
        }
        if (d_hi == nw - 1) {
            unsigned rem = (unsigned)(max_w & 63);
            if (rem < 63) dst[d_hi] &= ((1ULL << (rem + 1)) - 1ULL);
        }
    }

    struct WorkerState {
        const IndepSolver* S;
        const int* F;
        int target;
        std::atomic<bool>* found;
        uint64_t nodes;
        std::vector<int> sel;
        std::vector<int> wit;
        std::vector<uint64_t> stack;

        void recurse(int idx, int sz, int depth, uint64_t csum, u128 blocked2) {
            if ((nodes & 2047ULL) == 0 && found->load(std::memory_order_relaxed)) return;
            ++nodes;
            if (sz == target) {
                bool exp = false;
                if (found->compare_exchange_strong(exp, true)) wit = sel;
                return;
            }
            if (idx < 0) return;
            int need = target - sz;
            if (F[idx] < need) return;

            const uint64_t* dp = &stack[(size_t)depth * S->nw];
            int avail = 0;
            int first_ok = -1;
            for (int j = idx; j >= 0; --j) {
                if (avail + F[j] < need) return;
                bool blk = ((blocked2 >> j) & (u128)1) != 0;
                if (!blk && S->w[j] <= csum) blk = get_bit(dp, S->w[j]);
                if (!blk) {
                    if (first_ok < 0) first_ok = j;
                    ++avail;
                    if (avail >= need) break;
                }
            }
            if (avail < need) return;
            idx = first_ok;

            u128 next_blk2 = blocked2;
            for (int prev : sel) {
                for (int a : S->conflict_a[idx * S->K + prev]) {
                    next_blk2 |= ((u128)1 << a);
                }
            }
            shift_or64(dp, &stack[(size_t)(depth + 1) * S->nw], S->w[idx], csum, S->L, S->nw);
            sel.push_back(idx);
            recurse(idx - 1, sz + 1, depth + 1, std::min(S->L, csum + S->w[idx]), next_blk2);
            sel.pop_back();
            if (found->load(std::memory_order_relaxed)) return;

            if (idx > 0 && F[idx - 1] >= need) {
                recurse(idx - 1, sz, depth, csum, blocked2);
            }
        }
    };

    struct Job {
        int idx, sz;
        uint64_t csum;
        u128 blk2;
        std::vector<int> sel;
    };

    void make_jobs(int idx, int sz, int depth, int max_d, uint64_t csum, u128 blk2,
                   int target, const std::vector<int>& F, std::vector<int>& sel,
                   std::vector<uint64_t>& st, std::vector<Job>& jobs, bool& early, std::vector<int>& ewit) {
        if (early) return;
        if (sz == target) { early = true; ewit = sel; return; }
        if (idx < 0) return;
        int need = target - sz;
        if (F[idx] < need) return;

        const uint64_t* dp = &st[(size_t)depth * nw];
        int avail = 0, first_ok = -1;
        for (int j = idx; j >= 0; --j) {
            if (avail + F[j] < need) return;
            bool blk = ((blk2 >> j) & (u128)1) != 0;
            if (!blk && w[j] <= csum) blk = get_bit(dp, w[j]);
            if (!blk) {
                if (first_ok < 0) first_ok = j;
                ++avail;
                if (avail >= need) break;
            }
        }
        if (avail < need) return;
        idx = first_ok;

        if (depth >= max_d) {
            jobs.push_back({idx, sz, csum, blk2, sel});
            return;
        }

        u128 nblk2 = blk2;
        for (int prev : sel) {
            for (int a : conflict_a[idx * K + prev]) nblk2 |= ((u128)1 << a);
        }
        shift_or64(dp, &st[(size_t)(depth + 1) * nw], w[idx], csum, L, nw);
        sel.push_back(idx);
        make_jobs(idx - 1, sz + 1, depth + 1, max_d, std::min(L, csum + w[idx]), nblk2,
                  target, F, sel, st, jobs, early, ewit);
        sel.pop_back();
        if (early) return;

        if (idx > 0 && F[idx - 1] >= need) {
            make_jobs(idx - 1, sz, depth, max_d, csum, blk2, target, F, sel, st, jobs, early, ewit);
        }
    }

    bool search_exact(int i, int target, const std::vector<int>& F, std::vector<int>& out_wit, uint64_t& out_nodes) {
        std::vector<uint64_t> st(10 * nw, 0);
        st[0] = 1ULL;
        shift_or64(&st[0], &st[nw], w[i], 0, L, nw);
        std::vector<int> sel = {i};
        std::vector<Job> jobs;
        bool early = false;
        std::vector<int> ewit;
        make_jobs(i - 1, 1, 1, 6, std::min(L, w[i]), (u128)0, target, F, sel, st, jobs, early, ewit);
        if (early) { out_wit = ewit; out_nodes = 0; return true; }

        std::atomic<bool> found(false);
        std::atomic<size_t> next_job(0);
        std::atomic<uint64_t> tot_nodes(0);
        std::mutex wit_mtx;
        std::vector<int> best_wit;

        int nthreads = std::max(1u, std::thread::hardware_concurrency());
        std::vector<std::thread> pool;
        for (int t = 0; t < nthreads; ++t) {
            pool.emplace_back([&]() {
                WorkerState ws;
                ws.S = this;
                ws.F = F.data();
                ws.target = target;
                ws.found = &found;
                ws.nodes = 0;
                ws.stack.assign((size_t)(K + 2) * nw, 0);
                while (!found.load(std::memory_order_relaxed)) {
                    size_t jid = next_job.fetch_add(1, std::memory_order_relaxed);
                    if (jid >= jobs.size()) break;
                    const Job& jb = jobs[jid];
                    std::memset(&ws.stack[0], 0, nw * sizeof(uint64_t));
                    ws.stack[0] = 1ULL;
                    uint64_t csum = 0;
                    int d = 0;
                    for (int sidx : jb.sel) {
                        shift_or64(&ws.stack[(size_t)d * nw], &ws.stack[(size_t)(d + 1) * nw], w[sidx], csum, L, nw);
                        csum = std::min(L, csum + w[sidx]);
                        ++d;
                    }
                    ws.sel = jb.sel;
                    ws.recurse(jb.idx, jb.sz, d, csum, jb.blk2);
                }
                tot_nodes.fetch_add(ws.nodes, std::memory_order_relaxed);
                if (!ws.wit.empty()) {
                    std::lock_guard<std::mutex> lk(wit_mtx);
                    if (best_wit.empty()) best_wit = ws.wit;
                }
            });
        }
        for (auto& th : pool) th.join();
        out_nodes = tot_nodes.load();
        if (found.load()) { out_wit = best_wit; return true; }
        return false;
    }

    void run(uint64_t M, uint64_t max_t, const std::string& resume_file) {
        auto t0 = std::chrono::steady_clock::now();
        init(M, max_t);
        std::vector<int> F(K, 0);
        std::map<uint64_t, std::string> loaded_lines;
        std::map<uint64_t, int> loaded_F;
        if (!resume_file.empty() && resume_file != "-") {
            std::ifstream fin(resume_file);
            std::string line;
            while (std::getline(fin, line)) {
                if (line.rfind("PROF ", 0) == 0) {
                    std::istringstream iss(line);
                    std::string tag;
                    uint64_t d;
                    int fv, hv;
                    iss >> tag >> d >> fv >> hv;
                    loaded_F[d] = fv;
                    loaded_lines[d] = line;
                }
            }
        }

        int start_i = 0;
        for (int i = 0; i < K; ++i) {
            if (loaded_F.count(divs[i])) {
                F[i] = loaded_F[divs[i]];
                std::cout << loaded_lines[divs[i]] << "\n";
                start_i = i + 1;
            } else {
                break;
            }
        }
        std::cout << std::flush;

        std::vector<int> prev_wit;
        for (int i = start_i; i < K; ++i) {
            auto ti0 = std::chrono::steady_clock::now();
            uint64_t nodes = 0;
            bool grew = false;
            if (i == 0) {
                F[0] = 1;
                prev_wit = {0};
                grew = true;
            } else {
                bool ok = false;
                if ((int)prev_wit.size() == F[i - 1]) {
                    std::vector<int> cand = prev_wit;
                    cand.push_back(i);
                    std::sort(cand.begin(), cand.end());
                    std::vector<uint64_t> b0(nw, 0), b1(nw, 0);
                    b0[0] = 1ULL;
                    uint64_t csum = 0;
                    ok = true;
                    for (int p = (int)cand.size() - 1; p >= 0; --p) {
                        uint64_t wp = w[cand[p]];
                        if (wp <= csum && get_bit(b0.data(), wp)) { ok = false; break; }
                        if (p > 0) {
                            shift_or64(b0.data(), b1.data(), wp, csum, L, nw);
                            b0.swap(b1);
                            csum = std::min(L, csum + wp);
                        }
                    }
                    if (ok) {
                        F[i] = F[i - 1] + 1;
                        prev_wit = cand;
                        grew = true;
                    }
                }
                if (!ok) {
                    std::vector<int> wit;
                    if (search_exact(i, F[i - 1] + 1, F, wit, nodes)) {
                        F[i] = F[i - 1] + 1;
                        prev_wit = wit;
                        grew = true;
                    } else {
                        F[i] = F[i - 1];
                    }
                }
            }
            auto ti1 = std::chrono::steady_clock::now();
            double dt = std::chrono::duration<double>(ti1 - ti0).count();
            int h = (i + 1) - F[i];
            std::cout << "PROF " << divs[i] << " " << F[i] << " " << h << " # dt=" << dt << "s nodes=" << nodes;
            if (grew) {
                std::vector<uint64_t> wd;
                for (int idx : prev_wit) wd.push_back(divs[idx]);
                std::sort(wd.begin(), wd.end());
                std::cout << " WIT=[";
                for (size_t k = 0; k < wd.size(); ++k) {
                    if (k) std::cout << ",";
                    std::cout << wd[k];
                }
                std::cout << "]";
            }
            std::cout << "\n" << std::flush;
        }
        auto t1 = std::chrono::steady_clock::now();
        std::cout << "DONE M=" << M << " L=" << L << " K=" << K << " final_F=" << F[K - 1] << " final_h=" << (K - F[K - 1])
                  << " total=" << std::chrono::duration<double>(t1 - t0).count() << "s\n";
    }
};

int main(int argc, char** argv) {
    uint64_t M = (argc > 1) ? std::stoull(argv[1]) : 5040;
    uint64_t max_t = (argc > 2) ? std::stoull(argv[2]) : 0;
    std::string resume = (argc > 3) ? argv[3] : "";
    IndepSolver s;
    s.run(M, max_t, resume);
    return 0;
}
