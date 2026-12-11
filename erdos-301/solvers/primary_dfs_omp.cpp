// Primary OpenMP exact branch-and-bound bitset-DP solver for Erdős Problem #301.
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
#include <map>
#include <omp.h>

struct SolverCtx {
    int K;
    size_t num_words;
    uint64_t max_w;
    int target_size;
    const uint64_t* w;
    const int* F_ub;
    std::atomic<bool>* found_flag;
    uint64_t nodes_visited;
    std::vector<int> cur_sel;
    std::vector<int> witness;
    std::vector<uint64_t> dp_stack;

    inline bool test_bit(const uint64_t* dp, uint64_t pos) const {
        return (dp[pos >> 6] >> (pos & 63)) & 1ULL;
    }

    inline void shift_or(const uint64_t* __restrict__ src, uint64_t* __restrict__ dst, uint64_t shift, uint64_t cur_limit) const {
        size_t src_hi = cur_limit >> 6;
        uint64_t new_limit = std::min(max_w, cur_limit + shift);
        size_t dst_hi = new_limit >> 6;

        std::memcpy(dst, src, (src_hi + 1) * sizeof(uint64_t));
        if (dst_hi > src_hi) {
            std::memset(dst + src_hi + 1, 0, (dst_hi - src_hi) * sizeof(uint64_t));
        }
        if (shift > max_w) return;

        size_t sw = shift >> 6;
        unsigned sb = shift & 63;
        if (sb == 0) {
            size_t end = std::min(dst_hi, src_hi + sw);
            for (size_t i = sw; i <= end; ++i) dst[i] |= src[i - sw];
        } else {
            unsigned rsb = 64 - sb;
            if (sw <= dst_hi) dst[sw] |= (src[0] << sb);
            size_t end1 = std::min(dst_hi, src_hi + sw);
            for (size_t i = sw + 1; i <= end1; ++i) {
                size_t s = i - sw;
                dst[i] |= (src[s] << sb) | (src[s - 1] >> rsb);
            }
            if (end1 + 1 <= dst_hi && end1 + 1 - sw - 1 <= src_hi) {
                size_t i = end1 + 1;
                dst[i] |= (src[i - sw - 1] >> rsb);
            }
        }
        if (dst_hi == num_words - 1) {
            uint64_t rem = max_w & 63;
            if (rem < 63) dst[dst_hi] &= ((1ULL << (rem + 1)) - 1ULL);
        }
    }

    void dfs(int idx, int cur_size, int depth, uint64_t cur_sum) {
        if ((nodes_visited & 1023ULL) == 0 && found_flag->load(std::memory_order_relaxed)) return;
        ++nodes_visited;
        if (cur_size == target_size) {
            bool expected = false;
            if (found_flag->compare_exchange_strong(expected, true)) witness = cur_sel;
            return;
        }
        if (idx < 0) return;
        int need = target_size - cur_size;
        if (F_ub[idx] < need) return;

        const uint64_t* dp = &dp_stack[depth * num_words];
        int avail = 0;
        int first_unblocked = -1;
        for (int j = idx; j >= 0; --j) {
            if (avail + F_ub[j] < need) return;
            if (w[j] > cur_sum || !test_bit(dp, w[j])) {
                if (first_unblocked < 0) first_unblocked = j;
                ++avail;
                if (avail >= need) break;
            }
        }
        if (avail < need) return;
        idx = first_unblocked;

        uint64_t* dp_next = &dp_stack[(depth + 1) * num_words];
        shift_or(dp, dp_next, w[idx], cur_sum);
        cur_sel.push_back(idx);
        dfs(idx - 1, cur_size + 1, depth + 1, std::min(max_w, cur_sum + w[idx]));
        cur_sel.pop_back();
        if (found_flag->load(std::memory_order_relaxed)) return;

        if (idx > 0 && F_ub[idx - 1] >= need) {
            dfs(idx - 1, cur_size, depth, cur_sum);
        }
    }
};

struct SplitTask {
    int idx;
    int cur_size;
    uint64_t cur_sum;
    std::vector<int> sel;
};

void gen_tasks(const SolverCtx& base, int idx, int cur_size, int depth, uint64_t cur_sum,
               int max_split_depth, std::vector<int>& sel, std::vector<uint64_t>& dp_stack,
               std::vector<SplitTask>& tasks, bool& found_early, std::vector<int>& early_wit) {
    if (found_early) return;
    if (cur_size == base.target_size) { found_early = true; early_wit = sel; return; }
    if (idx < 0) return;
    int need = base.target_size - cur_size;
    if (base.F_ub[idx] < need) return;

    const uint64_t* dp = &dp_stack[depth * base.num_words];
    int avail = 0, first_unblocked = -1;
    for (int j = idx; j >= 0; --j) {
        if (avail + base.F_ub[j] < need) return;
        if (base.w[j] > cur_sum || !base.test_bit(dp, base.w[j])) {
            if (first_unblocked < 0) first_unblocked = j;
            ++avail;
            if (avail >= need) break;
        }
    }
    if (avail < need) return;
    idx = first_unblocked;

    if (depth >= max_split_depth) {
        tasks.push_back({idx, cur_size, cur_sum, sel});
        return;
    }

    uint64_t* dp_next = &dp_stack[(depth + 1) * base.num_words];
    base.shift_or(dp, dp_next, base.w[idx], cur_sum);
    sel.push_back(idx);
    gen_tasks(base, idx - 1, cur_size + 1, depth + 1, std::min(base.max_w, cur_sum + base.w[idx]),
              max_split_depth, sel, dp_stack, tasks, found_early, early_wit);
    sel.pop_back();
    if (found_early) return;

    if (idx > 0 && base.F_ub[idx - 1] >= need) {
        gen_tasks(base, idx - 1, cur_size, depth, cur_sum,
                  max_split_depth, sel, dp_stack, tasks, found_early, early_wit);
    }
}

bool solve_target(int start_idx, int force_idx, int target_size,
                  const std::vector<uint64_t>& w, const std::vector<int>& F_ub,
                  std::vector<int>& out_wit, uint64_t& out_nodes) {
    int K = (int)w.size();
    uint64_t max_w = w[0];
    size_t num_words = (max_w >> 6) + 1;
    std::atomic<bool> found_flag(false);

    SolverCtx base;
    base.K = K; base.num_words = num_words; base.max_w = max_w;
    base.target_size = target_size; base.w = w.data(); base.F_ub = F_ub.data();
    base.found_flag = &found_flag;

    std::vector<uint64_t> init_stack(12 * num_words, 0);
    init_stack[0] = 1ULL;
    std::vector<int> sel;
    int init_idx = start_idx, init_size = 0, init_depth = 0;
    uint64_t init_sum = 0;

    if (force_idx >= 0) {
        base.shift_or(&init_stack[0], &init_stack[num_words], w[force_idx], 0);
        sel.push_back(force_idx);
        init_idx = force_idx - 1; init_size = 1; init_depth = 1;
        init_sum = std::min(max_w, w[force_idx]);
    }

    std::vector<SplitTask> tasks;
    bool found_early = false;
    std::vector<int> early_wit;
    gen_tasks(base, init_idx, init_size, init_depth, init_sum, init_depth + 5,
              sel, init_stack, tasks, found_early, early_wit);
    if (found_early) { out_wit = early_wit; out_nodes = 0; return true; }

    uint64_t total_nodes = 0;
    std::vector<int> best_wit;

    #pragma omp parallel reduction(+:total_nodes)
    {
        SolverCtx ctx = base;
        ctx.nodes_visited = 0;
        ctx.dp_stack.assign((K + 2) * num_words, 0);

        #pragma omp for schedule(dynamic, 1)
        for (size_t t = 0; t < tasks.size(); ++t) {
            if (found_flag.load(std::memory_order_relaxed)) continue;
            std::memset(&ctx.dp_stack[0], 0, num_words * sizeof(uint64_t));
            ctx.dp_stack[0] = 1ULL;
            uint64_t csum = 0;
            int d = 0;
            for (int sidx : tasks[t].sel) {
                ctx.shift_or(&ctx.dp_stack[d * num_words], &ctx.dp_stack[(d + 1) * num_words], w[sidx], csum);
                csum = std::min(max_w, csum + w[sidx]);
                ++d;
            }
            ctx.cur_sel = tasks[t].sel;
            ctx.dfs(tasks[t].idx, tasks[t].cur_size, d, csum);
        }
        total_nodes += ctx.nodes_visited;
        if (!ctx.witness.empty()) {
            #pragma omp critical
            { if (best_wit.empty()) best_wit = ctx.witness; }
        }
    }
    out_nodes = total_nodes;
    if (found_flag.load()) { out_wit = best_wit; return true; }
    return false;
}

int main(int argc, char** argv) {
    uint64_t M = (argc > 1) ? std::stoull(argv[1]) : 5040;
    uint64_t max_t = (argc > 2) ? std::stoull(argv[2]) : 0;
    std::string load_file = (argc > 3) ? argv[3] : "";

    auto t0 = std::chrono::steady_clock::now();
    std::vector<uint64_t> divs;
    for (uint64_t d = 1; d * d <= M; ++d) {
        if (M % d == 0) {
            divs.push_back(d);
            if (d * d != M) divs.push_back(M / d);
        }
    }
    std::sort(divs.begin(), divs.end());
    if (max_t > 0) while (!divs.empty() && divs.back() > max_t) divs.pop_back();
    int K = (int)divs.size();
    uint64_t L = 1;
    for (uint64_t d : divs) L = std::lcm(L, d);
    std::vector<uint64_t> w(K);
    for (int i = 0; i < K; ++i) w[i] = L / divs[i];

    std::vector<int> F(K, -1);
    std::map<uint64_t, int> loaded;
    if (!load_file.empty() && load_file != "-") {
        std::ifstream fin(load_file);
        std::string line;
        while (std::getline(fin, line)) {
            if (line.rfind("PROF ", 0) == 0) {
                std::istringstream iss(line);
                std::string tag; uint64_t d; int fv, hv;
                iss >> tag >> d >> fv >> hv;
                loaded[d] = fv;
            }
        }
    }

    int start_i = 0;
    for (int i = 0; i < K; ++i) {
        if (loaded.count(divs[i])) {
            F[i] = loaded[divs[i]];
            std::cout << "PROF " << divs[i] << " " << F[i] << " " << ((i + 1) - F[i]) << " # loaded\n";
            start_i = i + 1;
        } else break;
    }

    std::vector<int> prev_witness;
    for (int i = start_i; i < K; ++i) {
        auto ti0 = std::chrono::steady_clock::now();
        uint64_t nodes = 0;
        if (i == 0) {
            F[0] = 1; prev_witness = {0};
            std::cout << "PROF " << divs[0] << " 1 0\n";
            continue;
        }
        int prevF = F[i - 1];
        bool ok_fast = false;
        if ((int)prev_witness.size() == prevF) {
            std::vector<int> cand = prev_witness;
            cand.push_back(i);
            std::sort(cand.begin(), cand.end());
            size_t num_words = (w[0] >> 6) + 1;
            std::vector<uint64_t> b0(num_words, 0), b1(num_words, 0);
            b0[0] = 1ULL; uint64_t csum = 0;
            SolverCtx tmp; tmp.max_w = w[0]; tmp.num_words = num_words;
            ok_fast = true;
            for (int p = (int)cand.size() - 1; p >= 0; --p) {
                uint64_t wp = w[cand[p]];
                if (wp <= csum && tmp.test_bit(b0.data(), wp)) { ok_fast = false; break; }
                if (p > 0) {
                    tmp.shift_or(b0.data(), b1.data(), wp, csum);
                    b0.swap(b1); csum = std::min(w[0], csum + wp);
                }
            }
            if (ok_fast) { F[i] = prevF + 1; prev_witness = cand; }
        }
        if (!ok_fast) {
            std::vector<int> F_ub(K, 0);
            for (int j = 0; j < i; ++j) F_ub[j] = F[j];
            std::vector<int> wit;
            if (solve_target(i, i, prevF + 1, w, F_ub, wit, nodes)) {
                F[i] = prevF + 1; prev_witness = wit;
            } else F[i] = prevF;
        }
        auto ti1 = std::chrono::steady_clock::now();
        double dt = std::chrono::duration<double>(ti1 - ti0).count();
        std::cout << "PROF " << divs[i] << " " << F[i] << " " << ((i + 1) - F[i]) << " # dt=" << dt << "s nodes=" << nodes << "\n" << std::flush;
    }
    auto t1 = std::chrono::steady_clock::now();
    std::cout << "DONE M=" << M << " L=" << L << " K=" << K << " final_F=" << F[K - 1] << " final_h=" << (K - F[K - 1])
              << " total=" << std::chrono::duration<double>(t1 - t0).count() << "s\n";
    return 0;
}
