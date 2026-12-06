#include <bits/stdc++.h>
using namespace std;

static constexpr int MAXW = 7; // up to 448 vertices
struct BS {
    uint64_t w[MAXW];
    inline void clear() { memset(w, 0, sizeof(w)); }
    inline void set(int i) { w[i >> 6] |= (1ULL << (i & 63)); }
    inline void reset(int i) { w[i >> 6] &= ~(1ULL << (i & 63)); }
    inline bool test(int i) const { return (w[i >> 6] >> (i & 63)) & 1ULL; }
    inline bool empty(int nw) const {
        uint64_t acc = 0; for (int i = 0; i < nw; ++i) acc |= w[i]; return acc == 0;
    }
    inline int popcount(int nw) const {
        int c = 0; for (int i = 0; i < nw; ++i) c += __builtin_popcountll(w[i]); return c;
    }
};
inline void bs_and(BS &dst, const BS &a, const BS &b, int nw) {
    for (int i = 0; i < nw; ++i) dst.w[i] = a.w[i] & b.w[i];
}
inline void bs_andnot(BS &dst, const BS &a, const BS &b, int nw) {
    for (int i = 0; i < nw; ++i) dst.w[i] = a.w[i] & ~b.w[i];
}

int N = 0, nw = 0;
vector<BS> adj, comp;

void load_g6(const string &fname) {
    ifstream in(fname);
    string s; in >> s;
    if (s.rfind(">>graph6<<", 0) == 0) s = s.substr(10);
    vector<int> vals;
    for (char c : s) vals.push_back((int)c - 63);
    int idx = 0;
    if (vals[0] < 63) { N = vals[0]; idx = 1; }
    else { N = (vals[1] << 12) | (vals[2] << 6) | vals[3]; idx = 4; }
    nw = (N + 63) / 64;
    adj.assign(N, BS{}); comp.assign(N, BS{});
    for (int i = 0; i < N; ++i) { adj[i].clear(); comp[i].clear(); }
    vector<int> bits;
    for (size_t k = idx; k < vals.size(); ++k)
        for (int b = 5; b >= 0; --b) bits.push_back((vals[k] >> b) & 1);
    int bi = 0;
    for (int j = 1; j < N; ++j)
        for (int i = 0; i < j; ++i) {
            if (bits[bi++]) { adj[i].set(j); adj[j].set(i); }
            else { comp[i].set(j); comp[j].set(i); }
        }
}

// =====================================================================
// CHECKER 1: Tomita MCQ / BBMC (Greedy Coloring Branch-and-Bound)
// =====================================================================
long long nodes1 = 0;
int color_sort(const vector<BS> &A, const BS &P, int *verts, int *bounds) {
    BS U = P; int cnt = 0, color = 0;
    while (!U.empty(nw)) {
        ++color; BS Q = U;
        while (!Q.empty(nw)) {
            int v = -1;
            for (int i = 0; i < nw; ++i) if (Q.w[i]) { v = (i << 6) + __builtin_ctzll(Q.w[i]); break; }
            verts[cnt] = v; bounds[cnt] = color; ++cnt;
            U.reset(v); bs_andnot(Q, Q, A[v], nw); Q.reset(v);
        }
    }
    return cnt;
}
bool checker1_bbmc(const vector<BS> &A, BS P, int need) {
    nodes1++;
    if (need <= 0) return true;
    if (P.popcount(nw) < need) return false;
    if (need == 1) return true;
    int verts[448], bounds[448];
    int cnt = color_sort(A, P, verts, bounds);
    for (int idx = cnt - 1; idx >= 0; --idx) {
        if (bounds[idx] < need) return false;
        int v = verts[idx];
        BS nextP; bs_and(nextP, P, A[v], nw);
        if (checker1_bbmc(A, nextP, need - 1)) return true;
        P.reset(v);
    }
    return false;
}

// =====================================================================
// CHECKER 2: Independent Bron-Kerbosch with Tomita Pivot + Degeneracy
// (NO coloring bound — completely different algorithm!)
// =====================================================================
long long nodes2 = 0;
int max_clique_found = 0;
bool bk_has_k(const vector<BS> &A, BS P, int cur_sz, int target) {
    nodes2++;
    if (cur_sz >= target) return true;
    int pc = P.popcount(nw);
    if (cur_sz + pc < target) return false;
    if (cur_sz > max_clique_found) max_clique_found = cur_sz;
    if (pc == 0) return false;

    // Choose pivot u in P maximizing |P & A[u]|
    int pivot = -1, best_d = -1;
    for (int i = 0; i < nw; ++i) {
        uint64_t x = P.w[i];
        while (x) {
            int u = (i << 6) + __builtin_ctzll(x); x &= x - 1;
            BS tmp; bs_and(tmp, P, A[u], nw);
            int d = tmp.popcount(nw);
            if (d > best_d) { best_d = d; pivot = u; }
        }
    }
    // Branch on vertices in P \ A[pivot] (NOTE: since we only check clique existence without X,
    // pivot u MUST be in P, and any maximal clique in P either contains u or a non-neighbor of u!)
    BS cand; bs_andnot(cand, P, A[pivot], nw);
    for (int i = 0; i < nw; ++i) {
        uint64_t x = cand.w[i];
        while (x) {
            int v = (i << 6) + __builtin_ctzll(x); x &= x - 1;
            BS nextP; bs_and(nextP, P, A[v], nw);
            if (bk_has_k(A, nextP, cur_sz + 1, target)) return true;
            P.reset(v);
        }
    }
    return false;
}

int main(int argc, char **argv) {
    string fname = argv[1];
    int S = atoi(argv[2]), T = atoi(argv[3]);
    load_g6(fname);
    BS all; all.clear();
    for (int i = 0; i < N; ++i) all.set(i);

    cout << "=== DUAL INDEPENDENT EXACT VERIFICATION: " << fname << " (N=" << N << ", R(" << S << "," << T << ") >= " << N+1 << ") ===\n" << flush;

    auto t0 = chrono::steady_clock::now();
    nodes1 = 0; bool c1_s = checker1_bbmc(adj, all, S);
    auto t1 = chrono::steady_clock::now();
    long long n1_s = nodes1;
    nodes1 = 0; bool c1_t = checker1_bbmc(comp, all, T);
    auto t2 = chrono::steady_clock::now();
    long long n1_t = nodes1;
    cout << "[Checker 1: Tomita BBMC]\n"
         << "  has K_" << S << " = " << c1_s << " (nodes=" << n1_s << ", " << chrono::duration<double>(t1-t0).count() << "s)\n"
         << "  has I_" << T << " = " << c1_t << " (nodes=" << n1_t << ", " << chrono::duration<double>(t2-t1).count() << "s)\n" << flush;

    auto t3 = chrono::steady_clock::now();
    nodes2 = 0; max_clique_found = 0; bool c2_s = bk_has_k(adj, all, 0, S);
    auto t4 = chrono::steady_clock::now();
    long long n2_s = nodes2;
    nodes2 = 0; max_clique_found = 0; bool c2_t = bk_has_k(comp, all, 0, T);
    auto t5 = chrono::steady_clock::now();
    long long n2_t = nodes2;
    cout << "[Checker 2: Bron-Kerbosch with Tomita Pivot]\n"
         << "  has K_" << S << " = " << c2_s << " (nodes=" << n2_s << ", " << chrono::duration<double>(t4-t3).count() << "s)\n"
         << "  has I_" << T << " = " << c2_t << " (nodes=" << n2_t << ", " << chrono::duration<double>(t5-t4).count() << "s)\n" << flush;

    if (!c1_s && !c1_t && !c2_s && !c2_t) {
        cout << ">>> DUAL EXACT VERIFICATION PASSED: ZERO K_" << S << " AND ZERO I_" << T << " ON " << N << " VERTICES! <<<\n";
    }
    return 0;
}
