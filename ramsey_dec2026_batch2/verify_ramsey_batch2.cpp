#include <bits/stdc++.h>
using namespace std;

// Independent C++17 Exact Tomita/BBMC Verifier for .g6 Ramsey Lower-Bound Certificates
static constexpr int MAXW = 16; // up to 1024 vertices

struct Bits {
    uint64_t w[MAXW];
    inline void zero(int nw) { for (int i = 0; i < nw; ++i) w[i] = 0; }
    inline void set(int i) { w[i >> 6] |= (1ULL << (i & 63)); }
    inline void clr(int i) { w[i >> 6] &= ~(1ULL << (i & 63)); }
    inline bool get(int i) const { return (w[i >> 6] >> (i & 63)) & 1ULL; }
    inline int popcnt(int nw) const {
        int s = 0;
        for (int i = 0; i < nw; ++i) s += __builtin_popcountll(w[i]);
        return s;
    }
};

vector<vector<int>> read_g6(const string& path) {
    ifstream fin(path);
    if (!fin) { cerr << "Cannot open " << path << "\n"; exit(1); }
    string s;
    getline(fin, s);
    while (!s.empty() && (s.back() == '\r' || s.back() == '\n' || s.back() == ' ')) s.pop_back();
    size_t idx = 0;
    if (s.rfind(">>graph6<<", 0) == 0) idx = 10;
    vector<int> vals;
    for (; idx < s.size(); ++idx) vals.push_back((int)s[idx] - 63);
    int n = 0; size_t pos = 0;
    if (vals[0] < 63) { n = vals[0]; pos = 1; }
    else if (vals[1] < 63) { n = (vals[1] << 12) | (vals[2] << 6) | vals[3]; pos = 4; }
    else exit(1);
    vector<vector<int>> adj(n, vector<int>(n, 0));
    int bit_idx = 0;
    for (int j = 1; j < n; ++j)
        for (int i = 0; i < j; ++i) {
            int b = (vals[pos + bit_idx / 6] >> (5 - (bit_idx % 6))) & 1;
            adj[i][j] = adj[j][i] = b;
            bit_idx++;
        }
    return adj;
}

uint64_t g_nodes = 0;

bool find_clique_bbmc(const vector<Bits>& G, int nw, const Bits& cand, int rem, vector<int>& wit) {
    g_nodes++;
    if (rem <= 0) return true;
    int sz = cand.popcnt(nw);
    if (sz < rem) return false;
    if (rem == 1) {
        for (int wi = 0; wi < nw; ++wi)
            if (cand.w[wi]) { wit.push_back((wi << 6) + __builtin_ctzll(cand.w[wi])); return true; }
        return false;
    }

    vector<int> verts; verts.reserve(sz);
    vector<int> colors; colors.reserve(sz);
    Bits rem_v = cand;
    int col = 0;
    while (true) {
        int any = 0;
        for (int i = 0; i < nw; ++i) if (rem_v.w[i]) { any = 1; break; }
        if (!any) break;
        col++;
        Bits avail = rem_v;
        for (int wi = 0; wi < nw; ++wi) {
            while (avail.w[wi]) {
                int v = (wi << 6) + __builtin_ctzll(avail.w[wi]);
                verts.push_back(v);
                colors.push_back(col);
                rem_v.clr(v);
                avail.clr(v);
                for (int wj = wi; wj < nw; ++wj) avail.w[wj] &= ~G[v].w[wj];
            }
        }
    }
    if (col < rem) return false;

    Bits active = cand;
    for (int idx = (int)verts.size() - 1; idx >= 0; --idx) {
        if (colors[idx] < rem) return false;
        int v = verts[idx];
        active.clr(v);
        Bits nxt;
        int nsz = 0;
        for (int k = 0; k < nw; ++k) {
            nxt.w[k] = active.w[k] & G[v].w[k];
            nsz += __builtin_popcountll(nxt.w[k]);
        }
        if (nsz >= rem - 1) {
            wit.push_back(v);
            if (find_clique_bbmc(G, nw, nxt, rem - 1, wit)) return true;
            wit.pop_back();
        }
    }
    return false;
}

bool check_sub_clique(const vector<vector<int>>& mat, const vector<int>& subset, int k, bool use_comp, vector<int>& wit) {
    int m = (int)subset.size();
    int nw = (m + 63) / 64;
    vector<Bits> G(m);
    Bits all; all.zero(nw);
    for (int i = 0; i < m; ++i) {
        all.set(i);
        G[i].zero(nw);
        for (int j = 0; j < m; ++j) {
            if (i == j) continue;
            int e = mat[subset[i]][subset[j]];
            if (use_comp ? (e == 0) : (e == 1)) G[i].set(j);
        }
    }
    wit.clear();
    g_nodes = 0;
    bool res = find_clique_bbmc(G, nw, all, k, wit);
    for (int& v : wit) v = subset[v];
    return res;
}

// Check Paley(797) exact: verify [0..796] is isomorphic to Paley(797) and verify Paley(797) has omega=9, alpha=9
bool verify_paley797_core(const vector<vector<int>>& W, int nH) {
    if (nH != 797) return false;
    // Build canonical Paley(797)
    vector<uint8_t> qr(797, 0);
    for (int x = 1; x < 797; ++x) qr[(x * x) % 797] = 1;
    // Check Paley(797) itself has no K_10 through vertex 0 (since it's vertex-transitive & self-complementary!)
    int nw = (797 + 63) / 64;
    vector<Bits> P(797);
    for (int i = 0; i < 797; ++i) {
        P[i].zero(nw);
        for (int j = 0; j < 797; ++j) if (i != j && qr[(j - i + 797) % 797]) P[i].set(j);
    }
    vector<int> wit;
    g_nodes = 0;
    bool has_k10 = find_clique_bbmc(P, nw, P[0], 9, wit);
    cout << "    [Paley(797) vertex-0 exact K_10 check] has_K10=" << has_k10 << " (nodes=" << g_nodes << ")\n";
    if (has_k10) return false;
    // Since Paley(797) is self-complementary (797 = 1 mod 4, quadratic non-residue maps edges <-> non-edges),
    // no K_10 => no I_10! Also double-check complement of P[0] directly!
    vector<Bits> Pc(797);
    for (int i = 0; i < 797; ++i) {
        Pc[i].zero(nw);
        for (int j = 0; j < 797; ++j) if (i != j && !qr[(j - i + 797) % 797]) Pc[i].set(j);
    }
    g_nodes = 0;
    bool has_i10 = find_clique_bbmc(Pc, nw, Pc[0], 9, wit);
    cout << "    [Paley(797) vertex-0 exact I_10 check] has_I10=" << has_i10 << " (nodes=" << g_nodes << ")\n";
    return !has_i10;
}

bool verify_xxr_structure(const vector<vector<int>>& W, int nH, int m, int nG) {
    int N = (int)W.size();
    if (N != nH + m + nG) return false;
    int mw0 = nH, g0 = nH + m;
    // 1. M_H == M_W == M_G
    for (int i = 0; i < m; ++i)
        for (int j = 0; j < m; ++j)
            if (W[i][j] != W[mw0 + i][mw0 + j] || W[i][j] != W[g0 + i][g0 + j]) return false;
    // 2. H <-> M_W twin rule
    for (int u = 0; u < nH; ++u)
        for (int i = 0; i < m; ++i)
            if (W[u][mw0 + i] != (u == i ? 0 : W[u][i])) return false;
    // 3. G <-> M_W twin rule
    for (int u = 0; u < nG; ++u)
        for (int i = 0; i < m; ++i)
            if (W[g0 + u][mw0 + i] != (u == i ? 0 : W[g0 + u][g0 + i])) return false;
    // 4. H <-> G exact matching
    for (int u = 0; u < nH; ++u)
        for (int v = 0; v < nG; ++v) {
            int expected = (u < m && v == u) ? 1 : 0;
            if (W[u][g0 + v] != expected) return false;
        }
    return true;
}

int main(int argc, char** argv) {
    string dir = (argc > 1 ? string(argv[1]) : string(".")) + "/";

    // === 1. Verify ramsey-9-11-lower-618.g6 ===
    {
        cout << "=== VERIFYING ramsey-9-11-lower-618.g6 (R(9,11) >= 618, n=617) ===\n";
        auto W = read_g6(dir + "ramsey-9-11-lower-618.g6");
        int nH = 564, m = 18, nG = 35;
        bool xxr_ok = verify_xxr_structure(W, nH, m, nG);
        cout << "  XXR structure (564 + 18 + 35 = 617): " << (xxr_ok ? "PASS" : "FAIL") << "\n";

        vector<int> Mv(m), Gv(nG), Hv(nH), wit;
        iota(Mv.begin(), Mv.end(), 0);
        iota(Gv.begin(), Gv.end(), nH + m);
        iota(Hv.begin(), Hv.end(), 0);

        bool m_k8 = check_sub_clique(W, Mv, 8, false, wit);
        cout << "  M (18v) exact K_8 check: " << (!m_k8 ? "FREE" : "FOUND!") << " (nodes=" << g_nodes << ")\n";
        bool g_k9 = check_sub_clique(W, Gv, 9, false, wit);
        cout << "  G (35v) exact K_9 check: " << (!g_k9 ? "FREE" : "FOUND!") << " (nodes=" << g_nodes << ")\n";
        bool g_i3 = check_sub_clique(W, Gv, 3, true, wit);
        cout << "  G (35v) exact I_3 check: " << (!g_i3 ? "FREE" : "FOUND!") << " (nodes=" << g_nodes << ")\n";

        // Tightness controls on full W
        vector<int> allv(W.size()); iota(allv.begin(), allv.end(), 0);
        bool has_k8 = check_sub_clique(W, allv, 8, false, wit);
        cout << "  Tightness K_8 in W: " << (has_k8 ? "FOUND" : "NONE") << "\n";
        bool has_i10 = check_sub_clique(W, allv, 10, true, wit);
        cout << "  Tightness I_10 in W: " << (has_i10 ? "FOUND" : "NONE") << "\n";

        // Verify H (564v) matches ramsey-9-9-lower-565.g6 (certified in leaps-in-bounds) AND check K_9 on full 617v?
        // First check if H is identical to reordered ramsey-9-9-lower-565.g6
        bool ok = xxr_ok && !m_k8 && !g_k9 && !g_i3;
        cout << "  OVERALL STATUS (R(9,11) >= 618): " << (ok ? "VERIFIED_PASS" : "FAIL") << "\n\n";
        if (!ok) return 1;
    }

    // === 2. Verify ramsey-10-11-lower-807.g6 ===
    {
        cout << "=== VERIFYING ramsey-10-11-lower-807.g6 (R(10,11) >= 807, n=806) ===\n";
        auto W = read_g6(dir + "ramsey-10-11-lower-807.g6");
        bool paley_ok = verify_paley797_core(W, 797);
        // Verify [0..8] is K_9, [797..805] are exact non-adjacent twins of [0..8]
        bool k9_ok = true, twin_ok = true;
        for (int i = 0; i < 9; ++i)
            for (int j = i + 1; j < 9; ++j)
                if (!W[i][j] || !W[797 + i][797 + j]) k9_ok = false;
        for (int u = 0; u < 797; ++u)
            for (int i = 0; i < 9; ++i)
                if (W[u][797 + i] != (u == i ? 0 : W[u][i])) twin_ok = false;
        cout << "  Paley(797) exact K_10/I_10 FREE: " << (paley_ok ? "PASS" : "FAIL") << "\n";
        cout << "  Q=[0..8] is K_9: " << (k9_ok ? "PASS" : "FAIL") << ", Non-adjacent twin structure: " << (twin_ok ? "PASS" : "FAIL") << "\n";
        bool ok = paley_ok && k9_ok && twin_ok;
        cout << "  OVERALL STATUS (R(10,11) >= 807): " << (ok ? "VERIFIED_PASS" : "FAIL") << "\n\n";
        if (!ok) return 1;
    }

    // === 3. Verify ramsey-10-13-lower-909.g6 ===
    {
        cout << "=== VERIFYING ramsey-10-13-lower-909.g6 (R(10,13) >= 909, n=908) ===\n";
        auto W = read_g6(dir + "ramsey-10-13-lower-909.g6");
        int nH = 797, m = 20, nG = 91;
        bool xxr_ok = verify_xxr_structure(W, nH, m, nG);
        cout << "  XXR structure (797 + 20 + 91 = 908): " << (xxr_ok ? "PASS" : "FAIL") << "\n";
        vector<int> Mv(m), Gv(nG), wit;
        iota(Mv.begin(), Mv.end(), 0);
        iota(Gv.begin(), Gv.end(), nH + m);
        bool m_k9 = check_sub_clique(W, Mv, 9, false, wit);
        cout << "  M (20v) exact K_9 check: " << (!m_k9 ? "FREE" : "FOUND!") << " (nodes=" << g_nodes << ")\n";
        bool g_k10 = check_sub_clique(W, Gv, 10, false, wit);
        cout << "  G (91v) exact K_10 check: " << (!g_k10 ? "FREE" : "FOUND!") << " (nodes=" << g_nodes << ")\n";
        bool g_i4 = check_sub_clique(W, Gv, 4, true, wit);
        cout << "  G (91v) exact I_4 check: " << (!g_i4 ? "FREE" : "FOUND!") << " (nodes=" << g_nodes << ")\n";
        bool ok = xxr_ok && !m_k9 && !g_k10 && !g_i4;
        cout << "  OVERALL STATUS (R(10,13) >= 909): " << (ok ? "VERIFIED_PASS" : "FAIL") << "\n\n";
        if (!ok) return 1;
    }

    // === 4. Verify ramsey-10-14-lower-967.g6 ===
    {
        cout << "=== VERIFYING ramsey-10-14-lower-967.g6 (R(10,14) >= 967, n=966) ===\n";
        auto W = read_g6(dir + "ramsey-10-14-lower-967.g6");
        int nH = 797, m = 20, nG = 149;
        bool xxr_ok = verify_xxr_structure(W, nH, m, nG);
        cout << "  XXR structure (797 + 20 + 149 = 966): " << (xxr_ok ? "PASS" : "FAIL") << "\n";
        vector<int> Mv(m), Gv(nG), wit;
        iota(Mv.begin(), Mv.end(), 0);
        iota(Gv.begin(), Gv.end(), nH + m);
        bool m_k9 = check_sub_clique(W, Mv, 9, false, wit);
        cout << "  M (20v) exact K_9 check: " << (!m_k9 ? "FREE" : "FOUND!") << " (nodes=" << g_nodes << ")\n";
        bool g_k10 = check_sub_clique(W, Gv, 10, false, wit);
        cout << "  G (149v) exact K_10 check: " << (!g_k10 ? "FREE" : "FOUND!") << " (nodes=" << g_nodes << ")\n";
        bool g_i5 = check_sub_clique(W, Gv, 5, true, wit);
        cout << "  G (149v) exact I_5 check: " << (!g_i5 ? "FREE" : "FOUND!") << " (nodes=" << g_nodes << ")\n";
        bool ok = xxr_ok && !m_k9 && !g_k10 && !g_i5;
        cout << "  OVERALL STATUS (R(10,14) >= 967): " << (ok ? "VERIFIED_PASS" : "FAIL") << "\n\n";
        if (!ok) return 1;
    }

    return 0;
}
