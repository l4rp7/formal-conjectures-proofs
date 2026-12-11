#include <bits/stdc++.h>
using namespace std;

// Independent Solver 2 for exact 3-coloring of triangle-free graphs (graph6 stdin).
// Distinct algorithm family from MRV backtracking:
//   Uses exact Bron-Kerbosch maximal-independent-set enumeration on the complement graph
//   containing a maximum-degree vertex v0, coupled with BFS bipartiteness testing on G - I,
//   followed by direct edge-by-edge certificate verification of every produced 3-coloring.

struct Graph {
    int n = 0;
    uint32_t adj[32] = {0};
    uint32_t non_adj[32] = {0};
    int edges = 0;
};

static bool parse_g6(const string& s, Graph& g) {
    if (s.empty()) return false;
    int pos = 0;
    int n = (unsigned char)s[pos++] - 63;
    if (n < 0 || n > 30) return false;
    g.n = n;
    memset(g.adj, 0, sizeof(g.adj));
    g.edges = 0;
    int bit = 0, val = 0;
    for (int j = 1; j < n; ++j) {
        for (int i = 0; i < j; ++i) {
            if (bit == 0) {
                if (pos >= (int)s.size()) return false;
                val = (unsigned char)s[pos++] - 63;
                bit = 6;
            }
            --bit;
            if ((val >> bit) & 1) {
                g.adj[i] |= (1u << j);
                g.adj[j] |= (1u << i);
                g.edges++;
            }
        }
    }
    uint32_t all = (n == 32) ? ~0u : ((1u << n) - 1u);
    for (int i = 0; i < n; ++i) {
        g.non_adj[i] = (all ^ g.adj[i]) & ~(1u << i);
    }
    return true;
}

static bool is_triangle_free(const Graph& g) {
    for (int u = 0; u < g.n; ++u) {
        uint32_t nu = g.adj[u];
        uint32_t m = nu & (~((1u << (u + 1)) - 1u));
        while (m) {
            int v = __builtin_ctz(m);
            m &= m - 1;
            if (nu & g.adj[v]) return false;
        }
    }
    return true;
}

static bool verify_3coloring(const Graph& g, const int col[32]) {
    for (int u = 0; u < g.n; ++u) {
        if (col[u] < 0 || col[u] > 2) return false;
        uint32_t m = g.adj[u];
        while (m) {
            int v = __builtin_ctz(m);
            m &= m - 1;
            if (col[u] == col[v]) return false;
        }
    }
    return true;
}

// Check if G[rem] is bipartite via BFS; if so, populate col[0..n-1] with R->0 and rem->{1,2}.
static bool check_bipartite_and_certify(const Graph& g, uint32_t R, int col[32]) {
    uint32_t all = (1u << g.n) - 1u;
    uint32_t rem = all ^ R;
    for (int i = 0; i < g.n; ++i) col[i] = ((R >> i) & 1u) ? 0 : -1;

    uint32_t unvisited = rem;
    int q[32];
    while (unvisited) {
        int start = __builtin_ctz(unvisited);
        unvisited &= ~(1u << start);
        col[start] = 1;
        int head = 0, tail = 0;
        q[tail++] = start;
        while (head < tail) {
            int u = q[head++];
            int next_c = 3 - col[u]; // toggles 1 <-> 2
            uint32_t nbrs = g.adj[u] & rem;
            while (nbrs) {
                int v = __builtin_ctz(nbrs);
                nbrs &= nbrs - 1;
                if (col[v] == -1) {
                    col[v] = next_c;
                    unvisited &= ~(1u << v);
                    q[tail++] = v;
                } else if (col[v] == col[u]) {
                    return false;
                }
            }
        }
    }
    if (!verify_3coloring(g, col)) {
        cerr << "FATAL: invalid coloring certificate!\n";
        exit(3);
    }
    return true;
}

// Bron-Kerbosch with pivoting on complement graph (maximal independent sets containing v0).
static bool bk_mis(const Graph& g, uint32_t R, uint32_t P, uint32_t X, int col[32]) {
    if (P == 0 && X == 0) {
        return check_bipartite_and_certify(g, R, col);
    }
    uint32_t ux = P | X;
    int pivot = -1, best = -1;
    uint32_t tmp = ux;
    while (tmp) {
        int u = __builtin_ctz(tmp);
        tmp &= tmp - 1;
        int cnt = __builtin_popcount(P & g.non_adj[u]);
        if (cnt > best) {
            best = cnt;
            pivot = u;
        }
    }
    uint32_t cand = P & ~g.non_adj[pivot];
    while (cand) {
        int v = __builtin_ctz(cand);
        cand &= cand - 1;
        uint32_t vbit = 1u << v;
        if (bk_mis(g, R | vbit, P & g.non_adj[v], X & g.non_adj[v], col)) {
            return true;
        }
        P &= ~vbit;
        X |= vbit;
    }
    return false;
}

static bool is_3colorable_mis(const Graph& g, int col[32]) {
    if (g.n <= 3) {
        for (int i = 0; i < g.n; ++i) col[i] = i;
        return verify_3coloring(g, col);
    }
    int v0 = 0, best_deg = -1;
    for (int i = 0; i < g.n; ++i) {
        int d = __builtin_popcount(g.adj[i]);
        if (d > best_deg) {
            best_deg = d;
            v0 = i;
        }
    }
    uint32_t R = 1u << v0;
    uint32_t P = g.non_adj[v0];
    return bk_mis(g, R, P, 0u, col);
}

int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);

    string line;
    uint64_t total = 0, col3 = 0, non3 = 0, tri_fail = 0;
    int col[32];
    while (getline(cin, line)) {
        if (line.empty()) continue;
        while (!line.empty() && (line.back() == '\r' || line.back() == ' ')) line.pop_back();
        if (line.empty()) continue;
        Graph g;
        if (!parse_g6(line, g)) {
            cerr << "PARSE_ERR: " << line << "\n";
            return 2;
        }
        total++;
        if (!is_triangle_free(g)) {
            tri_fail++;
            continue;
        }
        if (is_3colorable_mis(g, col)) {
            col3++;
        } else {
            non3++;
            cout << "NON3 " << g.n << " " << g.edges << " " << line << "\n";
        }
    }
    cerr << "SUMMARY total=" << total << " col3=" << col3 << " non3=" << non3 << " tri_fail=" << tri_fail << "\n";
    return 0;
}
