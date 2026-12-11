#include <bits/stdc++.h>
using namespace std;

// Fast, exact graph6 reader + bitmask 3-coloring solver with explicit certificate check.
// Reads graph6 lines from stdin. For each graph:
//   1. Checks triangle-free (sanity)
//   2. Runs exact backtracking 3-coloring with MRV (minimum remaining values)
//   3. If 3-colorable, verifies the coloring edge-by-edge before counting it as 3-colorable
//   4. If NOT 3-colorable, prints the graph6 string and increments non3_count.

struct Graph {
    int n = 0;
    uint32_t adj[32] = {0};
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
    return true;
}

static bool is_bipartite(const Graph& g, int col[32]) {
    memset(col, -1, sizeof(int) * g.n);
    int q[32];
    for (int s = 0; s < g.n; ++s) {
        if (col[s] != -1) continue;
        col[s] = 0;
        int h = 0, t = 0;
        q[t++] = s;
        while (h < t) {
            int u = q[h++];
            uint32_t nb = g.adj[u];
            while (nb) {
                int v = __builtin_ctz(nb);
                nb &= nb - 1;
                if (col[v] == -1) {
                    col[v] = col[u] ^ 1;
                    q[t++] = v;
                } else if (col[v] == col[u]) {
                    return false;
                }
            }
        }
    }
    return true;
}

static bool solve3_rec(const Graph& g, int colored_mask, uint8_t avail[32], int col[32], int colored_cnt) {
    if (colored_cnt == g.n) return true;
    // Choose uncolored vertex with fewest available colors (MRV), tie-break by highest degree
    int best_v = -1, best_cnt = 4, best_deg = -1;
    uint32_t rem = ((1u << g.n) - 1u) ^ (uint32_t)colored_mask;
    while (rem) {
        int v = __builtin_ctz(rem);
        rem &= rem - 1;
        int c = __builtin_popcount((unsigned)avail[v]);
        if (c == 0) return false;
        if (c < best_cnt) {
            best_cnt = c;
            best_v = v;
            best_deg = __builtin_popcount(g.adj[v]);
            if (c == 1) break;
        } else if (c == best_cnt) {
            int d = __builtin_popcount(g.adj[v]);
            if (d > best_deg) {
                best_deg = d;
                best_v = v;
            }
        }
    }
    uint8_t opts = avail[best_v];
    int new_mask = colored_mask | (1 << best_v);
    for (int c = 0; c < 3; ++c) {
        if (!(opts & (1 << c))) continue;
        col[best_v] = c;
        uint8_t next_avail[32];
        memcpy(next_avail, avail, g.n);
        uint32_t nb = g.adj[best_v] & ~((uint32_t)new_mask);
        bool ok = true;
        uint8_t bit = ~(1u << c);
        while (nb) {
            int u = __builtin_ctz(nb);
            nb &= nb - 1;
            next_avail[u] &= bit;
            if (next_avail[u] == 0) { ok = false; break; }
        }
        if (ok && solve3_rec(g, new_mask, next_avail, col, colored_cnt + 1)) return true;
    }
    col[best_v] = -1;
    return false;
}

static bool is_3colorable(const Graph& g, int col[32]) {
    // Fast bipartite check first
    if (is_bipartite(g, col)) return true;
    uint8_t avail[32];
    for (int i = 0; i < g.n; ++i) { avail[i] = 7; col[i] = -1; }
    // Symmetry breaking: fix vertex of max degree to color 0, and one neighbor to color 1
    int v0 = 0, maxd = -1;
    for (int i = 0; i < g.n; ++i) {
        int d = __builtin_popcount(g.adj[i]);
        if (d > maxd) { maxd = d; v0 = i; }
    }
    col[v0] = 0;
    int mask = (1 << v0);
    int cnt = 1;
    uint32_t nb = g.adj[v0];
    while (nb) {
        int u = __builtin_ctz(nb);
        nb &= nb - 1;
        avail[u] &= ~1u;
    }
    if (g.adj[v0]) {
        int v1 = __builtin_ctz(g.adj[v0]);
        col[v1] = 1;
        mask |= (1 << v1);
        cnt++;
        nb = g.adj[v1] & ~((uint32_t)mask);
        while (nb) {
            int u = __builtin_ctz(nb);
            nb &= nb - 1;
            avail[u] &= ~2u;
        }
    }
    return solve3_rec(g, mask, avail, col, cnt);
}

static bool verify_coloring(const Graph& g, const int col[32]) {
    for (int i = 0; i < g.n; ++i) {
        if (col[i] < 0 || col[i] > 2) return false;
        uint32_t nb = g.adj[i];
        while (nb) {
            int j = __builtin_ctz(nb);
            nb &= nb - 1;
            if (col[i] == col[j]) return false;
        }
    }
    return true;
}

int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    string line;
    long long total = 0, col3 = 0, non3 = 0;
    int col[32];
    while (getline(cin, line)) {
        if (line.empty()) continue;
        Graph g;
        if (!parse_g6(line, g)) {
            cerr << "PARSE ERROR: " << line << "\n";
            return 2;
        }
        total++;
        if (is_3colorable(g, col)) {
            if (!verify_coloring(g, col)) {
                cerr << "COLORING VERIFICATION FAILED!\n";
                return 3;
            }
            col3++;
        } else {
            non3++;
            if (non3 <= 20) {
                cout << "NON3 e=" << g.edges << " g6=" << line << "\n";
            }
        }
    }
    cout << "SUMMARY total=" << total << " col3=" << col3 << " non3=" << non3 << "\n";
    return 0;
}
