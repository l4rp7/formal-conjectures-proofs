// Independent C++17 Verifier for Erdős Problem #1011 (r = 4)
// Author: Shlok Bendkule (ORCID 0009-0004-8376-4387)
// Verifies:
//   (1) Exact 8-vertex triangle-free Case 2 enumeration with RWWY eq. (3.9) multi-edge gap fixed
//   (2) Exact K_{4,4} individual-vertex deletion partition bound (both q=4, a=0 and q=0, b=0)
//   (3) Universal C <= 16 check across all 35 (q, p1, p2) configs (validating the n >= 44 tail)
//   (4) All RWWY Section 3 cases (C7, C5, C1, K44-q4, K44-q0, non-K44) for:
//       - Theorem A: f_4(n) = floor((n-3)^2/4) + 6  for n = 29..45 (and negative control n = 28)
//       - Theorem B: Uniqueness G in G(n) at +5     for n = 31..45 (and negative control n = 30)
//       - Theorem C: RWWY Thm 1.5 at +17            for n = 34..45 (and negative control n = 33)
//   (5) Independent C++17 backtracking 3-coloring verifier on explicit Grötzsch blow-ups
//       for n = 29, 30, 31, 32 plus planted 3-colorable negative control G_29 - (0,1).

#include <bits/stdc++.h>
using namespace std;

struct StateKey {
    int ca, dx, dy, miss_gt;
    bool operator<(const StateKey& o) const {
        if (ca != o.ca) return ca < o.ca;
        if (dx != o.dx) return dx < o.dx;
        if (dy != o.dy) return dy < o.dy;
        return miss_gt < o.miss_gt;
    }
};

struct State { int ca, dx, dy, miss_gt, C; };
struct Config { int q, p1, p2; vector<State> states; };

static int adj8[8];
static vector<pair<int,int>> pairs_list;
static int cur_q, cur_p1, cur_p2, cur_vx, cur_vy, cur_st, cur_s1t, cur_s2t;
static map<StateKey, int> cur_pareto;
static int global_max_C = -1000;
static int global_max_C_with_k44 = -1000;
static long long total_tf_graphs_checked = 0;

static int max_indep_mask(int mask) {
    int verts[8], k = 0;
    for (int i = 0; i < 8; i++) if ((mask >> i) & 1) verts[k++] = i;
    int best = 0;
    for (int m = 1; m < (1 << k); m++) {
        int pc = __builtin_popcount(m);
        if (pc <= best) continue;
        int vm = 0;
        bool ok = true;
        for (int b = 0; b < k; b++) {
            if ((m >> b) & 1) {
                int v = verts[b];
                if (adj8[v] & vm) { ok = false; break; }
                vm |= (1 << v);
            }
        }
        if (ok) best = pc;
    }
    return best;
}

static void dfs8(int idx, int ec) {
    if (idx == (int)pairs_list.size()) {
        total_tf_graphs_checked++;
        int ca = max_indep_mask(cur_st);
        int dm1 = 0, dm2 = 0;
        for (int i = 0; i < 8; i++) {
            if ((cur_s1t >> i) & 1) dm1 = max(dm1, __builtin_popcount(adj8[i] & cur_vx));
            if ((cur_s2t >> i) & 1) dm2 = max(dm2, __builtin_popcount(adj8[i] & cur_vy));
        }
        int base_c0 = ec - cur_q * (4 - cur_q);

        int u1_lo = 0, u1_hi = (cur_p1 > 0) ? (cur_p1 - 1) : 0;
        int u2_lo = (cur_p2 > 0) ? cur_q : 0, u2_hi = (cur_p2 > 0) ? (cur_q + cur_p2 - 1) : 0;
        int max_a = (cur_p1 > 0) ? 8 : 0;
        int max_b = (cur_p2 > 0) ? 8 : 0;

        for (int u = u1_lo; u <= u1_hi; u++) {
            int dx_u = (cur_p1 > 0) ? __builtin_popcount(adj8[u] & cur_vx) : 0;
            int dy_u = (cur_p1 > 0) ? __builtin_popcount(adj8[u] & cur_vy) : 0;
            for (int w = u2_lo; w <= u2_hi; w++) {
                int dy_w = (cur_p2 > 0) ? __builtin_popcount(adj8[w] & cur_vy) : 0;
                int dx_w = (cur_p2 > 0) ? __builtin_popcount(adj8[w] & cur_vx) : 0;
                bool uw_edge = (cur_p1 > 0 && cur_p2 > 0 && ((adj8[u] >> w) & 1));

                for (int a = 0; a <= max_a; a++) {
                    int du = (cur_p1 > 0) ? (dx_u + a) : 0;
                    int eb1 = (cur_p1 > 0) ? a * max(0, du - dy_u) : 0;
                    int DY = max(du, dm1);
                    int miss1 = max(du * du, dm1 * dm1);
                    for (int b = 0; b <= max_b; b++) {
                        int dw_y = (cur_p2 > 0) ? (dy_w + b) : 0;
                        int dw_x = (cur_p2 > 0) ? (dw_y + 1) : 0;
                        int eb2 = (cur_p2 > 0) ? b * max(0, dw_x - dx_w) : 0;
                        int DX = max(dw_x, (dm2 > 0 ? dm2 + 1 : 0));
                        int miss2 = max(dw_y * dw_x, (dm2 > 0 ? dm2 * (dm2 + 1) : 0));

                        int eb_tot = uw_edge ? (eb1 + eb2) : max(eb1, eb2);
                        int miss_gt = uw_edge ? max({du * du + dw_y * dw_x, miss1, miss2}) : max(miss1, miss2);
                        int C = base_c0 + cur_p1 * a + cur_p2 * b - eb_tot;

                        if (C > global_max_C_with_k44) global_max_C_with_k44 = C;
                        bool is_k44_a0 = (cur_q == 4 && ec == 16 && a == 0) || (cur_q == 0 && ec == 16 && b == 0);
                        if (is_k44_a0) continue;
                        if (C > global_max_C) global_max_C = C;

                        StateKey key{ca, DX, DY, miss_gt};
                        auto it = cur_pareto.find(key);
                        if (it == cur_pareto.end() || C > it->second) cur_pareto[key] = C;
                    }
                }
            }
        }
        return;
    }
    int u = pairs_list[idx].first, v = pairs_list[idx].second;
    if ((adj8[u] & adj8[v]) == 0) {
        adj8[u] |= (1 << v); adj8[v] |= (1 << u);
        dfs8(idx + 1, ec + 1);
        adj8[u] ^= (1 << v); adj8[v] ^= (1 << u);
    }
    dfs8(idx + 1, ec);
}

static int max_t_fn(int n, int M) {
    int tm = 0;
    for (int t = 1; t < n; t++) {
        int del = 0;
        for (int j = 0; j < t; j++) del += (3 * (n - j)) / 8;
        if (((n - t) * (n - t)) / 4 + del >= M) tm = t;
    }
    return tm;
}

static int max_e_k44_exact(int n, int t, int p, bool is_q0) {
    int s_T = 8 - p;
    int r = t - s_T;
    if (r < 0) return -1000000000;
    int m_gt = n - t;
    int delta = (3 * m_gt) / 8 + 1;
    int extra_side = (p >= 1) ? (is_q0 ? (p + 1) : p) : (is_q0 ? 1 : 0);
    if (2 * delta + extra_side > m_gt) return -1000000000;

    int cap[32];
    int del_all = 0;
    for (int i = 1; i <= t; i++) {
        cap[i] = (3 * (n - i + 1)) / 8;
        del_all += cap[i];
    }

    struct PartInfo {
        int del_R, R_cap;
        int u_tot[4], u_ra[4];
        int v_tot[4], v_ra[4], nv;
    };
    vector<PartInfo> parts;
    vector<int> perm_u(t, 0);
    fill(perm_u.end() - 4, perm_u.end(), 1);
    do {
        int iu[4], nu = 0, rem[32], nrem = 0;
        for (int i = 0; i < t; i++) {
            if (perm_u[i]) iu[nu++] = i + 1;
            else rem[nrem++] = i + 1;
        }
        int nv = 4 - p;
        vector<int> perm_v(nrem, 0);
        if (nv > 0) fill(perm_v.end() - nv, perm_v.end(), 1);
        do {
            int ivt[4], cv = 0, ir[32], nr = 0;
            for (int i = 0; i < nrem; i++) {
                if (perm_v[i]) ivt[cv++] = rem[i];
                else ir[nr++] = rem[i];
            }
            PartInfo pi;
            pi.nv = nv;
            pi.del_R = 0;
            pi.R_cap = 0;
            for (int j = 0; j < nr; j++) {
                pi.del_R += cap[ir[j]];
                int ub = 0, vtb = 0;
                for (int a = 0; a < 4; a++) if (iu[a] < ir[j]) ub++;
                for (int a = 0; a < nv; a++) if (ivt[a] < ir[j]) vtb++;
                pi.R_cap += max(ub, vtb);
            }
            bool ok = true;
            for (int a = 0; a < 4; a++) {
                int vt_after = 0, r_after = 0;
                for (int b = 0; b < nv; b++) if (ivt[b] > iu[a]) vt_after++;
                for (int b = 0; b < nr; b++) if (ir[b] > iu[a]) r_after++;
                int tot = cap[iu[a]] - p - vt_after;
                if (tot < 0) { ok = false; break; }
                pi.u_tot[a] = tot; pi.u_ra[a] = r_after;
            }
            if (!ok) continue;
            for (int a = 0; a < nv; a++) {
                int u_after = 0, r_after = 0;
                for (int b = 0; b < 4; b++) if (iu[b] > ivt[a]) u_after++;
                for (int b = 0; b < nr; b++) if (ir[b] > ivt[a]) r_after++;
                int tot = cap[ivt[a]] - u_after;
                if (tot < 0) { ok = false; break; }
                pi.v_tot[a] = tot; pi.v_ra[a] = r_after;
            }
            if (!ok) continue;
            parts.push_back(pi);
        } while (nv > 0 && next_permutation(perm_v.begin(), perm_v.end()));
    } while (next_permutation(perm_u.begin(), perm_u.end()));

    int best_e = -1000000000;
    for (int big_s = delta + extra_side; big_s <= m_gt - delta; big_s++) {
        int small_s = m_gt - big_s;
        int uy_lo = extra_side;
        int uy_hi = (p >= 1) ? (big_s - delta) : big_s;
        for (int u_y = uy_lo; u_y <= uy_hi; u_y++) {
            int v_y = big_s - u_y;
            int e_gt = small_s * big_s - p * u_y;
            int ub_del_only = e_gt + del_all;
            if (ub_del_only <= best_e) continue;
            for (const auto& pi : parts) {
                int s1 = 0, s2 = 0;
                for (int a = 0; a < 4; a++) {
                    s1 += min(u_y + pi.u_ra[a], pi.u_tot[a]);
                    s2 += min(u_y, pi.u_tot[a]);
                }
                for (int a = 0; a < pi.nv; a++) {
                    s1 += min(v_y + pi.v_ra[a], pi.v_tot[a]);
                    s2 += min(v_y, pi.v_tot[a]);
                }
                int st_yr = min(s1, s2 + pi.R_cap);
                int e_val = min(ub_del_only, e_gt + 16 + st_yr + pi.del_R);
                if (e_val > best_e) best_e = e_val;
            }
        }
    }
    return best_e;
}

struct Graph {
    int n;
    vector<vector<int>> adj;
    int edges;
};

static Graph build_grotzsch_blowup(int n) {
    int s1 = (n - 3) / 2;
    int s2 = (n - 3) - s1;
    int a = s1 - 2;
    int b = s2 - 4;
    Graph g;
    g.n = n;
    g.adj.assign(n, {});
    g.edges = 0;
    auto add_e = [&](int u, int v) {
        g.adj[u].push_back(v);
        g.adj[v].push_back(u);
        g.edges++;
    };
    for (int i = 0; i < 5; i++) add_e(i, (i + 1) % 5);
    for (int i = 1; i <= 4; i++) {
        int u = 4 + i;
        add_e(u, (i + 4) % 5);
        add_e(u, (i + 1) % 5);
    }
    for (int i = 0; i < a; i++) {
        int u = 9 + i;
        for (int v = 5; v <= 8; v++) add_e(u, v);
    }
    for (int j = 0; j < b; j++) {
        int v = 9 + a + j;
        add_e(v, 1);
        add_e(v, 4);
    }
    for (int i = 0; i < a; i++)
        for (int j = 0; j < b; j++)
            add_e(9 + i, 9 + a + j);
    return g;
}

static bool is_triangle_free(const Graph& g) {
    vector<vector<uint8_t>> mat(g.n, vector<uint8_t>(g.n, 0));
    for (int u = 0; u < g.n; u++)
        for (int v : g.adj[u]) mat[u][v] = 1;
    for (int i = 0; i < g.n; i++)
        for (int j : g.adj[i]) if (j > i)
            for (int k : g.adj[j]) if (k > j && mat[i][k]) return false;
    return true;
}

static bool is_3_colorable(const Graph& g, vector<int>& col) {
    col.assign(g.n, -1);
    vector<int> order(g.n);
    iota(order.begin(), order.end(), 0);
    sort(order.begin(), order.end(), [&](int a, int b){ return g.adj[a].size() > g.adj[b].size(); });

    function<bool(int)> bt = [&](int idx) -> bool {
        if (idx == g.n) return true;
        int u = order[idx];
        int used = 0;
        for (int v : g.adj[u]) if (col[v] != -1) used |= (1 << col[v]);
        int max_c = (idx == 0) ? 0 : 2;
        for (int c = 0; c <= max_c; c++) {
            if (!(used & (1 << c))) {
                col[u] = c;
                if (bt(idx + 1)) return true;
                col[u] = -1;
            }
        }
        return false;
    };
    return bt(0);
}

int main() {
    auto t_start = chrono::steady_clock::now();
    vector<Config> configs;
    for (int q = 0; q <= 4; q++) {
        int q2 = 4 - q;
        for (int p1 = 0; p1 <= q; p1++) {
            for (int p2 = 0; p2 <= q2; p2++) {
                cur_q = q; cur_p1 = p1; cur_p2 = p2;
                cur_vx = 0; for (int i = 0; i < p1; i++) cur_vx |= (1 << (4 + i));
                cur_vy = 0; for (int i = 0; i < p2; i++) cur_vy |= (1 << (4 + q + i));
                cur_st = 255 ^ cur_vx ^ cur_vy;
                cur_s1t = 0;
                for (int i = 0; i < q; i++) cur_s1t |= (1 << i);
                for (int i = p1; i < q; i++) cur_s1t |= (1 << (4 + i));
                cur_s2t = 0;
                for (int i = q; i < 4; i++) cur_s2t |= (1 << i);
                for (int i = p2; i < q2; i++) cur_s2t |= (1 << (4 + q + i));

                memset(adj8, 0, sizeof(adj8));
                for (int i = 0; i < 4; i++) {
                    adj8[i] |= (1 << (i + 4));
                    adj8[i + 4] |= (1 << i);
                }
                pairs_list.clear();
                for (int i = 0; i < 8; i++) {
                    for (int j = i + 1; j < 8; j++) {
                        if (j == i + 4) continue;
                        if (((cur_vx >> i) & 1) && ((cur_vx >> j) & 1)) continue;
                        if (((cur_vy >> i) & 1) && ((cur_vy >> j) & 1)) continue;
                        pairs_list.push_back({i, j});
                    }
                }
                cur_pareto.clear();
                dfs8(0, 4);
                Config cfg{q, p1, p2, {}};
                for (auto& [k, v] : cur_pareto) cfg.states.push_back({k.ca, k.dx, k.dy, k.miss_gt, v});
                configs.push_back(cfg);
            }
        }
    }
    cout << "ENUM_STATS configs=" << configs.size()
         << " tf_graphs=" << total_tf_graphs_checked
         << " max_C_nonK44=" << global_max_C
         << " max_C_all=" << global_max_C_with_k44 << endl;
    assert(global_max_C_with_k44 <= 16);

    auto run_suite = [&](const string& name, function<int(int)> M_fn, int n_lo, int n_hi, int expected_pass_lo) {
        cout << "\n=== " << name << " ===" << endl;
        for (int n = n_lo; n <= n_hi; n++) {
            int M = M_fn(n);
            int tm = max_t_fn(n, M);
            bool ok_c7 = (((n - 4) * (n - 4)) / 4 + 7) < M;
            int min_c5 = 1000000000;
            for (int t = 0; t <= tm; t++) {
                int del = 0; for (int j = 0; j < t; j++) del += (3 * (n - j)) / 8;
                min_c5 = min(min_c5, 64 * (M - del) - 13 * (n - t) * (n - t));
            }
            int min_c1 = 1000000000;
            for (int t = 4; t <= tm; t++) {
                for (int r = 0; r <= t - 4; r++) {
                    int s_T = t - r;
                    int d1 = 0;
                    for (int k = 1; k <= r; k++) {
                        int bb = 0;
                        for (int b = 0; b <= s_T; b++) bb = max(bb, (3 * (n - k - b + 1)) / 8 + min(b, 3));
                        d1 += bb;
                    }
                    min_c1 = min(min_c1, M - (((n - r - 4) * (n - r - 4)) / 4 + 10 + d1));
                }
            }
            int min_k44_q4 = 1000000000, min_k44_q0 = 1000000000;
            for (int p = 0; p <= 4; p++) {
                for (int t = 8 - p; t <= tm; t++) {
                    min_k44_q4 = min(min_k44_q4, M - max_e_k44_exact(n, t, p, false));
                    min_k44_q0 = min(min_k44_q0, M - max_e_k44_exact(n, t, p, true));
                }
            }
            int min_nk = 1000000000;
            for (const auto& cfg : configs) {
                int p = cfg.p1 + cfg.p2;
                int s_T = 8 - p;
                int dx_c = cfg.q - cfg.p1;
                int dy_c = (4 - cfg.q) - cfg.p2;
                for (int t = s_T; t <= tm; t++) {
                    int r = t - s_T;
                    int m_gt = n - t;
                    int delta = (3 * m_gt) / 8 + 1;
                    int del_all = 0;
                    for (int j = 0; j < t; j++) del_all += (3 * (n - j)) / 8;
                    int d2_by_ca[5];
                    for (int ca = 0; ca <= 4; ca++) {
                        int s = 0;
                        for (int k = 1; k <= r; k++) {
                            int bb = 0;
                            for (int b = 0; b <= s_T; b++) bb = max(bb, (3 * (n - k - b + 1)) / 8 + min(b, ca));
                            s += bb;
                        }
                        d2_by_ca[ca] = s;
                    }
                    for (const auto& st : cfg.states) {
                        int minX = delta + st.dx;
                        int minY = delta + st.dy;
                        if (minX + minY > m_gt) continue;
                        int d2 = d2_by_ca[st.ca];
                        int ub = -1000000000;
                        for (int y = minY; y <= m_gt - minX; y++) {
                            int x = m_gt - y;
                            int ub_del = x * y - st.miss_gt + del_all;
                            int ub_rwwy = (x + dx_c) * (y + dy_c) + st.C + d2;
                            ub = max(ub, min(ub_del, ub_rwwy));
                        }
                        min_nk = min(min_nk, M - ub);
                    }
                }
            }
            bool pass = ok_c7 && (min_c5 > 0) && (min_c1 >= 1) && (min_k44_q4 >= 1) && (min_k44_q0 >= 1) && (min_nk >= 1);
            if (n >= expected_pass_lo) assert(pass);
            else assert(!pass);
            if (n <= expected_pass_lo + 4 || n == n_hi) {
                cout << "n=" << setw(2) << n << " M=" << setw(3) << M
                     << " PASS=" << (pass ? "TRUE " : "FALSE")
                     << " C7=" << (ok_c7 ? "OK" : "NO")
                     << " C5=" << showpos << setw(4) << min_c5
                     << " C1=" << setw(3) << min_c1
                     << " K44q4=" << setw(3) << min_k44_q4
                     << " K44q0=" << setw(3) << min_k44_q0
                     << " nonK44=" << setw(3) << min_nk << noshowpos << endl;
            }
        }
    };

    run_suite("THEOREM A: f_4(n) = floor((n-3)^2/4) + 6 (expected pass >= 29)", [](int n){ return ((n-3)*(n-3))/4 + 6; }, 28, 45, 29);
    run_suite("THEOREM B: Uniqueness at +5 (expected pass >= 31)",              [](int n){ return ((n-3)*(n-3))/4 + 5; }, 30, 45, 31);
    run_suite("THEOREM C: RWWY Thm 1.5 at +17 (expected pass >= 34)",           [](int n){ return ((n-4)*(n-4))/4 + 17; }, 33, 45, 34);

    cout << "\n=== WITNESS & NEGATIVE CONTROL 3-COLORING CHECKS (C++17 BACKTRACK) ===" << endl;
    for (int n : {29, 30, 31, 32}) {
        Graph g = build_grotzsch_blowup(n);
        int exp_e = ((n - 3) * (n - 3)) / 4 + 5;
        assert(g.edges == exp_e);
        assert(is_triangle_free(g));
        vector<int> col;
        bool col3 = is_3_colorable(g, col);
        assert(!col3);
        cout << "WITNESS G_" << n << ": V=" << g.n << " E=" << g.edges << " K3_free=TRUE 3_colorable=FALSE (chi>=4 verified)" << endl;
    }
    {
        Graph g = build_grotzsch_blowup(29);
        g.adj[0].erase(remove(g.adj[0].begin(), g.adj[0].end(), 1), g.adj[0].end());
        g.adj[1].erase(remove(g.adj[1].begin(), g.adj[1].end(), 0), g.adj[1].end());
        g.edges--;
        vector<int> col;
        bool col3 = is_3_colorable(g, col);
        assert(col3);
        for (int u = 0; u < g.n; u++)
            for (int v : g.adj[u]) assert(col[u] != col[v]);
        cout << "NEGATIVE_CONTROL G_29-(0,1): V=" << g.n << " E=" << g.edges << " 3_colorable=TRUE (valid 3-coloring found & checked)" << endl;
    }
    double elapsed = chrono::duration<double>(chrono::steady_clock::now() - t_start).count();
    cout << "ALL_CPP_CHECKS_PASSED in " << fixed << setprecision(3) << elapsed << "s" << endl;
    return 0;
}
