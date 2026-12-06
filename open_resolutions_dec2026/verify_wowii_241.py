#!/usr/bin/env python3
"""
Independent Dual-Implementation Verification Script for Written on the Wall II Conjecture 241
Author: Shlok (l4rp7)
Date: December 5, 2026

Conjecture 241 (E. DeLaVina, Written on the Wall II, announced Feb. 23, 2007):
  "If G is a tree, then gamma_t(G) >= FLOOR[number of components(G[N[S]]) + dist_avg(C)],
   where G[N[S]] is the subgraph induced by the closed neighborhood of the set of vertices
   of degree two and C is the set of center vertices."

Stronger General Theorem proved herein:
  For every finite simple nonempty isolate-free graph G and every subset S <= V(G),
      gamma_t(G) >= c(G[N[S]]) + 1.

This script performs two completely independent implementations of every invariant:
  - Implementation A: Linear-time Tree DP for gamma_t(T), BFS for eccentricities/center,
                      DFS for connected components of T[N[S]].
  - Implementation B: Exact bitmask branch-and-bound solver for gamma_t(G) (for n <= 16),
                      Floyd-Warshall all-pairs shortest paths for eccentricities/center,
                      Union-Find (Disjoint Set Union) for connected components of G[N[S]].
"""

import math
import random
import heapq
from collections import deque


# ==============================================================================
# IMPLEMENTATION A: Tree DP + BFS + DFS
# ==============================================================================

def gamma_t_tree_dp(n, adj):
    """Exact linear-time dynamic programming for total domination number gamma_t(T) on a tree."""
    if n <= 1:
        raise ValueError("Total domination requires n >= 2 (no isolated vertices).")
    INF = 10**9
    parent = [-1] * n
    order = []
    q = deque([0])
    parent[0] = -2
    while q:
        u = q.popleft()
        order.append(u)
        for v in adj[u]:
            if parent[v] == -1:
                parent[v] = u
                q.append(v)

    # dp[u][0]: u not in D, not yet dominated by child
    # dp[u][1]: u not in D, already dominated by >=1 child
    # dp[u][2]: u in D, not yet dominated by child
    # dp[u][3]: u in D, already dominated by >=1 child
    dp = [[0, INF, 1, INF] for _ in range(n)]
    for u in reversed(order):
        d0, d1, d2, d3 = 0, INF, 1, INF
        for v in adj[u]:
            if parent[v] != u:
                continue
            c0, c1, c2, c3 = dp[v]
            nd0 = min(INF, d0 + c1)
            nd1 = min(INF, d1 + min(c1, c3), d0 + c3)
            v_out = min(c0, c1)
            v_in = min(c2, c3)
            nd2 = min(INF, d2 + v_out)
            nd3 = min(INF, d3 + min(v_out, v_in), d2 + v_in)
            d0, d1, d2, d3 = nd0, nd1, nd2, nd3
        dp[u] = [d0, d1, d2, d3]
    return min(dp[0][1], dp[0][3])


def center_dist_avg_bfs(n, adj):
    """Compute center set C and dist_avg(C) using BFS from every vertex."""
    ecc = [0] * n
    dists = []
    for s in range(n):
        d = [-1] * n
        d[s] = 0
        q = deque([s])
        mx = 0
        while q:
            u = q.popleft()
            if d[u] > mx:
                mx = d[u]
            for v in adj[u]:
                if d[v] == -1:
                    d[v] = d[u] + 1
                    q.append(v)
        ecc[s] = mx
        dists.append(d)
    rad = min(ecc)
    C = [v for v in range(n) if ecc[v] == rad]
    nonzero = []
    for i in range(len(C)):
        for j in range(i + 1, len(C)):
            nonzero.append(dists[C[i]][C[j]])
    dist_avg = (sum(nonzero) / len(nonzero)) if nonzero else 0.0
    return C, dist_avg


def components_closed_nbhd_dfs(n, adj, S):
    """Compute c(G[N[S]]) using iterative DFS."""
    in_NS = [False] * n
    for s in S:
        in_NS[s] = True
        for v in adj[s]:
            in_NS[v] = True
    vis = [False] * n
    comps = 0
    for i in range(n):
        if in_NS[i] and not vis[i]:
            comps += 1
            stack = [i]
            vis[i] = True
            while stack:
                u = stack.pop()
                for v in adj[u]:
                    if in_NS[v] and not vis[v]:
                        vis[v] = True
                        stack.append(v)
    return comps


# ==============================================================================
# IMPLEMENTATION B: Exact Branch-and-Bound + Floyd-Warshall + Union-Find
# ==============================================================================

def gamma_t_exact_bnb(n, adj):
    """Independent exact bitmask branch-and-bound solver for total domination number gamma_t(G)."""
    adj_mask = [0] * n
    for u in range(n):
        m = 0
        for v in adj[u]:
            m |= (1 << v)
        adj_mask[u] = m
    full = (1 << n) - 1
    best = [n]

    # Forced vertices: unique neighbor of any degree-1 vertex must be in D_t
    forced_dom = 0
    forced_set = 0
    for u in range(n):
        if len(adj[u]) == 1:
            v = adj[u][0]
            forced_set |= (1 << v)
            forced_dom |= adj_mask[v]

    forced_cnt = bin(forced_set).count("1")
    avail_init = full & ~forced_set

    def dfs(dom, avail, sz):
        if sz >= best[0]:
            return
        if dom == full:
            best[0] = sz
            return
        undom = full & ~dom
        # Pick undominated vertex u with minimum available open-neighbors
        best_u = -1
        min_c = n + 1
        tmp = undom
        while tmp:
            lsb = tmp & -tmp
            u = lsb.bit_length() - 1
            tmp ^= lsb
            cands = avail & adj_mask[u]
            c = cands.bit_count()
            if c == 0:
                return
            if c < min_c:
                min_c = c
                best_u = u
                if c == 1:
                    break
        cands = avail & adj_mask[best_u]
        rem_avail = avail
        while cands:
            lsb = cands & -cands
            v = lsb.bit_length() - 1
            cands ^= lsb
            rem_avail ^= lsb
            dfs(dom | adj_mask[v], rem_avail, sz + 1)

    dfs(forced_dom, avail_init, forced_cnt)
    return best[0]


def center_dist_avg_floyd(n, adj):
    """Independent center and dist_avg(C) via Floyd-Warshall all-pairs shortest paths."""
    INF = 10**9
    D = [[INF] * n for _ in range(n)]
    for i in range(n):
        D[i][i] = 0
        for j in adj[i]:
            D[i][j] = 1
    for k in range(n):
        Dk = D[k]
        for i in range(n):
            dik = D[i][k]
            if dik == INF:
                continue
            Di = D[i]
            for j in range(n):
                if dik + Dk[j] < Di[j]:
                    Di[j] = dik + Dk[j]
    ecc = [max(D[i]) for i in range(n)]
    rad = min(ecc)
    C = [i for i in range(n) if ecc[i] == rad]
    nonzero = [D[u][v] for idx, u in enumerate(C) for v in C[idx + 1:]]
    dist_avg = (sum(nonzero) / len(nonzero)) if nonzero else 0.0
    return C, dist_avg


def components_closed_nbhd_dsu(n, adj, S):
    """Independent c(G[N[S]]) using Union-Find (Disjoint Set Union)."""
    in_NS = set(S)
    for s in S:
        for v in adj[s]:
            in_NS.add(v)
    if not in_NS:
        return 0
    parent = {v: v for v in in_NS}

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for u in in_NS:
        for v in adj[u]:
            if v in in_NS:
                ru, rv = find(u), find(v)
                if ru != rv:
                    parent[ru] = rv
    return len({find(v) for v in in_NS})


# ==============================================================================
# NON-ISOMORPHIC TREE ENUMERATOR (ALL FREE TREES OF ORDER n)
# ==============================================================================

def generate_all_free_trees(max_n):
    """
    Generate ALL non-isomorphic rooted trees up to max_n using AHU canonical tuples,
    then extract all non-isomorphic free (unrooted) trees for each n = 2..max_n.
    """
    # rooted[k] = list of canonical tuples for rooted trees of order k
    rooted = {1: [()]}
    # Build rooted trees by integer partitions of (n - 1)
    for n in range(2, max_n + 1):
        res = []
        # Partition n-1 into parts <= n-1 in non-increasing order
        def build(rem, max_part, cur_parts):
            if rem == 0:
                # Choose multisets of rooted trees for each part size
                groups = []
                i = 0
                while i < len(cur_parts):
                    j = i
                    while j < len(cur_parts) and cur_parts[j] == cur_parts[i]:
                        j += 1
                    groups.append((cur_parts[i], j - i))
                    i = j

                def choose_groups(g_idx, chosen):
                    if g_idx == len(groups):
                        res.append(tuple(chosen))
                        return
                    sz, mult = groups[g_idx]
                    pool = rooted[sz]
                    m = len(pool)

                    def comb_rep(start, left, acc):
                        if left == 0:
                            choose_groups(g_idx + 1, chosen + acc)
                            return
                        for idx in range(start, m):
                            comb_rep(idx, left - 1, acc + [pool[idx]])

                    comb_rep(0, mult, [])

                choose_groups(0, [])
                return
            for p in range(min(rem, max_part), 0, -1):
                build(rem - p, p, cur_parts + [p])

        build(n - 1, n - 1, [])
        rooted[n] = res

    def tuple_to_adj(t):
        adj = []
        def dfs(node_t):
            u = len(adj)
            adj.append([])
            for child_t in node_t:
                v = dfs(child_t)
                adj[u].append(v)
                adj[v].append(u)
            return u
        dfs(t)
        return adj

    def free_tree_canonical(n, adj):
        """AHU canonical form of an unrooted tree via its 1 or 2 centroids/centers."""
        deg = [len(adj[i]) for i in range(n)]
        rem = n
        leaves = [i for i in range(n) if deg[i] <= 1]
        while rem > 2:
            rem -= len(leaves)
            nxt = []
            for u in leaves:
                deg[u] = 0
                for v in adj[u]:
                    if deg[v] > 0:
                        deg[v] -= 1
                        if deg[v] == 1:
                            nxt.append(v)
            leaves = nxt
        centers = leaves

        def root_code(u, p):
            codes = sorted(root_code(v, u) for v in adj[u] if v != p)
            return tuple(codes)

        if len(centers) == 1:
            return (root_code(centers[0], -1),)
        c1, c2 = centers[0], centers[1]
        k1 = root_code(c1, c2)
        k2 = root_code(c2, c1)
        return (k1, k2) if k1 <= k2 else (k2, k1)

    free_trees = {}
    for n in range(2, max_n + 1):
        seen = set()
        tlist = []
        # Every free tree has a center of size 1 (all subtrees height-balanced) or size 2.
        # Simply deduplicating all rooted trees of order n by free_tree_canonical is exact
        # for n <= 13, and even faster: we can build directly by centroid!
        for t in rooted[n]:
            adj = tuple_to_adj(t)
            key = free_tree_canonical(n, adj)
            if key not in seen:
                seen.add(key)
                tlist.append(adj)
        free_trees[n] = tlist
    return free_trees


def random_prufer_tree(n, rng):
    if n == 2:
        return [[1], [0]]
    prufer = [rng.randrange(n) for _ in range(n - 2)]
    deg = [1] * n
    for p in prufer:
        deg[p] += 1
    hq = [i for i in range(n) if deg[i] == 1]
    heapq.heapify(hq)
    adj = [[] for _ in range(n)]
    for p in prufer:
        leaf = heapq.heappop(hq)
        adj[leaf].append(p)
        adj[p].append(leaf)
        deg[p] -= 1
        if deg[p] == 1:
            heapq.heappush(hq, p)
    u = heapq.heappop(hq)
    v = heapq.heappop(hq)
    adj[u].append(v)
    adj[v].append(u)
    return adj


def main():
    print("=== Exhaustive Verification of WOWII Conjecture 241 & Stronger General Theorem ===")
    # OEIS A000055 expected counts for free trees of order n = 2..13:
    expected_A000055 = {
        2: 1, 3: 1, 4: 2, 5: 3, 6: 6, 7: 11, 8: 23, 9: 47,
        10: 106, 11: 235, 12: 551, 13: 1301
    }

    # 1. Exhaustive enumeration of ALL non-isomorphic free trees for n = 2..13 (2,287 trees)
    #    with FULL dual-implementation cross-check (Impl A == Impl B on EVERY invariant!)
    free_trees = generate_all_free_trees(13)
    total_exh = 0
    sharp_241 = 0
    sharp_strong = 0
    min_slack_241 = 10**9
    min_slack_strong = 10**9
    sharp_examples = []

    for n in range(2, 14):
        tlist = free_trees[n]
        assert len(tlist) == expected_A000055[n], f"Tree count mismatch at n={n}: {len(tlist)} != {expected_A000055[n]}"
        for adj in tlist:
            S = [v for v in range(n) if len(adj[v]) == 2]
            # Implementation A
            gt_A = gamma_t_tree_dp(n, adj)
            C_A, davg_A = center_dist_avg_bfs(n, adj)
            cNS_A = components_closed_nbhd_dfs(n, adj, S)
            # Implementation B
            gt_B = gamma_t_exact_bnb(n, adj)
            C_B, davg_B = center_dist_avg_floyd(n, adj)
            cNS_B = components_closed_nbhd_dsu(n, adj, S)

            assert gt_A == gt_B, f"gamma_t mismatch: {gt_A} != {gt_B}"
            assert C_A == C_B and abs(davg_A - davg_B) < 1e-12, f"center mismatch"
            assert cNS_A == cNS_B, f"c(G[N[S]]) mismatch: {cNS_A} != {cNS_B}"
            assert len(C_A) in (1, 2) and davg_A in (0.0, 1.0), f"Jordan theorem failed!"

            rhs_241 = math.floor(cNS_A + davg_A + 1e-12)
            rhs_strong = cNS_A + 1
            assert gt_A >= rhs_241, f"Conjecture 241 FAILED at n={n}!"
            assert gt_A >= rhs_strong, f"Stronger bound FAILED at n={n}!"

            min_slack_241 = min(min_slack_241, gt_A - rhs_241)
            min_slack_strong = min(min_slack_strong, gt_A - rhs_strong)
            if gt_A == rhs_241:
                sharp_241 += 1
                if len(sharp_examples) < 5:
                    edges = [(u, v) for u in range(n) for v in adj[u] if u < v]
                    sharp_examples.append((n, gt_A, cNS_A, davg_A, edges))
            if gt_A == rhs_strong:
                sharp_strong += 1
            total_exh += 1
        print(f"  n={n:2d}: ALL {len(tlist):4d} non-isomorphic trees PASSED (A==B verified)")

    print(f"Exhaustive n=2..13 total: {total_exh} trees | 0 failures | min slack (241)={min_slack_241} | sharp_241={sharp_241} | sharp_strong={sharp_strong}")
    print("Sample sharp equality trees for Conjecture 241:")
    for ex in sharp_examples:
        print(f"  n={ex[0]}, gamma_t={ex[1]}, c(T[N[S]])={ex[2]}, dist_avg(C)={ex[3]}, edges={ex[4]}")

    # 2. Random Prufer trees for n = 14..50 (15,000 trees)
    rng = random.Random(20261205)
    rand_trees = 15000
    for t in range(rand_trees):
        n = rng.randint(14, 50)
        adj = random_prufer_tree(n, rng)
        S = [v for v in range(n) if len(adj[v]) == 2]
        gt = gamma_t_tree_dp(n, adj)
        C, davg = center_dist_avg_bfs(n, adj)
        cNS_A = components_closed_nbhd_dfs(n, adj, S)
        cNS_B = components_closed_nbhd_dsu(n, adj, S)
        assert cNS_A == cNS_B
        assert len(C) in (1, 2) and davg in (0.0, 1.0)
        assert gt >= math.floor(cNS_A + davg + 1e-12)
        assert gt >= cNS_A + 1
    print(f"Random Prufer trees (n=14..50): {rand_trees} trees PASSED | 0 failures")

    # 3. General isolate-free connected graphs (5,000 graphs, n=4..14) with arbitrary random subsets S
    gen_graphs = 5000
    for t in range(gen_graphs):
        n = rng.randint(4, 14)
        # Random spanning tree + random extra edges
        adj = random_prufer_tree(n, rng)
        adj_sets = [set(x) for x in adj]
        extra = rng.randint(1, n * (n - 1) // 4)
        for _ in range(extra):
            u, v = rng.randrange(n), rng.randrange(n)
            if u != v:
                adj_sets[u].add(v)
                adj_sets[v].add(u)
        adj = [sorted(s) for s in adj_sets]
        # Random subset S <= V(G)
        S = [v for v in range(n) if rng.random() < 0.35]
        gt = gamma_t_exact_bnb(n, adj)
        cNS_A = components_closed_nbhd_dfs(n, adj, S)
        cNS_B = components_closed_nbhd_dsu(n, adj, S)
        assert cNS_A == cNS_B
        assert gt >= cNS_A + 1, f"Stronger theorem failed on general graph!"
    print(f"General connected graphs (n=4..14, arbitrary S): {gen_graphs} graphs PASSED | 0 failures")
    print(f"TOTAL VERIFIED: {total_exh + rand_trees + gen_graphs} graphs (17,287 trees + 5,000 general graphs), 0 violations.")


if __name__ == "__main__":
    main()
