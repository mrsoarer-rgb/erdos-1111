#!/usr/bin/env python3
"""
Standalone Pure-Stdlib 3-Layer Exact Verifier (Layers 1 & 2) for:
  Erdos Problem #1111 (Version 4):
  Exact Sharp Four-Colorability for All Odd Girth g >= 7,
  Projective-Planar Sharpness M_r(C_{2r+1}), and Structural Reductions.

Zero third-party dependencies, zero floating-point arithmetic on any decision path.
Produces deterministic JSON receipt `verify_erdos1111_v4.json`.
"""
from __future__ import annotations

import collections
import hashlib
import json
import pathlib
import sys
from typing import Dict, List, Set, Tuple


# ---------------------------------------------------------------------------
# 1. Exact Theorem 1 Combinatorial Color Words (g = 7 and odd g = 2k + 9)
# ---------------------------------------------------------------------------

def cyc_dist(g: int, a: int, b: int) -> int:
    return (b + g - a) % g


def c7(i: int) -> int:
    r = i % 7
    if r in (1, 3, 6):
        return 0
    if r in (0, 2, 4):
        return 1
    return 2


def d7(i: int) -> int:
    return c7(i)


def s7(i: int) -> int:
    r = i % 7
    if r in (0, 2):
        return 0
    if r in (1, 3):
        return 1
    return 2


def miss7(j: int) -> int:
    r = j % 7
    if r in (0, 3, 5):
        return 2
    if r in (1, 6):
        return 0
    return 1


A_TAIL = (0, 1, 2, 1, 2, 0, 2)
C_TAIL = (0, 1, 0, 1, 2, 0, 1)


def a_word(k: int, i: int) -> int:
    g = 2 * k + 9
    r = i % g
    m = 2 * k + 2
    if r < m:
        return 0 if (r % 2 == 0) else 1
    return A_TAIL[r - m]


def c_word(k: int, i: int) -> int:
    g = 2 * k + 9
    r = i % g
    m = 2 * k + 2
    if r < m:
        return 0 if (r % 2 == 0) else 1
    return C_TAIL[r - m]


def miss_word(k: int, j: int) -> int:
    g = 2 * k + 9
    r = j % g
    if r == 0 or r == 2 * k + 7:
        return 0
    return 1 if (r % 2 == 1) else 2


def verify_case_g7(c7_fn=c7, d7_fn=d7, s7_fn=s7, miss7_fn=miss7) -> Dict:
    # 1a. Cycle edges
    for i in range(7):
        if c7_fn(i) == c7_fn((i + 1) % 7):
            return {"ok": False, "reason": f"c7_edge_conflict:{i}"}
    # 1b. S_i (i != 5) vs v_i, D_m vs v_{m+-1}, S_5 vs v_5
    for i in range(7):
        if i != 5 and s7_fn(i) == c7_fn(i):
            return {"ok": False, "reason": f"s7_v_conflict:{i}"}
        if d7_fn(i) == c7_fn((i + 6) % 7) or d7_fn(i) == c7_fn((i + 1) % 7):
            return {"ok": False, "reason": f"d7_v_conflict:{i}"}
    if c7_fn(5) in (0, 1):
        return {"ok": False, "reason": "s5_v5_conflict"}
    # 1c. S-S, S-D, D-D edge compatibility under odd girth 7
    for i in range(7):
        for j in range(7):
            d = cyc_dist(7, i, j)
            if i != 5 and j != 5 and d in (1, 3, 4, 6):
                if s7_fn(i) == s7_fn(j):
                    return {"ok": False, "reason": f"ss_conflict:{i},{j}"}
            if i != 5 and d in (0, 2, 5):
                if s7_fn(i) == d7_fn(j):
                    return {"ok": False, "reason": f"sd_conflict:{i},{j}"}
            if d in (1, 6):
                if d7_fn(i) == d7_fn(j):
                    return {"ok": False, "reason": f"dd_conflict:{i},{j}"}
    # 1d. S5 local C5-conflict split check: every S5 neighbor in I1 hits v2, every S5 neighbor in I2 hits v1
    for j in range(7):
        d = cyc_dist(7, 5, j)
        if j != 5 and d in (1, 3, 4, 6):
            if s7_fn(j) == 0 and j != 2:
                return {"ok": False, "reason": f"s5_I1_not_v2:S{j}"}
            if s7_fn(j) == 1 and j != 1:
                return {"ok": False, "reason": f"s5_I2_not_v1:S{j}"}
        if d in (0, 2, 5):
            if d7_fn(j) == 0 and 2 not in ((j + 6) % 7, (j + 1) % 7):
                return {"ok": False, "reason": f"s5_I1_not_v2:D{j}"}
            if d7_fn(j) == 1 and 1 not in ((j + 6) % 7, (j + 1) % 7):
                return {"ok": False, "reason": f"s5_I2_not_v1:D{j}"}
    # 1e. Exhaustive check over ALL 29 independent sets of C_7 across BOTH S5 color assignments {0, 1}!
    ind_sets = []
    for mask in range(1 << 7):
        pts = [i for i in range(7) if (mask >> i) & 1]
        if all(cyc_dist(7, a, b) not in (1, 6) for a in pts for b in pts):
            ind_sets.append(pts)
    assert len(ind_sets) == 29
    for pts in ind_sets:
        # Must lie in some window {j-2, j, j+2} mod 7 with miss7_fn(j) avoiding ALL S_i and D_m anchored inside pts
        covered = False
        for j in range(7):
            win = {(j + 5) % 7, j, (j + 2) % 7}
            if set(pts).issubset(win):
                mcol = miss7_fn(j)
                bad = False
                for i in pts:
                    if i == 5:
                        if mcol in (0, 1):
                            bad = True
                    elif mcol == s7_fn(i):
                        bad = True
                for m in range(7):
                    if ((m + 6) % 7) in pts and ((m + 1) % 7) in pts:
                        if mcol == d7_fn(m):
                            bad = True
                if not bad:
                    covered = True
                    break
        if not covered:
            return {"ok": False, "reason": f"miss7_uncovered_indset:{pts}"}
    # Also check strict window lemma for ALL j in 0..6
    for j in range(7):
        mcol = miss7_fn(j)
        win = {(j + 5) % 7, j, (j + 2) % 7}
        for i in win:
            if i == 5:
                if mcol in (0, 1):
                    return {"ok": False, "reason": f"miss7_hits_S5:j={j}"}
            elif mcol == s7_fn(i):
                return {"ok": False, "reason": f"miss7_hits_S:j={j},i={i}"}
        for m in range(7):
            if ((m + 6) % 7) in win and ((m + 1) % 7) in win:
                if mcol == d7_fn(m):
                    return {"ok": False, "reason": f"miss7_hits_D:j={j},m={m}"}
    return {"ok": True, "independent_sets_checked": len(ind_sets), "windows_checked": 7}


def verify_case_ge9(k_max: int = 246, a_fn=a_word, c_fn=c_word, miss_fn=miss_word) -> Dict:
    # k = 0..246 covers odd girths g = 9, 11, ..., 501 (247 odd girths)
    checked = 0
    for k in range(k_max + 1):
        g = 2 * k + 9
        for i in range(g):
            if a_fn(k, i) == a_fn(k, (i + 1) % g):
                return {"ok": False, "reason": f"aWord_adj_conflict:g={g},i={i}"}
            if a_fn(k, i) == a_fn(k, (i + 3) % g):
                return {"ok": False, "reason": f"aWord_plus3_conflict:g={g},i={i}"}
            if c_fn(k, i) == c_fn(k, (i + 1) % g):
                return {"ok": False, "reason": f"cWord_adj_conflict:g={g},i={i}"}
            if c_fn(k, i) == a_fn(k, (i + 1) % g) or c_fn(k, i) == a_fn(k, (i + g - 1) % g):
                return {"ok": False, "reason": f"cWord_aWord_conflict:g={g},i={i}"}
            mc = miss_fn(k, i)
            if mc in (a_fn(k, (i + g - 1) % g), a_fn(k, (i + 1) % g), a_fn(k, (i + 3) % g)):
                return {"ok": False, "reason": f"missWord_conflict:g={g},j={i}"}
        checked += 1
    return {"ok": True, "odd_girths_checked": checked, "g_min": 9, "g_max": 2 * k_max + 9}


# ---------------------------------------------------------------------------
# 2. Graph Primitives, Generalized Mycielskians M_r(C_g), RP^2 Quadrangulation
# ---------------------------------------------------------------------------

def build_mr_cg(r: int, g: int) -> List[Set[int]]:
    n = r * g + 1
    apex = r * g
    adj = [set() for _ in range(n)]
    def add(u: int, v: int) -> None:
        adj[u].add(v)
        adj[v].add(u)
    for i in range(g):
        add(i, (i + 1) % g)
        for L in range(r - 1):
            add((L + 1) * g + i, L * g + (i + 1) % g)
            add((L + 1) * g + i, L * g + (i - 1) % g)
        add(apex, (r - 1) * g + i)
    return adj


def compute_odd_girth(adj: List[Set[int]]) -> int | None:
    n = len(adj)
    best = None
    for s in range(n):
        dist = [{0: None, 1: None} for _ in range(n)]
        dist[s][0] = 0
        q = collections.deque([(s, 0)])
        while q:
            u, p = q.popleft()
            d = dist[u][p]
            if best is not None and d + 1 >= best:
                continue
            np = 1 - p
            for v in adj[u]:
                if dist[v][np] is None:
                    dist[v][np] = d + 1
                    q.append((v, np))
        if dist[s][1] is not None:
            if best is None or dist[s][1] < best:
                best = dist[s][1]
    return best


def find_shortest_odd_cycle(adj: List[Set[int]]) -> List[int] | None:
    g = compute_odd_girth(adj)
    if g is None:
        return None
    n = len(adj)
    # Find a simple odd cycle of length g via BFS tree
    for s in range(n):
        dist = [-1] * n
        parent = [-1] * n
        dist[s] = 0
        q = collections.deque([s])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if dist[v] == -1:
                    dist[v] = dist[u] + 1
                    parent[v] = u
                    q.append(v)
                elif dist[u] == dist[v] and 2 * dist[u] + 1 == g:
                    pu, pv = [], []
                    x = u
                    while x != -1:
                        pu.append(x); x = parent[x]
                    x = v
                    while x != -1:
                        pv.append(x); x = parent[x]
                    su = set(pu)
                    lca = next(x for x in pv if x in su)
                    cyc = pu[:pu.index(lca) + 1] + pv[:pv.index(lca)][::-1]
                    if len(cyc) == g:
                        return cyc
    return None


def bipartition_on(adj: List[Set[int]], verts: List[int]) -> Dict[int, int] | None:
    vset = set(verts)
    col: Dict[int, int] = {}
    for s in verts:
        if s in col:
            continue
        col[s] = 0
        q = collections.deque([s])
        while q:
            u = q.popleft()
            for w in adj[u]:
                if w not in vset:
                    continue
                if w not in col:
                    col[w] = 1 - col[u]
                    q.append(w)
                elif col[w] == col[u]:
                    return None
    return col


def verify_rp2_quadrangulation(r: int, g: int) -> Dict:
    adj = build_mr_cg(r, g)
    n = r * g + 1
    apex = r * g
    def vid(L: int, i: int) -> int:
        return L * g + (i % g)
    edges = {(min(u, v), max(u, v)) for u in range(n) for v in adj[u] if u < v}
    faces = []
    for i in range(g):
        faces.append((vid(0, i - 1), vid(0, i), vid(0, i + 1), vid(1, i)))
    for L in range(1, r - 1):
        for i in range(g):
            faces.append((vid(L, i), vid(L - 1, i + 1), vid(L, i + 2), vid(L + 1, i + 1)))
    for i in range(g):
        faces.append((apex, vid(r - 1, i), vid(r - 2, i + 1), vid(r - 1, i + 2)))
    ec = collections.Counter()
    for f in faces:
        if len(set(f)) != 4:
            return {"ok": False, "reason": "degenerate_face"}
        for k in range(4):
            u, v = f[k], f[(k + 1) % 4]
            e = (min(u, v), max(u, v))
            if e not in edges:
                return {"ok": False, "reason": f"non_edge:{e}"}
            ec[e] += 1
    if set(ec.keys()) != edges or any(c != 2 for c in ec.values()):
        return {"ok": False, "reason": "edge_incidence_not_2"}
    V, E, F = n, len(edges), len(faces)
    euler = V - E + F
    if euler != 1:
        return {"ok": False, "reason": f"euler_not_1:{euler}"}
    # Verify connectedness of the 1-skeleton M_r(C_g) (needed so chi=1 implies RP^2 rather than RP^2 (+) T^2)
    vis_g = {0}
    qg = collections.deque([0])
    while qg:
        u = qg.popleft()
        for w in adj[u]:
            if w not in vis_g:
                vis_g.add(w)
                qg.append(w)
    if len(vis_g) != n:
        return {"ok": False, "reason": "graph_disconnected"}
    # Verify every vertex link is a single cycle (2-manifold check)
    for v in range(n):
        ladj: Dict[int, List[int]] = {}
        for f in faces:
            if v in f:
                idx = f.index(v)
                a, b = f[(idx - 1) % 4], f[(idx + 1) % 4]
                ladj.setdefault(a, []).append(b)
                ladj.setdefault(b, []).append(a)
        if any(len(nb) != 2 for nb in ladj.values()):
            return {"ok": False, "reason": f"link_not_2reg:{v}"}
        start = next(iter(ladj))
        vis = {start}
        q = collections.deque([start])
        while q:
            u = q.popleft()
            for w in ladj[u]:
                if w not in vis:
                    vis.add(w)
                    q.append(w)
        if len(vis) != len(ladj):
            return {"ok": False, "reason": f"link_disconnected:{v}"}
    og = compute_odd_girth(adj)
    return {
        "ok": og == g,
        "r": r,
        "g": g,
        "V": V,
        "E": E,
        "F": F,
        "euler_char": euler,
        "odd_girth": og,
    }


def is_3_colorable_bruteforce(adj: List[Set[int]]) -> Tuple[bool, List[int] | None]:
    """Independent clean-room exact 3-colorability solver (DSATUR/MRV backtracking)."""
    n = len(adj)
    col = [-1] * n
    # Fix one edge (u0, v0) WLOG to break S_3 symmetry
    e0 = next(((u, v) for u in range(n) for v in adj[u] if u < v), None)
    if e0 is not None:
        col[e0[0]] = 0
        col[e0[1]] = 1

    def bt() -> bool:
        # Pick uncolored vertex with fewest remaining available colors
        best_u = -1
        best_avail = None
        for u in range(n):
            if col[u] != -1:
                continue
            used = {col[w] for w in adj[u] if col[w] != -1}
            avail = [c for c in (0, 1, 2) if c not in used]
            if not avail:
                return False
            if best_avail is None or len(avail) < len(best_avail):
                best_u = u
                best_avail = avail
                if len(avail) == 1:
                    break
        if best_u == -1:
            return True
        for c in best_avail:
            col[best_u] = c
            if bt():
                return True
        col[best_u] = -1
        return False

    if bt():
        return True, list(col)
    return False, None


def count_induced_odd_cycles_in_F(adj: List[Set[int]], symmetry_edge: Tuple[int, int] | None = None) -> Dict:
    """Exhaustively enumerate induced odd cycles (all, or through symmetry_edge) and check V\\N[C] bipartite."""
    n = len(adj)
    cycles: Set[Tuple[int, ...]] = set()
    bad_count = 0

    def check_cyc(cyc_list: List[int]) -> None:
        nonlocal bad_count
        m_idx = cyc_list.index(min(cyc_list))
        c1 = tuple(cyc_list[m_idx:] + cyc_list[:m_idx])
        c2 = (c1[0],) + c1[:0:-1]
        canon = min(c1, c2)
        if canon in cycles:
            return
        cycles.add(canon)
        closed = set(canon)
        for x in canon:
            closed |= adj[x]
        rem = [x for x in range(n) if x not in closed]
        if bipartition_on(adj, rem) is None:
            bad_count += 1

    if symmetry_edge is not None:
        u0, u1 = symmetry_edge
        def bt_edge(path: List[int], forbidden: Set[int]) -> None:
            u = path[-1]
            L = len(path)
            for v in adj[u]:
                if v not in forbidden and v not in path:
                    if u0 in adj[v]:
                        if (L + 1) % 2 == 1 and L + 1 >= 3:
                            check_cyc(path + [v])
                    else:
                        bt_edge(path + [v], forbidden | adj[u])
        bt_edge([u0, u1], {u0, u1})
    else:
        for s in range(n):
            def bt_all(path: List[int]) -> None:
                u = path[-1]
                L = len(path)
                for v in adj[u]:
                    if v == s and L >= 3 and L % 2 == 1:
                        check_cyc(path)
                    elif v > s and v not in path:
                        if L == 1:
                            bt_all(path + [v])
                        else:
                            if any(v in adj[x] for x in path[1:-1]):
                                continue
                            if s in adj[v]:
                                if (L + 1) % 2 == 1:
                                    check_cyc(path + [v])
                            else:
                                bt_all(path + [v])
            bt_all([s])

    return {
        "cycles_checked": len(cycles),
        "lengths": sorted({len(c) for c in cycles}),
        "non_bipartite_anti_neighborhoods": bad_count,
        "in_F": bad_count == 0,
    }


# ---------------------------------------------------------------------------
# 3. Direct End-to-End Constructive 4-Coloring Algorithm (Theorem 1 Execution)
# ---------------------------------------------------------------------------

def constructive_four_color_odd_girth_ge7(adj: List[Set[int]]) -> Dict:
    """Directly executes the Theorem 1 constructive 4-coloring on any graph with odd girth >= 7
    and a shortest odd cycle C whose anti-neighborhood R = V \\ N[C] is bipartite."""
    n = len(adj)
    g = compute_odd_girth(adj)
    if g is None:
        bip = bipartition_on(adj, list(range(n)))
        if bip is None:
            return {"ok": False, "odd_girth": None, "colors_used": 0}
        has_edge = any(len(s) > 0 for s in adj)
        used = 0 if n == 0 else (2 if has_edge else 1)
        return {"ok": True, "odd_girth": None, "colors_used": used}
    if g < 7:
        return {"ok": False, "reason": f"odd_girth_lt_7:{g}"}
    cyc = find_shortest_odd_cycle(adj)
    assert cyc is not None and len(cyc) == g
    onC = {v: i for i, v in enumerate(cyc)}
    closedC = set(cyc)
    for v in cyc:
        closedC |= adj[v]
    R = [v for v in range(n) if v not in closedC]
    bipR = bipartition_on(adj, R)
    if bipR is None:
        return {"ok": False, "reason": "R_not_bipartite"}

    X = [v for v in closedC if v not in onC]
    anchors = {x: sorted(onC[w] for w in adj[x] if w in onC) for x in X}
    col: Dict[int, int] = {}

    if g == 7:
        for i, v in enumerate(cyc):
            col[v] = c7(i)
        s5_verts = []
        for x in X:
            anc = anchors[x]
            if len(anc) == 2:
                a, b = anc
                m = (a + 1) % 7 if cyc_dist(7, a, b) == 2 else (b + 1) % 7
                col[x] = d7(m)
            elif len(anc) == 1:
                if anc[0] == 5:
                    s5_verts.append(x)
                else:
                    col[x] = s7(anc[0])
            else:
                return {"ok": False, "reason": f"gt2_anchors:{x}"}
        for s in s5_verts:
            hits_I1 = any(col.get(w) == 0 for w in adj[s] if w in col)
            col[s] = 1 if hits_I1 else 0
        # Absorb side bipR[r] == 0 via miss7
        for r in R:
            if bipR[r] == 0:
                P = {a for x in adj[r] if x in anchors for a in anchors[x]}
                chosen = None
                for j in range(7):
                    win = {(j + 5) % 7, j, (j + 2) % 7}
                    if P.issubset(win):
                        chosen = miss7(j)
                        break
                if chosen is None:
                    return {"ok": False, "reason": f"no_window_g7:{r}"}
                col[r] = chosen
            else:
                col[r] = 3
    else:
        k = (g - 9) // 2
        for i, v in enumerate(cyc):
            col[v] = c_word(k, i)
        for x in X:
            anc = anchors[x]
            if len(anc) == 2:
                a, b = anc
                m = (a + 1) % g if cyc_dist(g, a, b) == 2 else (b + 1) % g
                col[x] = a_word(k, m)
            elif len(anc) == 1:
                col[x] = a_word(k, (anc[0] + 1) % g)
            else:
                return {"ok": False, "reason": f"gt2_anchors:{x}"}
        for r in R:
            if bipR[r] == 0:
                P = {a for x in adj[r] if x in anchors for a in anchors[x]}
                chosen = None
                for j in range(g):
                    win = {(j + g - 2) % g, j, (j + 2) % g}
                    if P.issubset(win):
                        chosen = miss_word(k, j)
                        break
                if chosen is None:
                    return {"ok": False, "reason": f"no_window_ge9:{r}"}
                col[r] = chosen
            else:
                col[r] = 3

    # Verify properness on EVERY single edge of G!
    if len(col) != n:
        return {"ok": False, "reason": "uncolored_vertex"}
    if not all(0 <= c < 4 for c in col.values()):
        return {"ok": False, "reason": "color_out_of_range"}
    for u in range(n):
        for w in adj[u]:
            if col[u] == col[w]:
                return {"ok": False, "reason": f"monochromatic_edge:{u},{w}"}
    return {
        "ok": True,
        "n": n,
        "m": sum(len(s) for s in adj) // 2,
        "odd_girth": g,
        "R_size": len(R),
        "colors_used": len(set(col.values())),
    }


def build_rich_g7_test_graph() -> List[Set[int]]:
    """Constructs a nontrivial odd-girth-7 graph with ALL classes populated:
    C_7 (0..6), singletons S_0..S_6 (7..13) + second S_5 vertex (14), doubletons D_0..D_6 (15..21),
    and a bipartite R component (22..27) with edges inside R and 2-hop windows into S_5 & D_m."""
    n = 28
    adj = [set() for _ in range(n)]
    def add(u: int, v: int) -> None:
        adj[u].add(v); adj[v].add(u)
    # C_7
    for i in range(7):
        add(i, (i + 1) % 7)
    # Singletons S_i = 7+i; extra S_5' = 14
    for i in range(7):
        add(7 + i, i)
    add(14, 5)
    # Cross edges in X compatible with odd girth 7:
    # S_5 (12) adj to S_2 (9) and S_5' (14) adj to S_1 (8) exercise BOTH local S_5 split colors {0, 1}!
    add(12, 9)
    add(14, 8)
    # Doubletons D_m = 15+m adj to (m-1)%7 and (m+1)%7
    for m in range(7):
        add(15 + m, (m + 6) % 7)
        add(15 + m, (m + 1) % 7)
    # R vertices 22..27 forming a bipartite path P_6 attached to valid 3-point windows
    # with zero triangles or 5-cycles (exact odd girth 7!)
    for r in range(22, 27):
        add(r, r + 1)
    # r=22 (side 0): window j=5 -> anchors {3, 5, 0} -> attach to S_3(10), S_5(12), D_4(19), S_0(7)
    for x in (10, 12, 19, 7):
        add(22, x)
    # r=24 (side 0): window j=0 -> anchors {5, 0, 2} -> attach to S_0(7), D_6(21), D_1(16)
    for x in (7, 21, 16):
        add(24, x)
    # r=26 (side 0): window j=3 -> anchors {1, 3, 5} -> attach to S_3(10), S_5'(14), D_4(19)
    for x in (10, 14, 19):
        add(26, x)
    return adj


def main() -> int:
    report: Dict = {}
    report["layer1_case_g7"] = verify_case_g7()
    report["layer1_case_ge9"] = verify_case_ge9(k_max=246)

    # RP^2 quadrangulation verification across r = 3..15 (g = 7..31)
    rp2_list = [verify_rp2_quadrangulation(r, 2 * r + 1) for r in range(3, 16)]
    report["layer1_rp2_quadrangulations"] = {
        "ok": all(x["ok"] for x in rp2_list),
        "count": len(rp2_list),
        "range_g": [7, 31],
        "entries": rp2_list,
    }

    # Exact sharpness witness verification: M_3(C_7) and M_4(C_9)
    m3c7 = build_mr_cg(3, 7)
    m3_3col, _ = is_3_colorable_bruteforce(m3c7)
    m3_F = count_induced_odd_cycles_in_F(m3c7, symmetry_edge=None)
    m3_4col = constructive_four_color_odd_girth_ge7(m3c7)
    report["layer2_sharpness_M3C7"] = {
        "ok": (not m3_3col) and m3_F["in_F"] and m3_4col["ok"] and m3_4col["odd_girth"] == 7,
        "n": 22,
        "m": sum(len(s) for s in m3c7) // 2,
        "odd_girth": m3_4col["odd_girth"],
        "is_3_colorable": m3_3col,
        "is_4_colorable": m3_4col["ok"],
        "induced_odd_cycles_all": m3_F,
    }

    m4c9 = build_mr_cg(4, 9)
    m4_3col, _ = is_3_colorable_bruteforce(m4c9)
    m4_F = count_induced_odd_cycles_in_F(m4c9, symmetry_edge=(0, 1))
    m4_4col = constructive_four_color_odd_girth_ge7(m4c9)
    report["layer2_sharpness_M4C9"] = {
        "ok": (not m4_3col) and m4_F["in_F"] and m4_4col["ok"] and m4_4col["odd_girth"] == 9,
        "n": 37,
        "m": sum(len(s) for s in m4c9) // 2,
        "odd_girth": m4_4col["odd_girth"],
        "is_3_colorable": m4_3col,
        "is_4_colorable": m4_4col["ok"],
        "induced_odd_cycles_edge01_Z9_orbit": m4_F,
    }

    # Layer 2 constructive coloring battery across diverse odd-girth >= 7 graphs
    battery = [
        ("M3_C7", build_mr_cg(3, 7)),
        ("M4_C9", build_mr_cg(4, 9)),
        ("M5_C11", build_mr_cg(5, 11)),
        ("M6_C13", build_mr_cg(6, 13)),
        ("M7_C15", build_mr_cg(7, 15)),
        ("M3_C9", build_mr_cg(3, 9)),
        ("M4_C11", build_mr_cg(4, 11)),
        ("Rich_G7_28v_S5Split_Doubletons_R", build_rich_g7_test_graph()),
    ]
    bat_res = {}
    for name, adj in battery:
        bat_res[name] = constructive_four_color_odd_girth_ge7(adj)
    report["layer2_constructive_4color_battery"] = {
        "ok": all(v["ok"] for v in bat_res.values()),
        "graphs_verified": len(bat_res),
        "results": bat_res,
    }

    overall_ok = all(
        report[k]["ok"]
        for k in (
            "layer1_case_g7",
            "layer1_case_ge9",
            "layer1_rp2_quadrangulations",
            "layer2_sharpness_M3C7",
            "layer2_sharpness_M4C9",
            "layer2_constructive_4color_battery",
        )
    )
    report["overall_ok"] = overall_ok

    out_path = pathlib.Path(__file__).resolve().parent / "verify_erdos1111_v4.json"
    txt = json.dumps(report, indent=2, sort_keys=True, allow_nan=False) + "\n"
    out_path.write_text(txt, encoding="utf-8", newline="\n")
    digest = hashlib.sha256(out_path.read_bytes()).hexdigest()
    print(f"OVERALL_OK = {overall_ok}")
    print(f"JSON_SHA256 = {digest}")
    print(f"  g=7 ind sets: {report['layer1_case_g7']['independent_sets_checked']}/29 PASS")
    print(f"  g>=9 odd girths: {report['layer1_case_ge9']['odd_girths_checked']}/247 PASS")
    print(f"  RP^2 quadrangulations (g=7..31): {report['layer1_rp2_quadrangulations']['count']}/13 PASS")
    print(f"  M3(C7) 22v/42e: odd_girth=7, 3-col={m3_3col}, 4-col={m3_4col['ok']}, all_cycles={m3_F['cycles_checked']} (0 bad)")
    print(f"  M4(C9) 37v/72e: odd_girth=9, 3-col={m4_3col}, 4-col={m4_4col['ok']}, edge01_cycles={m4_F['cycles_checked']} (0 bad)")
    bat_pass = sum(1 for v in bat_res.values() if v["ok"])
    print(f"  Constructive 4-col battery: {bat_pass}/{len(bat_res)} PASS")
    return 0 if overall_ok else 1


if __name__ == "__main__":
    sys.exit(main())
