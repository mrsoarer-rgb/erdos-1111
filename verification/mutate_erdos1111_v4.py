#!/usr/bin/env python3
"""
Layer 3 — Hostile Mutation & Negative-Control Suite for Erdos Problem #1111 (v4).
Asserts that EVERY injected mathematical/structural flaw is REJECTED for the exact
intended reason (zero accidental passes or misrouted rejections).
"""
from __future__ import annotations

import hashlib
import json
import pathlib
import sys

import verify_erdos1111_v4 as v


def run_mutations() -> dict:
    results = []

    def record(cid: str, desc: str, passed: bool, detail: str) -> None:
        results.append({"id": cid, "description": desc, "rejected_as_intended": passed, "detail": detail})

    # M1: Flip one entry of s7 (s7(0): 0 -> 1) -> must reject on s7_v_conflict:0
    res = v.verify_case_g7(s7_fn=lambda i: 1 if i % 7 == 0 else v.s7(i))
    record("M1_flip_s7", "Flip s7(0) from 0 to 1", (not res["ok"]) and res["reason"] == "s7_v_conflict:0", str(res))

    # M2: Flip miss7(3) from 2 to 0 -> specifically collides with S_5 split on independent set [1, 5]!
    res = v.verify_case_g7(miss7_fn=lambda j: 0 if j % 7 == 3 else v.miss7(j))
    record("M2_flip_miss7_S5", "Flip miss7(3) from 2 to 0 (collides specifically with S_5 split on [1,5])",
           (not res["ok"]) and res["reason"] == "miss7_uncovered_indset:[1, 5]", str(res))

    # M3: Flip one entry of aWord at k=0, i=4 (2 -> 1) -> must reject on aWord_plus3_conflict:g=9,i=1
    res = v.verify_case_ge9(k_max=5, a_fn=lambda k, i: 1 if (k == 0 and i % 9 == 4) else v.a_word(k, i))
    record("M3_flip_aWord", "Flip aWord(0, 4) from 2 to 1 at g=9 (distance-3 collision with i=1)",
           (not res["ok"]) and res["reason"] == "aWord_plus3_conflict:g=9,i=1", str(res))

    # M4: Flip one entry of cWord at k=1, i=4 (0 -> 1) -> must reject on cWord_adj_conflict:g=11,i=3
    res = v.verify_case_ge9(k_max=5, c_fn=lambda k, i: 1 if (k == 1 and i % 11 == 4) else v.c_word(k, i))
    record("M4_flip_cWord", "Flip cWord(1, 4) from 0 to 1 at g=11",
           (not res["ok"]) and res["reason"].startswith("cWord_adj_conflict:g=11"), str(res))

    # M5: Flip one entry of missWord at k=2, j=11 (0 -> 2) -> must reject on missWord_conflict:g=13,j=11
    res = v.verify_case_ge9(k_max=5, miss_fn=lambda k, j: 2 if (k == 2 and j % 13 == 11) else v.miss_word(k, j))
    record("M5_flip_missWord", "Flip missWord(2, 11) from 0 to 2 at g=13 (collides with a(10)=2)",
           (not res["ok"]) and res["reason"] == "missWord_conflict:g=13,j=11", str(res))

    # M6: Delete single critical edge (0, 1) from M_3(C_7) -> must become 3-colorable!
    m3 = v.build_mr_cg(3, 7)
    m3[0].remove(1); m3[1].remove(0)
    is3, col3 = v.is_3_colorable_bruteforce(m3)
    valid3 = is3 and col3 is not None and all(col3[u] != col3[w] for u in range(22) for w in m3[u])
    record("M6_M3C7_drop_edge", "Delete edge (0,1) from M_3(C_7) -> drops chi from 4 to 3",
           valid3, f"is_3_colorable={is3}, verified_proper={valid3}")

    # M7: Add single shortcut chord (0, 2) to M_3(C_7) -> odd girth drops to 3
    m3_tri = v.build_mr_cg(3, 7)
    m3_tri[0].add(2); m3_tri[2].add(0)
    res = v.constructive_four_color_odd_girth_ge7(m3_tri)
    record("M7_M3C7_add_triangle", "Add chord (0,2) to M_3(C_7) -> odd girth drops to 3",
           (not res["ok"]) and res["reason"] == "odd_girth_lt_7:3", str(res))

    # M8: Add 5-cycle shortcut chord (0, 3) to M_3(C_7) -> remains triangle-free, odd girth drops to 5
    m3_c5 = v.build_mr_cg(3, 7)
    m3_c5[0].add(3); m3_c5[3].add(0)
    res = v.constructive_four_color_odd_girth_ge7(m3_c5)
    record("M8_M3C7_add_C5_shortcut", "Add chord (0,3) to M_3(C_7) -> triangle-free but odd girth drops to 5",
           (not res["ok"]) and res["reason"] == "odd_girth_lt_7:5", str(res))

    # M9: Delete single edge (0, 1) from M_4(C_9) -> drops chi from 4 to 3!
    m4 = v.build_mr_cg(4, 9)
    m4[0].remove(1); m4[1].remove(0)
    is3_4, col3_4 = v.is_3_colorable_bruteforce(m4)
    valid3_4 = is3_4 and col3_4 is not None and all(col3_4[u] != col3_4[w] for u in range(37) for w in m4[u])
    record("M9_M4C9_drop_edge", "Delete edge (0,1) from M_4(C_9) -> drops chi from 4 to 3",
           valid3_4, f"is_3_colorable={is3_4}, verified_proper={valid3_4}")

    # M10: Disjoint union C_7 (+) C_7 (14v, odd girth 7, NOT in F) -> rejected by BOTH coloring and F-audit!
    c7_disj = [set() for _ in range(14)]
    for i in range(7):
        c7_disj[i].add((i + 1) % 7); c7_disj[(i + 1) % 7].add(i)
        c7_disj[7 + i].add(7 + (i + 1) % 7); c7_disj[7 + (i + 1) % 7].add(7 + i)
    res = v.constructive_four_color_odd_girth_ge7(c7_disj)
    res_f = v.count_induced_odd_cycles_in_F(c7_disj)
    record("M10_C7_disjoint_C7", "Disjoint C_7 (+) C_7 rejected by both R-bipartiteness and induced-cycle F-audit",
           (not res["ok"]) and res["reason"] == "R_not_bipartite" and (not res_f["in_F"]) and res_f["non_bipartite_anti_neighborhoods"] == 2,
           f"col={res}, F={res_f}")

    # M11: Odd-girth-5 witness M_2(C_5) (Grotzsch graph, 11v, odd girth 5, chi=4) -> rejected by odd_girth_lt_7:5!
    m2c5 = v.build_mr_cg(2, 5)
    res = v.constructive_four_color_odd_girth_ge7(m2c5)
    record("M11_Grotzsch_odd_girth_5", "Grotzsch graph M_2(C_5) (11v, odd girth 5)",
           (not res["ok"]) and res["reason"] == "odd_girth_lt_7:5", str(res))

    # M12: Even cycle M_3(C_8) -> fails 2-manifold apex-link condition (gcd(2, 8) = 2 != 1 -> disconnected link!)
    res_rp2 = v.verify_rp2_quadrangulation(3, 8)
    record("M12_RP2_even_g8_fails", "Even cycle M_3(C_8) rejected by 2-manifold vertex-link check (gcd(2,8)=2)",
           (not res_rp2["ok"]) and res_rp2["reason"] == "link_disconnected:24", str(res_rp2))

    all_ok = all(r["rejected_as_intended"] for r in results)
    out = {"overall_ok": all_ok, "mutations_passed": sum(1 for r in results if r["rejected_as_intended"]), "total": len(results), "results": results}
    out_path = pathlib.Path(__file__).resolve().parent / "mutate_erdos1111_v4.json"
    txt = json.dumps(out, indent=2, sort_keys=True, allow_nan=False) + "\n"
    out_path.write_text(txt, encoding="utf-8", newline="\n")
    digest = hashlib.sha256(out_path.read_bytes()).hexdigest()
    print(f"MUTATION_SUITE_OK = {all_ok} ({out['mutations_passed']}/{out['total']})")
    print(f"MUTATE_JSON_SHA256 = {digest}")
    for r in results:
        print(f"  [{'PASS' if r['rejected_as_intended'] else 'FAIL'}] {r['id']}: {r['detail']}")
    return out


if __name__ == "__main__":
    out = run_mutations()
    sys.exit(0 if out["overall_ok"] else 1)
