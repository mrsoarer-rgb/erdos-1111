# Erdős Problem #1111: Exact Sharp Four-Colorability for All Odd Girth g ≥ 7

**Author:** Reid Ryo Kawane ([ORCID: 0009-0001-5616-7112](https://orcid.org/0009-0001-5616-7112))  
**Preprint (Version 4):** [https://doi.org/10.5281/zenodo.25208040](https://doi.org/10.5281/zenodo.25208040)  
**Concept DOI (all versions):** [https://doi.org/10.5281/zenodo.24874858](https://doi.org/10.5281/zenodo.24874858)  
**Problem Registry:** [erdosproblems.com/1111](https://www.erdosproblems.com/1111)

## Overview

For the El-Zahar–Erdős function $d(3, 3)$ (Erdős Problem #1111, open in the triangle-free window $6 \le d(3, 3) \le 8$), let $\mathcal{F}$ denote the class of triangle-free graphs containing no two anticomplete odd cycles, and let $\mathcal{F}_g \subseteq \mathcal{F}$ be the subclass of graphs with odd girth at least $g$.

Version 4 completely determines the exact sharp ceiling $\chi^*(\mathcal{F}_g)$ for every odd girth $g \ge 7$, tightening the odd-girth hierarchy $(\chi^*(\mathcal{F}_5), \chi^*(\mathcal{F}_7), \chi^*(\mathcal{F}_{\ge 9}))$ from $(7, 6, 5)$ (White et al., 2026) and $(7, 5, 5)$ (v3) to **$(7, 4, 4)$**:

1. **Theorem 1 (Exact Upper Bound — Lean 4.35.0 verified):** Every graph $G$ that is bipartite or has odd girth $g \ge 7$ possessing a shortest odd cycle $C$ with bipartite anti-neighborhood $R = V \setminus N[C]$ satisfies **$\chi(G) \le 4$** (`odd_girth_ge7_four_colorable`, `odd_girth_ge7_or_bipartite_four_colorable`).
2. **Theorem 2 (Exact Sharpness for All Odd $g \ge 7$):** For every $r \ge 3$ and odd $g = 2r + 1 \ge 7$, the generalized Mycielskian $M_r(C_{2r+1})$ embeds as a connected non-bipartite quadrangulation of $\mathbb{R}P^2$ ($V = rg + 1$, $E = 2rg$, $F = rg$ four-cycle faces, $V - E + F = 1$), forcing every two odd cycles to share a vertex ($M_r(C_{2r+1}) \in \mathcal{F}_g$), exact odd girth $2r + 1$, and $\chi = 4$ by Youngs (1996). Hence **$\chi^*(\mathcal{F}_g) = 4$** and **$d_g(3, 3) = 5$** for all odd $g \ge 7$. At $g = 7$, all four properties of $M_3(C_7)$ are proved inside Lean 4 without topological axioms (`M3C7_odd_girth_7`, `M3C7_no_anticomplete_odd_walks`, `M3C7_four_colorable`, `M3C7_not_three_colorable`).
3. **Corollaries 1a–1b & Proposition 1 (Lean 4.35.0 verified):** Closed-neighborhood $C_5$-domination satisfies $\gamma_{C_5}(G) = 1 \Rightarrow \chi(G) \le 5$ and **$\gamma_{C_5}(G) \le 2 \Rightarrow \chi(G) \le 6$** ($d(3, 3) \le 7$ across all $\gamma_{C_5}(G) \le 2$), alongside $\chi(G) \le \gamma_{\mathrm{odd}}(G) + 2$.
4. **Theorem 3 (BFS-Layer Structural Reduction — Lean 4.35.0 verified):** For any vertex $v$ with an edge in $L_2(v)$ whose 5-cycle has bipartite anti-neighborhood, $L_{\ge 4}(v)$ is bipartite (0 axioms), every odd cycle $O \subseteq L_3(v)$ covers every edge of $L_2(v)$ (0 axioms), and $\chi(G) \le \max(2, \chi(L_2)) + \max(1, \chi(L_3))$ including empty-layer cases.

> **Scope note:** This repository does **not** claim to settle the remaining open odd-girth-5 case $6 \le d(3, 3) \le 8$.

## Quick Reproduction

### 1. Standalone Zero-Mathlib Lean 4.35.0 Build (`< 25s`, zero downloads)

```bash
cd lean_project
lake build
lake env lean PrintAxioms.lean
```

- **2,504 lines**, **0 `sorry`**, **0 `native_decide`**, **0 warnings**.
- Axioms: `bfs_layer_four_bipartite` and `bfs_layer_three_vertex_cover` depend on **0 axioms**; all other exported declarations use strictly Lean core `[propext, Classical.choice, Quot.sound]` (see `lean_project/LEAN_AXIOMS.txt`).
- Optional Mathlib / `FormalConjectures` signature bridge is provided in `optional_mathlib/Erdos1111OddGirthGe7.lean` (kept outside root `lake build` so no Mathlib download is required).

### 2. Pure-Stdlib Python 3 Exact Verification & 12/12 Hostile Mutation Suite

```bash
python3 -B verification/verify_erdos1111_v4.py
python3 -B verification/mutate_erdos1111_v4.py
```

Checks: `29/29` $g = 7$ independent sets, `247/247` odd girths $g \in [9, 501]$, `13/13` explicit $\mathbb{R}P^2$ 2-manifold quadrangulations ($g \in [7, 31]$), exhaustive non-3-colorability and induced-cycle $\mathcal{F}$-audits for $M_3(C_7)$ (`218` cycles) and $M_4(C_9)$ (`813` $\mathbb{Z}_9$-orbit cycles), an 8-graph constructive 4-coloring battery, and `12/12` hostile tamper controls.

## Cryptographic Checksums (SHA-256)

| Artifact | SHA-256 |
| :--- | :--- |
| `lean_project/Erdos1111/OddGirthFourColor.lean` | `45e95fae8bdd48eb1dbf39bf87788a2e54beac7bd9465ea6db597a96f375a80c` |
| `verification/verify_erdos1111_v4.json` | `c8733c7280fedf94db0a946d639f71e84448d55802fdda02183fcf156617751a` |
| `verification/mutate_erdos1111_v4.json` | `101da23b5c2a19d9802427cedc97e679ef91e9374844a67cd2937e7d81b8716c` |

## AI & Verification Disclosure

LLMs assisted with proof structuring, Lean tactic drafting, verification script construction, and manuscript typesetting. Every formal proof in `OddGirthFourColor.lean` was independently verified by the Lean 4.35.0 kernel, and all computational checks and mutation controls were deterministically replayed with identical SHA-256 receipts across independent x86_64 and aarch64 architectures.

## License

- Lean 4 & Python verification code: **MIT License** (`LICENSE`).
- Preprint PDF & verification receipts (Zenodo): **CC-BY-4.0**.
