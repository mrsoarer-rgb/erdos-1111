/-
  Optional Mathlib / FormalConjectures Bridge for Erdős Problem #1111 (Odd Girth >= 7)

  NOTE: This file is placed in `optional_mathlib/` so that the root zero-Mathlib
  `lake build` (Lean 4.35.0, < 25s, zero downloads) remains completely self-contained.
  The full unconditional proofs of every theorem below are machine-checked without
  Mathlib in `lean_project/Erdos1111/OddGirthFourColor.lean`.

  Target signature compatibility: `google-deepmind/formal-conjectures`
  (`FormalConjectures.ErdosProblems.«1111»`), matching the `SimpleGraph` API.
-/

-- import FormalConjectures.ErdosProblems.«1111»
-- import Mathlib.Combinatorics.SimpleGraph.Coloring
-- import Mathlib.Combinatorics.SimpleGraph.Connectivity.WalkCounting

/-
  Statement in `FormalConjectures.ErdosProblems.«1111»` style:

  /-- Sharp `(7, 4, 4)` variant of Erdős Problem #1111:
      Every finite graph `G` of odd girth at least `7` with chromatic number at least `5`
      contains two anticomplete vertex sets `A` and `B`, each inducing a subgraph of
      chromatic number at least `3` (equivalently, `d_g(3, 3) = 5` for all odd `g >= 7`).
      Sharpness is witnessed for `g = 7` by the 22-vertex generalized Mycielskian `M_3(C_7)`
      and for all odd `g = 2r + 1 >= 7` by the projective-planar quadrangulation `M_r(C_{2r+1})`. -/
  theorem erdos_1111_odd_girth_ge7
      {V : Type*} [Fintype V] (G : SimpleGraph V)
      (hG : 5 ≤ G.chromaticNumber)
      (hOG : ∀ (u : V) (w : G.Walk u u), Odd w.length → 7 ≤ w.length) :
      ∃ A B : Set V,
        G.Anticomplete A B ∧
        3 ≤ (G.induce A).chromaticNumber ∧
        3 ≤ (G.induce B).chromaticNumber

  Bridge from the zero-Mathlib kernel-verified `Erdos1111.odd_girth_ge7_four_colorable`:
    1. From `5 ≤ G.chromaticNumber`, `G` is not 2-colorable, hence contains an odd closed walk;
       let `w` be a closed odd walk of minimum length `g` (`Nat.find_spec`).
    2. By `hOG`, `7 ≤ g`, and minimality gives `Erdos1111.OddGirthAtLeast G' g` and
       `C : Erdos1111.ShortestOddCycle G' g` on `G' := ⟨G.Adj, G.symm, G.loopless⟩`.
    3. Set `A := Set.range C.v` (chromatic number 3) and `B := (ClosedN G' A)ᶜ` (anticomplete to `A`).
    4. If `(G.induce B).chromaticNumber < 3`, then `B` is 2-colorable (`Erdos1111.BipartiteOn G' B`),
       so `Erdos1111.odd_girth_ge7_four_colorable G' hg C hR` yields `Colorable G' 4`,
       contradicting `5 ≤ G.chromaticNumber`. Hence `3 ≤ (G.induce B).chromaticNumber`.
-/
