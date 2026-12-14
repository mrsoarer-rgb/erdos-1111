/-
  Erdos Problem #1111: Exact Sharp Four-Colorability for All Odd Girth g >= 7
  and Odd-Girth-5 Structural Corollaries

  Standalone Zero-Mathlib Lean 4.35.0 Formalization (Zero sorry, Zero native_decide, Zero warnings).
  Proves unconditionally:
    1. Main Theorem (`odd_girth_ge7_four_colorable` and `odd_girth_ge7_or_bipartite_four_colorable`):
       Every graph G of odd girth g >= 7 containing a shortest odd cycle C whose
       anti-neighborhood R = V \ N[C] is bipartite (as well as every bipartite graph)
       is 4-colorable (chi(G) <= 4), establishing the exact sharp bound chi*(F_g) = 4
       (equivalently d_g(3, 3) = 5) for all odd g >= 7.
    2. Corollaries (`one_vertex_C5_domination_complete`, `two_vertex_C5_domination_complete`):
       If G is triangle-free and G - N[v] (resp. G - N[{u,v}]) is either bipartite or has
       odd girth >= 7 with a shortest odd cycle having bipartite anti-neighborhood, then
       chi(G) <= 5 (resp. chi(G) <= 6, establishing d(3,3) <= 7 for closed-neighborhood
       C5-domination number gamma_{C5}(G) <= 2).
    3. Proposition 1 (`domination_chromatic_bound`):
       For every triangle-free graph G, if T has size k and G - N[T] is bipartite,
       then G is (k + 2)-colorable.
    4. BFS-Layer Theorem (`bfs_layer_four_bipartite`, `bfs_layer_three_vertex_cover`,
       `bfs_layer_chromatic_bound`):
       For any vertex v in a triangle-free graph G with an edge in L_2(v) whose induced
       5-cycle has bipartite anti-neighborhood: L_{>=4}(v) is bipartite, every odd cycle
       O in L_3(v) covers every edge of L_2(v), and chi(G) <= max(2, chi(L_2)) + max(1, chi(L_3))
       (including empty-layer cases k2 = 0 or k3 = 0 via induced-subgraph colorings).
    5. Sharpness (`M3C7_odd_girth_7`, `M3C7_no_anticomplete_odd_walks`,
       `M3C7_four_colorable`, `M3C7_not_three_colorable`):
       The 22-vertex generalized Mycielskian M_3(C_7) has odd girth 7, has no two
       anticomplete odd closed walks (M_3(C_7) in F), and has exact chromatic number 4
       (proving chi*(F_7) = 4, d_7(3,3) = 5 sharp).
-/

namespace Erdos1111

section CoreGraphs

/-- Undirected loopless graph on arbitrary vertex type `V`. -/
structure Graph (V : Type u) where
  adj : V → V → Prop
  symm : ∀ {u v}, adj u v → adj v u
  loopless : ∀ v, ¬ adj v v

/-- Induced subgraph of `G` on `{v // P v}`. -/
def Graph.induce {V : Type u} (G : Graph V) (P : V → Prop) : Graph {v // P v} where
  adj a b := G.adj a.val b.val
  symm h := G.symm h
  loopless a := G.loopless a.val

/-- Walks of exact edge length `n` in `G`. -/
inductive Walk {V : Type u} (G : Graph V) : V → V → Nat → Prop
  | nil (u : V) : Walk G u u 0
  | cons {u w v : V} {n : Nat} : G.adj u w → Walk G w v n → Walk G u v (n + 1)

theorem Walk.append {V : Type u} {G : Graph V} {u v w : V} {m n : Nat}
    (p : Walk G u v m) (q : Walk G v w n) : Walk G u w (m + n) := by
  induction p with
  | nil _ => simpa [Nat.zero_add] using q
  | cons h _ ih =>
    have h1 := Walk.cons h (ih q)
    simpa [Nat.succ_add] using h1

theorem Walk.symm {V : Type u} {G : Graph V} {u v : V} {n : Nat}
    (p : Walk G u v n) : Walk G v u n := by
  induction p with
  | nil x => exact Walk.nil x
  | cons h _ ih =>
    have step : Walk G _ _ 1 := Walk.cons (G.symm h) (Walk.nil _)
    exact Walk.append ih step

/-- `G` has odd girth at least `g`: no closed odd walk of length `< g`. -/
def OddGirthAtLeast {V : Type u} (G : Graph V) (g : Nat) : Prop :=
  ∀ u L, L % 2 = 1 → L < g → ¬ Walk G u u L

/-- Triangle-freeness is equivalent to `OddGirthAtLeast G 5` (no 1- or 3-walks). -/
theorem triangleFree_of_oddGirthAtLeast {V : Type u} {G : Graph V} {g : Nat}
    (hg : 5 ≤ g) (hG : OddGirthAtLeast G g) {u v w : V}
    (h1 : G.adj u v) (h2 : G.adj v w) (h3 : G.adj w u) : False :=
  hG u 3 (by decide) (by omega) (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.nil u))))

/-- Proper `k`-coloring of `G`. -/
def ProperColoring {V : Type u} (G : Graph V) (k : Nat) (f : V → Fin k) : Prop :=
  ∀ u v, G.adj u v → f u ≠ f v

/-- `G` is `k`-colorable. -/
def Colorable {V : Type u} (G : Graph V) (k : Nat) : Prop :=
  ∃ f : V → Fin k, ProperColoring G k f

/-- Induced subgraph on predicate `S` is bipartite (2-colorable). -/
def BipartiteOn {V : Type u} (G : Graph V) (S : V → Prop) : Prop :=
  ∃ c : V → Bool, ∀ u v, S u → S v → G.adj u v → c u ≠ c v

/-- Closed neighborhood of a set `S`. -/
def ClosedN {V : Type u} (G : Graph V) (S : V → Prop) (x : V) : Prop :=
  S x ∨ ∃ u, S u ∧ G.adj u x

/-- Shortest odd cycle of length `g` in `G`. -/
structure ShortestOddCycle {V : Type u} (G : Graph V) (g : Nat) where
  g_odd : g % 2 = 1
  g_pos : 0 < g
  oddGirth : OddGirthAtLeast G g
  v : Fin g → V
  adj_next : ∀ i : Fin g, G.adj (v i) (v ⟨(i.val + 1) % g, Nat.mod_lt _ g_pos⟩)

/-- Clockwise distance `(b + g - a) % g` on `Z_g`. -/
def cycDist (g a b : Nat) : Nat := (b + g - a) % g

theorem cycle_walk_cw {V : Type u} {G : Graph V} {g : Nat}
    (C : ShortestOddCycle G g) (a : Fin g) :
    ∀ L : Nat, Walk G (C.v a) (C.v ⟨(a.val + L) % g, Nat.mod_lt _ C.g_pos⟩) L
  | 0 => by
    have heq : (⟨(a.val + 0) % g, Nat.mod_lt _ C.g_pos⟩ : Fin g) = a := by
      apply Fin.ext; simp [Nat.mod_eq_of_lt a.isLt]
    rw [heq]; exact Walk.nil (C.v a)
  | L + 1 => by
    have ih := cycle_walk_cw C a L
    let mid : Fin g := ⟨(a.val + L) % g, Nat.mod_lt _ C.g_pos⟩
    have step : Walk G (C.v mid) (C.v ⟨(mid.val + 1) % g, Nat.mod_lt _ C.g_pos⟩) 1 :=
      Walk.cons (C.adj_next mid) (Walk.nil _)
    have hmod : (mid.val + 1) % g = (a.val + (L + 1)) % g := by
      show ((a.val + L) % g + 1) % g = (a.val + (L + 1)) % g
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    have hfin : (⟨(mid.val + 1) % g, Nat.mod_lt _ C.g_pos⟩ : Fin g) =
                ⟨(a.val + (L + 1)) % g, Nat.mod_lt _ C.g_pos⟩ := Fin.ext hmod
    rw [hfin] at step
    exact Walk.append ih step

/-- Walk along `C` from `C.v a` to `C.v b` of length `cycDist g a b`. -/
theorem cycle_walk_to_cw {V : Type u} {G : Graph V} {g : Nat}
    (C : ShortestOddCycle G g) (a b : Fin g) :
    Walk G (C.v a) (C.v b) (cycDist g a.val b.val) := by
  have hw := cycle_walk_cw C a (cycDist g a.val b.val)
  have hmod : (a.val + cycDist g a.val b.val) % g = b.val := by
    unfold cycDist
    have ha := a.isLt; have hb := b.isLt
    by_cases hle : a.val ≤ b.val
    · have h1 : (b.val + g - a.val) % g = b.val - a.val := by
        have : b.val + g - a.val = (b.val - a.val) + g := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      have : a.val + (b.val - a.val) = b.val := by omega
      rw [this, Nat.mod_eq_of_lt hb]
    · have h1 : (b.val + g - a.val) % g = b.val + g - a.val :=
        Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have : a.val + (b.val + g - a.val) = b.val + g := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  have hfin : (⟨(a.val + cycDist g a.val b.val) % g, Nat.mod_lt _ C.g_pos⟩ : Fin g) = b :=
    Fin.ext hmod
  rw [hfin] at hw
  exact hw

/-- Counterclockwise walk along `C` from `C.v b` to `C.v a` of length `g - cycDist g a b` (when `a ≠ b`). -/
theorem cycle_walk_to_ccw {V : Type u} {G : Graph V} {g : Nat}
    (C : ShortestOddCycle G g) (a b : Fin g) (hne : a ≠ b) :
    Walk G (C.v b) (C.v a) (g - cycDist g a.val b.val) := by
  have hw := cycle_walk_to_cw C b a
  have hsum : cycDist g b.val a.val = g - cycDist g a.val b.val := by
    unfold cycDist
    have ha := a.isLt; have hb := b.isLt
    have hval : a.val ≠ b.val := fun h => hne (Fin.ext h)
    by_cases hlt : a.val < b.val
    · have h1 : (b.val + g - a.val) % g = b.val - a.val := by
        have : b.val + g - a.val = (b.val - a.val) + g := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : (a.val + g - b.val) % g = a.val + g - b.val :=
        Nat.mod_eq_of_lt (by omega)
      omega
    · have h1 : (b.val + g - a.val) % g = b.val + g - a.val :=
        Nat.mod_eq_of_lt (by omega)
      have h2 : (a.val + g - b.val) % g = a.val - b.val := by
        have : a.val + g - b.val = (a.val - b.val) + g := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
  rw [← hsum]
  exact hw

/-- Master Shortcut Bound: Any walk of length `m` between `C.v a` and `C.v b`
    restricts `d = cycDist g a b` against the odd girth `g`. -/
theorem walk_chord_bound {V : Type u} {G : Graph V} {g : Nat}
    (C : ShortestOddCycle G g) {a b : Fin g} {m : Nat}
    (w : Walk G (C.v a) (C.v b) m) :
    let d := cycDist g a.val b.val
    ((d + m) % 2 = 1 → g ≤ d + m) ∧
    (a ≠ b → (g - d + m) % 2 = 1 → g ≤ g - d + m) := by
  intro d
  constructor
  · intro hodd
    exact Classical.byContradiction fun hlt => by
      have hlt' : d + m < g := by omega
      have wc := Walk.append (cycle_walk_to_cw C a b) (Walk.symm w)
      exact C.oddGirth (C.v a) (d + m) hodd hlt' wc
  · intro hne hodd
    exact Classical.byContradiction fun hlt => by
      have hlt' : g - d + m < g := by omega
      have wc := Walk.append (cycle_walk_to_ccw C a b hne) w
      exact C.oddGirth (C.v b) (g - d + m) hodd hlt' wc

/-- Vertices of a shortest odd cycle are automatically distinct (`C.v` is injective). -/
theorem cycle_v_inj {V : Type u} {G : Graph V} {g : Nat}
    (C : ShortestOddCycle G g) {a b : Fin g} (h : C.v a = C.v b) : a = b := by
  exact Classical.byContradiction fun hne => by
    have w : Walk G (C.v a) (C.v b) 0 := h ▸ Walk.nil (C.v a)
    have ⟨h1, h2⟩ := walk_chord_bound C w
    have hd_lt : cycDist g a.val b.val < g := Nat.mod_lt _ C.g_pos
    have hd_pos : 0 < cycDist g a.val b.val := by
      unfold cycDist
      have ha := a.isLt; have hb := b.isLt
      have hval : a.val ≠ b.val := fun e => hne (Fin.ext e)
      by_cases hlt : a.val < b.val
      · have : (b.val + g - a.val) % g = b.val - a.val := by
          have : b.val + g - a.val = (b.val - a.val) + g := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · have : (b.val + g - a.val) % g = b.val + g - a.val := Nat.mod_eq_of_lt (by omega)
        omega
    have hodd := C.g_odd
    by_cases hp : cycDist g a.val b.val % 2 = 1
    · have := h1 (by omega); omega
    · have := h2 hne (by omega); omega

/-- A shortest odd cycle is chordless: `C.v a` is adjacent to `C.v b` iff `cycDist g a b ∈ {1, g-1}`. -/
theorem cycle_chordless {V : Type u} {G : Graph V} {g : Nat}
    (C : ShortestOddCycle G g) {a b : Fin g} (hadj : G.adj (C.v a) (C.v b)) :
    cycDist g a.val b.val = 1 ∨ cycDist g a.val b.val = g - 1 := by
  have hne : a ≠ b := fun h => G.loopless (C.v a) (h ▸ hadj)
  have w : Walk G (C.v a) (C.v b) 1 := Walk.cons hadj (Walk.nil _)
  have ⟨h1, h2⟩ := walk_chord_bound C w
  have hd_lt : cycDist g a.val b.val < g := Nat.mod_lt _ C.g_pos
  have hd_pos : 0 < cycDist g a.val b.val := by
    unfold cycDist
    have ha := a.isLt; have hb := b.isLt
    have hval : a.val ≠ b.val := fun e => hne (Fin.ext e)
    by_cases hlt : a.val < b.val
    · have : (b.val + g - a.val) % g = b.val - a.val := by
        have : b.val + g - a.val = (b.val - a.val) + g := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have : (b.val + g - a.val) % g = b.val + g - a.val := Nat.mod_eq_of_lt (by omega)
      omega
  have hodd := C.g_odd
  by_cases hp : cycDist g a.val b.val % 2 = 0
  · have := h1 (by omega); omega
  · have := h2 hne (by omega); omega

/-- Two `C`-neighbors of the same vertex `x` lie at `cycDist ∈ {0, 2, g-2}`. -/
theorem common_nbr_cycDist {V : Type u} {G : Graph V} {g : Nat}
    (C : ShortestOddCycle G g) {x : V} {a b : Fin g}
    (ha : G.adj x (C.v a)) (hb : G.adj x (C.v b)) :
    cycDist g a.val b.val = 0 ∨ cycDist g a.val b.val = 2 ∨ cycDist g a.val b.val = g - 2 := by
  by_cases hne : a = b
  · left; subst hne; unfold cycDist
    have : a.val + g - a.val = g := by omega
    rw [this, Nat.mod_self]
  · have w : Walk G (C.v a) (C.v b) 2 := Walk.cons (G.symm ha) (Walk.cons hb (Walk.nil _))
    have ⟨h1, h2⟩ := walk_chord_bound C w
    have hd_lt : cycDist g a.val b.val < g := Nat.mod_lt _ C.g_pos
    have hd_pos : 0 < cycDist g a.val b.val := by
      unfold cycDist
      have ha' := a.isLt; have hb' := b.isLt
      have hval : a.val ≠ b.val := fun e => hne (Fin.ext e)
      by_cases hlt : a.val < b.val
      · have : (b.val + g - a.val) % g = b.val - a.val := by
          have : b.val + g - a.val = (b.val - a.val) + g := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · have : (b.val + g - a.val) % g = b.val + g - a.val := Nat.mod_eq_of_lt (by omega)
        omega
    have hodd := C.g_odd
    by_cases hp : cycDist g a.val b.val % 2 = 1
    · have := h1 (by omega); omega
    · have := h2 hne (by omega); omega

/-- Edge `x -- y` with `x -- C.v a` and `y -- C.v b` forces `cycDist g a b ∈ {1, 3, g-3, g-1}` (for `g >= 7`). -/
theorem edge_anchors_cycDist {V : Type u} {G : Graph V} {g : Nat} (hg : 7 ≤ g)
    (C : ShortestOddCycle G g) {x y : V} {a b : Fin g}
    (hxy : G.adj x y) (ha : G.adj x (C.v a)) (hb : G.adj y (C.v b)) :
    cycDist g a.val b.val = 1 ∨ cycDist g a.val b.val = 3 ∨
    cycDist g a.val b.val = g - 3 ∨ cycDist g a.val b.val = g - 1 := by
  have hne : a ≠ b := by
    intro e; subst e
    exact triangleFree_of_oddGirthAtLeast (by omega) C.oddGirth hxy hb (G.symm ha)
  have w : Walk G (C.v a) (C.v b) 3 :=
    Walk.cons (G.symm ha) (Walk.cons hxy (Walk.cons hb (Walk.nil _)))
  have ⟨h1, h2⟩ := walk_chord_bound C w
  have hd_lt : cycDist g a.val b.val < g := Nat.mod_lt _ C.g_pos
  have hd_pos : 0 < cycDist g a.val b.val := by
    unfold cycDist
    have ha' := a.isLt; have hb' := b.isLt
    have hval : a.val ≠ b.val := fun e => hne (Fin.ext e)
    by_cases hlt : a.val < b.val
    · have : (b.val + g - a.val) % g = b.val - a.val := by
        have : b.val + g - a.val = (b.val - a.val) + g := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have : (b.val + g - a.val) % g = b.val + g - a.val := Nat.mod_eq_of_lt (by omega)
      omega
  have hodd := C.g_odd
  by_cases hp : cycDist g a.val b.val % 2 = 0
  · have := h1 (by omega); omega
  · have := h2 hne (by omega); omega

/-- Two-hop anchors `C.v a -- x1 -- r -- x2 -- C.v b` restrict `cycDist g a b`:
    for `g = 7`, `d ∉ {1, 6}`; for odd `g ≥ 9`, `d ∈ {0, 2, 4, g-4, g-2}`. -/
theorem two_hop_anchors_cycDist {V : Type u} {G : Graph V} {g : Nat} (_hg : 7 ≤ g)
    (C : ShortestOddCycle G g) {r x1 x2 : V} {a b : Fin g}
    (hr1 : G.adj r x1) (hr2 : G.adj r x2) (ha : G.adj x1 (C.v a)) (hb : G.adj x2 (C.v b)) :
    (g = 7 → cycDist 7 a.val b.val ≠ 1 ∧ cycDist 7 a.val b.val ≠ 6) ∧
    (9 ≤ g → cycDist g a.val b.val = 0 ∨ cycDist g a.val b.val = 2 ∨
             cycDist g a.val b.val = 4 ∨ cycDist g a.val b.val = g - 4 ∨
             cycDist g a.val b.val = g - 2) := by
  have w : Walk G (C.v a) (C.v b) 4 :=
    Walk.cons (G.symm ha) (Walk.cons (G.symm hr1) (Walk.cons hr2 (Walk.cons hb (Walk.nil _))))
  have ⟨h1, h2⟩ := walk_chord_bound C w
  have hd_lt : cycDist g a.val b.val < g := Nat.mod_lt _ C.g_pos
  have hodd := C.g_odd
  constructor
  · intro hg7
    subst hg7
    by_cases hne : a = b
    · subst hne; unfold cycDist; omega
    · have h1' := h1; have h2' := h2 hne
      omega
  · intro hg9
    by_cases hne : a = b
    · left; subst hne; unfold cycDist
      have : a.val + g - a.val = g := by omega
      rw [this, Nat.mod_self]
    · have hd_pos : 0 < cycDist g a.val b.val := by
        unfold cycDist
        have ha' := a.isLt; have hb' := b.isLt
        have hval : a.val ≠ b.val := fun e => hne (Fin.ext e)
        by_cases hlt : a.val < b.val
        · have : (b.val + g - a.val) % g = b.val - a.val := by
            have : b.val + g - a.val = (b.val - a.val) + g := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
        · have : (b.val + g - a.val) % g = b.val + g - a.val := Nat.mod_eq_of_lt (by omega)
          omega
      by_cases hp : cycDist g a.val b.val % 2 = 1
      · have := h1 (by omega); omega
      · have := h2 hne (by omega); omega

end CoreGraphs

section ArithmeticHelpers

/-- Eliminate `% g` from `cycDist g a b` into an `if` that `omega` splits natively! -/
theorem cycDist_eq_ite {g a b : Nat} (ha : a < g) (hb : b < g) :
    cycDist g a b = if a ≤ b then b - a else b + g - a := by
  unfold cycDist
  by_cases h : a ≤ b
  · simp only [h, ite_true]
    rw [show b + g - a = (b - a) + g by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · simp only [h, ite_false]
    exact Nat.mod_eq_of_lt (by omega)

/-- Eliminate `% g` from any `x < 2 * g` into an `if` that `grind` splits natively! -/
theorem mod_eq_ite {g x : Nat} (hx : x < 2 * g) :
    x % g = if x < g then x else x - g := by
  by_cases h : x < g
  · simp only [h, ite_true]; exact Nat.mod_eq_of_lt h
  · simp only [h, ite_false]
    calc x % g = ((x - g) + g) % g := congrArg (· % g) (by omega)
      _ = (x - g) % g := Nat.add_mod_right _ _
      _ = x - g := Nat.mod_eq_of_lt (by omega)

/-- Modular arithmetic helpers on `Z_g` (`g >= 7`) using `mod_eq_ite` + `cycDist_eq_ite` + `grind`. -/
theorem add_sub_mod_eq {g i : Nat} (hg : 2 ≤ g) (hi : i < g) :
    ((i + 1) % g + g - 1) % g = i := by
  rw [mod_eq_ite (g := g) (x := i + 1) (by omega)]
  split <;> rw [mod_eq_ite (by omega)] <;> grind

theorem add_one_add_one_mod {g i j : Nat} (hg : 7 ≤ g) (hi : i < g) (hj : j < g)
    (hd : cycDist g i j = 2) : ((i + 1) % g + 1) % g = j := by
  rw [cycDist_eq_ite hi hj] at hd
  rw [mod_eq_ite (g := g) (x := i + 1) (by omega)]
  split <;> rw [mod_eq_ite (by omega)] <;> grind

theorem cycDist_eq_val_add {g a b d : Nat} (ha : a < g) (hb : b < g) (hd : d < g)
    (h : cycDist g a b = d) : b = (a + d) % g := by
  rw [cycDist_eq_ite ha hb] at h
  rw [mod_eq_ite (by omega)]
  grind

theorem doubleton_mid_ne {g m : Nat} (hg : 7 ≤ g) (hm : m < g) :
    (m + g - 1) % g ≠ (m + 1) % g := by
  rw [mod_eq_ite (g := g) (x := m + g - 1) (by omega), mod_eq_ite (g := g) (x := m + 1) (by omega)]
  grind

theorem doubleton_mid_uniq {g m1 m2 : Nat} (hg : 7 ≤ g) (h1 : m1 < g) (h2 : m2 < g)
    (p1 : (m1 + g - 1) % g = (m2 + g - 1) % g ∨ (m1 + 1) % g = (m2 + g - 1) % g)
    (p2 : (m1 + g - 1) % g = (m2 + 1) % g ∨ (m1 + 1) % g = (m2 + 1) % g) : m1 = m2 := by
  rw [mod_eq_ite (g := g) (x := m1 + g - 1) (by omega), mod_eq_ite (g := g) (x := m1 + 1) (by omega),
      mod_eq_ite (g := g) (x := m2 + g - 1) (by omega)] at p1
  rw [mod_eq_ite (g := g) (x := m1 + g - 1) (by omega), mod_eq_ite (g := g) (x := m1 + 1) (by omega),
      mod_eq_ite (g := g) (x := m2 + 1) (by omega)] at p2
  grind

theorem doubleton_nbr_to_mid {g m i : Nat} (hg : 7 ≤ g) (hm : m < g) (hi : i < g) :
    ((m + g - 1) % g = i → m = (i + 1) % g) ∧
    ((m + 1) % g = i → m = (i + g - 1) % g) := by
  constructor
  · intro heq
    rw [mod_eq_ite (g := g) (x := m + g - 1) (by omega)] at heq
    rw [mod_eq_ite (g := g) (x := i + 1) (by omega)]
    grind
  · intro heq
    rw [mod_eq_ite (g := g) (x := m + 1) (by omega)] at heq
    rw [mod_eq_ite (g := g) (x := i + g - 1) (by omega)]
    grind

theorem cycDist_shift_same {g a b : Nat} (hg : 9 ≤ g) (ha : a < g) (hb : b < g) :
    cycDist g ((a + g - 1) % g) ((b + g - 1) % g) = cycDist g a b ∧
    cycDist g ((a + 1) % g) ((b + 1) % g) = cycDist g a b := by
  constructor
  · rw [cycDist_eq_ite (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)), cycDist_eq_ite ha hb,
        mod_eq_ite (g := g) (x := a + g - 1) (by omega), mod_eq_ite (g := g) (x := b + g - 1) (by omega)]
    grind
  · rw [cycDist_eq_ite (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)), cycDist_eq_ite ha hb,
        mod_eq_ite (g := g) (x := a + 1) (by omega), mod_eq_ite (g := g) (x := b + 1) (by omega)]
    grind

theorem doubleton_to_single_cycDist {g m i : Nat} (hg : 9 ≤ g) (hm : m < g) (hi : i < g)
    (e1 : cycDist g i ((m + g - 1) % g) = 1 ∨ cycDist g i ((m + g - 1) % g) = 3 ∨
          cycDist g i ((m + g - 1) % g) = g - 3 ∨ cycDist g i ((m + g - 1) % g) = g - 1)
    (e2 : cycDist g i ((m + 1) % g) = 1 ∨ cycDist g i ((m + 1) % g) = 3 ∨
          cycDist g i ((m + 1) % g) = g - 3 ∨ cycDist g i ((m + 1) % g) = g - 1) :
    cycDist g m ((i + 1) % g) = 1 ∨ cycDist g m ((i + 1) % g) = 3 ∨
    cycDist g m ((i + 1) % g) = g - 3 ∨ cycDist g m ((i + 1) % g) = g - 1 := by
  rw [cycDist_eq_ite hi (Nat.mod_lt _ (by omega)), mod_eq_ite (g := g) (x := m + g - 1) (by omega)] at e1
  rw [cycDist_eq_ite hi (Nat.mod_lt _ (by omega)), mod_eq_ite (g := g) (x := m + 1) (by omega)] at e2
  rw [cycDist_eq_ite hm (Nat.mod_lt _ (by omega)), mod_eq_ite (g := g) (x := i + 1) (by omega)]
  grind

theorem single_to_doubleton_cycDist {g i m : Nat} (hg : 9 ≤ g) (hi : i < g) (hm : m < g)
    (e1 : cycDist g i ((m + g - 1) % g) = 1 ∨ cycDist g i ((m + g - 1) % g) = 3 ∨
          cycDist g i ((m + g - 1) % g) = g - 3 ∨ cycDist g i ((m + g - 1) % g) = g - 1)
    (e2 : cycDist g i ((m + 1) % g) = 1 ∨ cycDist g i ((m + 1) % g) = 3 ∨
          cycDist g i ((m + 1) % g) = g - 3 ∨ cycDist g i ((m + 1) % g) = g - 1) :
    cycDist g ((i + 1) % g) m = 1 ∨ cycDist g ((i + 1) % g) m = 3 ∨
    cycDist g ((i + 1) % g) m = g - 3 ∨ cycDist g ((i + 1) % g) m = g - 1 := by
  rw [cycDist_eq_ite hi (Nat.mod_lt _ (by omega)), mod_eq_ite (g := g) (x := m + g - 1) (by omega)] at e1
  rw [cycDist_eq_ite hi (Nat.mod_lt _ (by omega)), mod_eq_ite (g := g) (x := m + 1) (by omega)] at e2
  rw [cycDist_eq_ite (Nat.mod_lt _ (by omega)) hm, mod_eq_ite (g := g) (x := i + 1) (by omega)]
  grind

theorem window_doubleton_mid {g j m : Nat} (hg : 9 ≤ g) (hj : j < g) (hm : m < g)
    (p1 : (m + g - 1) % g = (j + g - 2) % g ∨ (m + g - 1) % g = j ∨ (m + g - 1) % g = (j + 2) % g)
    (p2 : (m + 1) % g = (j + g - 2) % g ∨ (m + 1) % g = j ∨ (m + 1) % g = (j + 2) % g) :
    m = (j + g - 1) % g ∨ m = (j + 1) % g := by
  rw [mod_eq_ite (g := g) (x := m + g - 1) (by omega), mod_eq_ite (g := g) (x := j + g - 2) (by omega),
      mod_eq_ite (g := g) (x := j + 2) (by omega)] at p1
  rw [mod_eq_ite (g := g) (x := m + 1) (by omega), mod_eq_ite (g := g) (x := j + g - 2) (by omega),
      mod_eq_ite (g := g) (x := j + 2) (by omega)] at p2
  rw [mod_eq_ite (g := g) (x := j + g - 1) (by omega), mod_eq_ite (g := g) (x := j + 1) (by omega)]
  grind

theorem window_single_shift {g j i : Nat} (hg : 9 ≤ g) (hj : j < g) (hi : i < g) :
    (i = (j + g - 2) % g → (i + 1) % g = (j + g - 1) % g) ∧
    (i = (j + 2) % g → (i + 1) % g = (j + 3) % g) := by
  constructor
  · intro heq
    rw [mod_eq_ite (g := g) (x := j + g - 2) (by omega)] at heq
    rw [mod_eq_ite (g := g) (x := i + 1) (by omega), mod_eq_ite (g := g) (x := j + g - 1) (by omega)]
    grind
  · intro heq
    rw [mod_eq_ite (g := g) (x := j + 2) (by omega)] at heq
    rw [mod_eq_ite (g := g) (x := i + 1) (by omega), mod_eq_ite (g := g) (x := j + 3) (by omega)]
    grind

/-- Every `x` has at most 2 neighbors on `C` (when `g >= 7`). -/
theorem at_most_two_anchors {V : Type u} {G : Graph V} {g : Nat} (hg : 7 ≤ g)
    (C : ShortestOddCycle G g) {x : V} {a b c : Fin g}
    (ha : G.adj x (C.v a)) (hb : G.adj x (C.v b)) (hc : G.adj x (C.v c)) :
    a = b ∨ a = c ∨ b = c := by
  exact Classical.byContradiction fun h => by
    have hab : a ≠ b := fun e => h (Or.inl e)
    have hac : a ≠ c := fun e => h (Or.inr (Or.inl e))
    have hbc : b ≠ c := fun e => h (Or.inr (Or.inr e))
    have d1 := common_nbr_cycDist C ha hb
    have d2 := common_nbr_cycDist C ha hc
    have d3 := common_nbr_cycDist C hb hc
    have h_a := a.isLt; have h_b := b.isLt; have h_c := c.isLt
    have hne1 : a.val ≠ b.val := fun e => hab (Fin.ext e)
    have hne2 : a.val ≠ c.val := fun e => hac (Fin.ext e)
    have hne3 : b.val ≠ c.val := fun e => hbc (Fin.ext e)
    rw [cycDist_eq_ite h_a h_b] at d1
    rw [cycDist_eq_ite h_a h_c] at d2
    rw [cycDist_eq_ite h_b h_c] at d3
    grind

/-- Every predicate `P : Fin 7 → Prop` with no adjacent elements lies in `{j-2, j, j+2} (mod 7)`. -/
theorem window_exists_7 (P : Fin 7 → Prop)
    (h_ind : ∀ a b : Fin 7, P a → P b → cycDist 7 a.val b.val ≠ 1 ∧ cycDist 7 a.val b.val ≠ 6) :
    ∃ j : Fin 7, ∀ a : Fin 7, P a →
      a.val = (j.val + 5) % 7 ∨ a.val = j.val ∨ a.val = (j.val + 2) % 7 := by
  classical
  by_cases hne : ∃ p0 : Fin 7, P p0
  · obtain ⟨p0, hp0⟩ := hne
    let p3 : Fin 7 := ⟨(p0.val + 3) % 7, Nat.mod_lt _ (by decide)⟩
    let p4 : Fin 7 := ⟨(p0.val + 4) % 7, Nat.mod_lt _ (by decide)⟩
    by_cases h4 : P p4
    · refine ⟨⟨(p0.val + 2) % 7, Nat.mod_lt _ (by decide)⟩, fun a ha => ?_⟩
      have d0 := h_ind p0 a hp0 ha
      have d4 := h_ind p4 a h4 ha
      unfold cycDist at d0 d4
      dsimp only [p4] at d4 ⊢
      have := p0.isLt; have := a.isLt; omega
    · by_cases h3 : P p3
      · refine ⟨⟨(p0.val + 5) % 7, Nat.mod_lt _ (by decide)⟩, fun a ha => ?_⟩
        have d0 := h_ind p0 a hp0 ha
        have d3 := h_ind p3 a h3 ha
        unfold cycDist at d0 d3
        dsimp only [p3] at d3 ⊢
        have := p0.isLt; have := a.isLt; omega
      · refine ⟨p0, fun a ha => ?_⟩
        have d0 := h_ind p0 a hp0 ha
        unfold cycDist at d0
        have ha3 : a.val ≠ (p0.val + 3) % 7 := fun e => by
          have hf : a = p3 := Fin.ext e
          exact h3 (hf ▸ ha)
        have ha4 : a.val ≠ (p0.val + 4) % 7 := fun e => by
          have hf : a = p4 := Fin.ext e
          exact h4 (hf ▸ ha)
        have := p0.isLt; have := a.isLt; omega
  · refine ⟨⟨0, by decide⟩, fun a ha => False.elim (hne ⟨a, ha⟩)⟩

/-- Every predicate `P : Fin g → Prop` (for odd `g >= 9`) with pairwise `cycDist ∈ {0, 2, 4, g-4, g-2}`
    lies in `{j-2, j, j+2} (mod g)`. -/
theorem window_exists_ge9 {g : Nat} (hg : 9 ≤ g) (hodd : g % 2 = 1) (P : Fin g → Prop)
    (h_span : ∀ a b : Fin g, P a → P b →
      cycDist g a.val b.val = 0 ∨ cycDist g a.val b.val = 2 ∨ cycDist g a.val b.val = 4 ∨
      cycDist g a.val b.val = g - 4 ∨ cycDist g a.val b.val = g - 2) :
    ∃ j : Fin g, ∀ a : Fin g, P a →
      a.val = (j.val + g - 2) % g ∨ a.val = j.val ∨ a.val = (j.val + 2) % g := by
  classical
  have hgpos : 0 < g := by omega
  by_cases hne : ∃ p0 : Fin g, P p0
  · obtain ⟨p0, hp0⟩ := hne
    have hp0lt := p0.isLt
    let p_plus4 : Fin g := ⟨(p0.val + 4) % g, Nat.mod_lt _ hgpos⟩
    let p_minus4 : Fin g := ⟨(p0.val + g - 4) % g, Nat.mod_lt _ hgpos⟩
    by_cases h4 : P p_plus4
    · let j : Fin g := ⟨(p0.val + 2) % g, Nat.mod_lt _ hgpos⟩
      refine ⟨j, fun a ha => ?_⟩
      have halt := a.isLt
      have d0 := h_span p0 a hp0 ha
      have d4 := h_span p_plus4 a h4 ha
      rw [cycDist_eq_ite hp0lt halt] at d0
      rw [cycDist_eq_ite p_plus4.isLt halt] at d4
      have hjv : j.val = (p0.val + 2) % g := rfl
      have hp4v : p_plus4.val = (p0.val + 4) % g := rfl
      rw [hp4v] at d4
      rw [mod_eq_ite (g := g) (x := p0.val + 4) (by omega)] at d4
      rw [hjv, mod_eq_ite (g := g) (x := p0.val + 2) (by omega)]
      split
      · rw [mod_eq_ite (g := g) (x := p0.val + 2 + g - 2) (by omega),
            mod_eq_ite (g := g) (x := p0.val + 2 + 2) (by omega)]
        grind
      · rw [mod_eq_ite (g := g) (x := p0.val + 2 - g + g - 2) (by omega),
            mod_eq_ite (g := g) (x := p0.val + 2 - g + 2) (by omega)]
        grind
    · by_cases hm4 : P p_minus4
      · let j : Fin g := ⟨(p0.val + g - 2) % g, Nat.mod_lt _ hgpos⟩
        refine ⟨j, fun a ha => ?_⟩
        have halt := a.isLt
        have d0 := h_span p0 a hp0 ha
        have dm := h_span p_minus4 a hm4 ha
        rw [cycDist_eq_ite hp0lt halt] at d0
        rw [cycDist_eq_ite p_minus4.isLt halt] at dm
        have hjv : j.val = (p0.val + g - 2) % g := rfl
        have hpm4v : p_minus4.val = (p0.val + g - 4) % g := rfl
        rw [hpm4v] at dm
        rw [mod_eq_ite (g := g) (x := p0.val + g - 4) (by omega)] at dm
        rw [hjv, mod_eq_ite (g := g) (x := p0.val + g - 2) (by omega)]
        by_cases h4lt : p0.val + g - 4 < g
        · simp only [h4lt, ite_true] at dm
          split
          · rw [mod_eq_ite (g := g) (x := p0.val + g - 2 + g - 2) (by omega),
                mod_eq_ite (g := g) (x := p0.val + g - 2 + 2) (by omega)]
            clear h_span; grind (splits := 16)
          · rw [mod_eq_ite (g := g) (x := p0.val + g - 2 - g + g - 2) (by omega),
                mod_eq_ite (g := g) (x := p0.val + g - 2 - g + 2) (by omega)]
            clear h_span; grind (splits := 16)
        · simp only [h4lt, ite_false] at dm
          split
          · rw [mod_eq_ite (g := g) (x := p0.val + g - 2 + g - 2) (by omega),
                mod_eq_ite (g := g) (x := p0.val + g - 2 + 2) (by omega)]
            clear h_span; grind (splits := 16)
          · rw [mod_eq_ite (g := g) (x := p0.val + g - 2 - g + g - 2) (by omega),
                mod_eq_ite (g := g) (x := p0.val + g - 2 - g + 2) (by omega)]
            clear h_span; grind (splits := 16)
      · refine ⟨p0, fun a ha => ?_⟩
        have halt := a.isLt
        have d0 := h_span p0 a hp0 ha
        have ha4 : a.val ≠ (p0.val + 4) % g := fun e => by
          have hf : a = p_plus4 := Fin.ext e
          exact h4 (hf ▸ ha)
        have ham4 : a.val ≠ (p0.val + g - 4) % g := fun e => by
          have hf : a = p_minus4 := Fin.ext e
          exact hm4 (hf ▸ ha)
        rw [cycDist_eq_ite hp0lt halt] at d0
        rw [mod_eq_ite (g := g) (x := p0.val + 4) (by omega)] at ha4
        rw [mod_eq_ite (g := g) (x := p0.val + g - 4) (by omega)] at ham4
        rw [mod_eq_ite (g := g) (x := p0.val + g - 2) (by omega),
            mod_eq_ite (g := g) (x := p0.val + 2) (by omega)]
        grind
  · refine ⟨⟨0, hgpos⟩, fun a ha => False.elim (hne ⟨a, ha⟩)⟩

end ArithmeticHelpers

section CaseG7

/-- Color of cycle vertex `v_i` in Case 1 (`g = 7`): `I1={1,3,6}↦0`, `I2={0,2,4}↦1`, `I3={5}↦2`. -/
def c7 (i : Nat) : Fin 3 :=
  match i % 7 with
  | 1 | 3 | 6 => 0
  | 0 | 2 | 4 => 1
  | _ => 2

/-- Color of doubleton `D_i` (adjacent to `v_{i-1}, v_{i+1}`) in Case 1 (`g = 7`). -/
def d7 (i : Nat) : Fin 3 := c7 i

/-- Base color of singleton `S_i` for `i ≠ 5`: `I1={S0,S2}↦0`, `I2={S1,S3}↦1`, `I3={S4,S6}↦2`. -/
def s7 (i : Nat) : Fin 3 :=
  match i % 7 with
  | 0 | 2 => 0
  | 1 | 3 => 1
  | _ => 2

/-- Missing color in `{0, 1, 2}` for window `{j-2, j, j+2} (mod 7)` regardless of how `S5` splits. -/
def miss7 (j : Nat) : Fin 3 :=
  match j % 7 with
  | 0 | 3 | 5 => 2
  | 1 | 6 => 0
  | _ => 1

theorem g7_v_adj_valid : ∀ i : Fin 7, c7 i.val ≠ c7 ((i.val + 1) % 7) := by decide
theorem g7_s_v_valid : ∀ i : Fin 7, i.val ≠ 5 → s7 i.val ≠ c7 i.val := by decide
theorem g7_d_v_valid : ∀ i : Fin 7, d7 i.val ≠ c7 ((i.val + 6) % 7) ∧ d7 i.val ≠ c7 ((i.val + 1) % 7) := by decide

theorem g7_ss_valid : ∀ i j : Fin 7, i.val ≠ 5 → j.val ≠ 5 →
    (cycDist 7 i.val j.val = 1 ∨ cycDist 7 i.val j.val = 3 ∨
     cycDist 7 i.val j.val = 4 ∨ cycDist 7 i.val j.val = 6) →
    s7 i.val ≠ s7 j.val := by decide

theorem g7_sd_valid : ∀ i j : Fin 7, i.val ≠ 5 →
    (cycDist 7 i.val j.val = 0 ∨ cycDist 7 i.val j.val = 2 ∨ cycDist 7 i.val j.val = 5) →
    s7 i.val ≠ d7 j.val := by decide

theorem g7_dd_valid : ∀ i j : Fin 7,
    (cycDist 7 i.val j.val = 1 ∨ cycDist 7 i.val j.val = 6) →
    d7 i.val ≠ d7 j.val := by decide

theorem g7_s5_hits_I1_at_v2 :
    (∀ j : Fin 7, j.val ≠ 5 →
      (cycDist 7 5 j.val = 1 ∨ cycDist 7 5 j.val = 3 ∨ cycDist 7 5 j.val = 4 ∨ cycDist 7 5 j.val = 6) →
      s7 j.val = 0 → j.val = 2) ∧
    (∀ j : Fin 7,
      (cycDist 7 5 j.val = 0 ∨ cycDist 7 5 j.val = 2 ∨ cycDist 7 5 j.val = 5) →
      d7 j.val = 0 → (j.val + 6) % 7 = 2 ∨ (j.val + 1) % 7 = 2) := by decide

theorem g7_s5_hits_I2_at_v1 :
    (∀ j : Fin 7, j.val ≠ 5 →
      (cycDist 7 5 j.val = 1 ∨ cycDist 7 5 j.val = 3 ∨ cycDist 7 5 j.val = 4 ∨ cycDist 7 5 j.val = 6) →
      s7 j.val = 1 → j.val = 1) ∧
    (∀ j : Fin 7,
      (cycDist 7 5 j.val = 0 ∨ cycDist 7 5 j.val = 2 ∨ cycDist 7 5 j.val = 5) →
      d7 j.val = 1 → (j.val + 6) % 7 = 1 ∨ (j.val + 1) % 7 = 1) := by decide

theorem g7_miss_valid :
    (∀ j i : Fin 7,
      (i.val = (j.val + 5) % 7 ∨ i.val = j.val ∨ i.val = (j.val + 2) % 7) →
      (if i.val = 5 then miss7 j.val ≠ 0 ∧ miss7 j.val ≠ 1 else miss7 j.val ≠ s7 i.val)) ∧
    (∀ j i : Fin 7,
      (((i.val + 6) % 7 = (j.val + 5) % 7 ∨ (i.val + 6) % 7 = j.val ∨ (i.val + 6) % 7 = (j.val + 2) % 7) ∧
       ((i.val + 1) % 7 = (j.val + 5) % 7 ∨ (i.val + 1) % 7 = j.val ∨ (i.val + 1) % 7 = (j.val + 2) % 7)) →
      miss7 j.val ≠ d7 i.val) := by decide

/-- **Theorem 1 (Case `g = 7`)**: Every graph of odd girth 7 possessing a 7-cycle `C`
    whose anti-neighborhood `R = V \ N[C]` is bipartite is 4-colorable. -/
theorem odd_girth_7_four_colorable {V : Type u} (G : Graph V)
    (C : ShortestOddCycle G 7)
    (hR : BipartiteOn G (fun x => ¬ ClosedN G (fun y => ∃ i : Fin 7, y = C.v i) x)) :
    Colorable G 4 := by
  classical
  obtain ⟨cR, hcR⟩ := hR
  let onC (x : V) : Prop := ∃ i : Fin 7, x = C.v i
  let inX (x : V) : Prop := ¬ onC x ∧ ∃ i : Fin 7, G.adj x (C.v i)
  let isD (x : V) (m : Fin 7) : Prop :=
    inX x ∧ G.adj x (C.v ⟨(m.val + 6) % 7, Nat.mod_lt _ (by decide)⟩) ∧
            G.adj x (C.v ⟨(m.val + 1) % 7, Nat.mod_lt _ (by decide)⟩)
  let isS (x : V) (i : Fin 7) : Prop :=
    inX x ∧ G.adj x (C.v i) ∧ ∀ j : Fin 7, G.adj x (C.v j) → j = i

  have hX_class : ∀ x, inX x → (∃ m : Fin 7, isD x m) ∨ (∃ i : Fin 7, isS x i) := by
    intro x hx
    obtain ⟨hnoC, i, hi⟩ := hx
    by_cases h2 : ∃ j : Fin 7, j ≠ i ∧ G.adj x (C.v j)
    · obtain ⟨j, hne, hj⟩ := h2
      left
      have hd := common_nbr_cycDist C hi hj
      unfold cycDist at hd
      have h_i := i.isLt; have h_j := j.isLt
      have hne' : i.val ≠ j.val := fun e => hne (Fin.ext e.symm)
      rcases hd with h0 | h2' | h5
      · omega
      · let m : Fin 7 := ⟨(i.val + 1) % 7, Nat.mod_lt _ (by decide)⟩
        have hm1 : (⟨(m.val + 6) % 7, Nat.mod_lt _ (by decide)⟩ : Fin 7) = i := by
          apply Fin.ext; dsimp only [m]; omega
        have hm2 : (⟨(m.val + 1) % 7, Nat.mod_lt _ (by decide)⟩ : Fin 7) = j := by
          apply Fin.ext; dsimp only [m]; omega
        exact ⟨m, ⟨hnoC, i, hi⟩, hm1 ▸ hi, hm2 ▸ hj⟩
      · let m : Fin 7 := ⟨(j.val + 1) % 7, Nat.mod_lt _ (by decide)⟩
        have hm1 : (⟨(m.val + 6) % 7, Nat.mod_lt _ (by decide)⟩ : Fin 7) = j := by
          apply Fin.ext; dsimp only [m]; omega
        have hm2 : (⟨(m.val + 1) % 7, Nat.mod_lt _ (by decide)⟩ : Fin 7) = i := by
          apply Fin.ext; dsimp only [m]; omega
        exact ⟨m, ⟨hnoC, i, hi⟩, hm1 ▸ hj, hm2 ▸ hi⟩
    · right
      refine ⟨i, ⟨hnoC, i, hi⟩, hi, fun j hj => ?_⟩
      exact Classical.byContradiction fun hne => h2 ⟨j, hne, hj⟩

  have hD_uniq : ∀ x m1 m2, isD x m1 → isD x m2 → m1 = m2 := by
    intro x m1 m2 ⟨_, h1a, h1b⟩ ⟨_, h2a, h2b⟩
    have t1 := at_most_two_anchors (by decide) C h1a h1b h2a
    have t2 := at_most_two_anchors (by decide) C h1a h1b h2b
    have := m1.isLt; have := m2.isLt
    apply Fin.ext
    have e1 : (m1.val + 6) % 7 ≠ (m1.val + 1) % 7 := by omega
    have p1 : (m1.val + 6) % 7 = (m2.val + 6) % 7 ∨ (m1.val + 1) % 7 = (m2.val + 6) % 7 := by
      rcases t1 with h | h | h
      · exact absurd (congrArg Fin.val h) e1
      · exact Or.inl (congrArg Fin.val h)
      · exact Or.inr (congrArg Fin.val h)
    have p2 : (m1.val + 6) % 7 = (m2.val + 1) % 7 ∨ (m1.val + 1) % 7 = (m2.val + 1) % 7 := by
      rcases t2 with h | h | h
      · exact absurd (congrArg Fin.val h) e1
      · exact Or.inl (congrArg Fin.val h)
      · exact Or.inr (congrArg Fin.val h)
    omega

  have hDS_disj : ∀ x m i, isD x m → isS x i → False := by
    intro x m i ⟨_, h1, h2⟩ ⟨_, _, huniq⟩
    have e1 := huniq _ h1
    have e2 := huniq _ h2
    have h12 := congrArg Fin.val (e1.trans e2.symm)
    dsimp only at h12
    have := m.isLt; omega

  let isS5 (x : V) : Prop := isS x ⟨5, by decide⟩
  have mkS5 : ∀ x (i : Fin 7), isS x i → i.val = 5 → isS5 x := by
    intro x i hi he
    have hf : i = ⟨5, by decide⟩ := Fin.ext he
    change isS x ⟨5, by decide⟩
    exact hf ▸ hi
  let baseCol (x : V) : Fin 3 :=
    if hC : onC x then c7 hC.choose.val
    else if hD : ∃ m : Fin 7, isD x m then d7 hD.choose.val
    else if hS : ∃ i : Fin 7, isS x i then s7 hS.choose.val
    else 0

  let inI1 (x : V) : Prop := (onC x ∨ (inX x ∧ ¬ isS5 x)) ∧ baseCol x = 0

  let colNC (x : V) : Fin 3 :=
    if isS5 x then (if ∃ y, inI1 y ∧ G.adj x y then 1 else 0)
    else baseCol x

  have hcol_onC : ∀ i : Fin 7, colNC (C.v i) = c7 i.val := by
    intro i
    have hon : onC (C.v i) := ⟨i, rfl⟩
    have hns5 : ¬ isS5 (C.v i) := fun h => h.1.1 hon
    simp only [colNC, baseCol, hns5, ite_false, hon, dite_true]
    have heq : hon.choose = i := cycle_v_inj C hon.choose_spec.symm
    rw [heq]

  have hcol_D : ∀ x m, isD x m → colNC x = d7 m.val := by
    intro x m hm
    have hns5 : ¬ isS5 x := fun h => hDS_disj x m ⟨5, by decide⟩ hm h
    have hnoC : ¬ onC x := hm.1.1
    have hexD : ∃ m' : Fin 7, isD x m' := ⟨m, hm⟩
    simp only [colNC, baseCol, hns5, ite_false, hnoC, dite_false, hexD, dite_true]
    rw [hD_uniq x hexD.choose m hexD.choose_spec hm]

  have hcol_S : ∀ x i, isS x i → i.val ≠ 5 → colNC x = s7 i.val := by
    intro x i hi hne5
    have hns5 : ¬ isS5 x := by
      intro h5
      have e := hi.2.2 ⟨5, by decide⟩ h5.2.1
      exact hne5 (congrArg Fin.val e.symm)
    have hnoC : ¬ onC x := hi.1.1
    have hnoD : ¬ ∃ m : Fin 7, isD x m := fun ⟨m, hm⟩ => hDS_disj x m i hm hi
    have hexS : ∃ i' : Fin 7, isS x i' := ⟨i, hi⟩
    simp only [colNC, baseCol, hns5, ite_false, hnoC, dite_false, hnoD, hexS, dite_true]
    have e := hi.2.2 hexS.choose hexS.choose_spec.2.1
    rw [e]

  have hS5_no_both : ∀ s x1 x2, isS5 s → inI1 x1 →
      ((onC x2 ∨ (inX x2 ∧ ¬ isS5 x2)) ∧ baseCol x2 = 1) →
      G.adj s x1 → G.adj s x2 → False := by
    intro s x1 x2 hs5 ⟨hx1_mem, hx1_c⟩ ⟨hx2_mem, hx2_c⟩ hs1 hs2
    have hx1_v2 : G.adj x1 (C.v ⟨2, by decide⟩) := by
      rcases hx1_mem with ⟨i, rfl⟩ | ⟨hx1X, hx1_ns5⟩
      · have h5 := hs5.2.2 i hs1
        subst h5
        have hbc : baseCol (C.v ⟨5, by decide⟩) = 2 := by
          have h := hcol_onC ⟨5, by decide⟩
          have hns : ¬ isS5 (C.v ⟨5, by decide⟩) := fun h => h.1.1 ⟨⟨5, by decide⟩, rfl⟩
          simp only [colNC, hns, ite_false] at h
          exact h
        rw [hbc] at hx1_c; exact absurd hx1_c (by decide)
      · rcases hX_class x1 hx1X with ⟨m, hm⟩ | ⟨j, hj⟩
        · have hd0 : d7 m.val = 0 := by
            have h := hcol_D x1 m hm
            have hns : ¬ isS5 x1 := fun h => hDS_disj x1 m ⟨5, by decide⟩ hm h
            simp only [colNC, hns, ite_false] at h
            rw [← h]; exact hx1_c
          have e1 := edge_anchors_cycDist (by decide) C hs1 hs5.2.1 hm.2.1
          have e2 := edge_anchors_cycDist (by decide) C hs1 hs5.2.1 hm.2.2
          have hdm : cycDist 7 5 m.val = 0 ∨ cycDist 7 5 m.val = 2 ∨ cycDist 7 5 m.val = 5 := by
            unfold cycDist at e1 e2 ⊢; dsimp only at e1 e2; have := m.isLt; omega
          rcases g7_s5_hits_I1_at_v2.2 m hdm hd0 with hL | hR
          · have hf : (⟨(m.val + 6) % 7, Nat.mod_lt _ (by decide)⟩ : Fin 7) = ⟨2, by decide⟩ := Fin.ext hL
            exact hf ▸ hm.2.1
          · have hf : (⟨(m.val + 1) % 7, Nat.mod_lt _ (by decide)⟩ : Fin 7) = ⟨2, by decide⟩ := Fin.ext hR
            exact hf ▸ hm.2.2
        · have hj5 : j.val ≠ 5 := fun e => hx1_ns5 (mkS5 x1 j hj e)
          have hs0 : s7 j.val = 0 := by
            have h := hcol_S x1 j hj hj5
            simp only [colNC, hx1_ns5, ite_false] at h
            rw [← h]; exact hx1_c
          have e1 := edge_anchors_cycDist (by decide) C hs1 hs5.2.1 hj.2.1
          have hj2 := g7_s5_hits_I1_at_v2.1 j hj5 e1 hs0
          have hf : j = ⟨2, by decide⟩ := Fin.ext hj2
          exact hf ▸ hj.2.1
    have hx2_v1 : G.adj x2 (C.v ⟨1, by decide⟩) := by
      rcases hx2_mem with ⟨i, rfl⟩ | ⟨hx2X, hx2_ns5⟩
      · have h5 := hs5.2.2 i hs2
        subst h5
        have hbc : baseCol (C.v ⟨5, by decide⟩) = 2 := by
          have h := hcol_onC ⟨5, by decide⟩
          have hns : ¬ isS5 (C.v ⟨5, by decide⟩) := fun h => h.1.1 ⟨⟨5, by decide⟩, rfl⟩
          simp only [colNC, hns, ite_false] at h
          exact h
        rw [hbc] at hx2_c; exact absurd hx2_c (by decide)
      · rcases hX_class x2 hx2X with ⟨m, hm⟩ | ⟨j, hj⟩
        · have hd1 : d7 m.val = 1 := by
            have h := hcol_D x2 m hm
            have hns : ¬ isS5 x2 := fun h => hDS_disj x2 m ⟨5, by decide⟩ hm h
            simp only [colNC, hns, ite_false] at h
            rw [← h]; exact hx2_c
          have e1 := edge_anchors_cycDist (by decide) C hs2 hs5.2.1 hm.2.1
          have e2 := edge_anchors_cycDist (by decide) C hs2 hs5.2.1 hm.2.2
          have hdm : cycDist 7 5 m.val = 0 ∨ cycDist 7 5 m.val = 2 ∨ cycDist 7 5 m.val = 5 := by
            unfold cycDist at e1 e2 ⊢; dsimp only at e1 e2; have := m.isLt; omega
          rcases g7_s5_hits_I2_at_v1.2 m hdm hd1 with hL | hR
          · have hf : (⟨(m.val + 6) % 7, Nat.mod_lt _ (by decide)⟩ : Fin 7) = ⟨1, by decide⟩ := Fin.ext hL
            exact hf ▸ hm.2.1
          · have hf : (⟨(m.val + 1) % 7, Nat.mod_lt _ (by decide)⟩ : Fin 7) = ⟨1, by decide⟩ := Fin.ext hR
            exact hf ▸ hm.2.2
        · have hj5 : j.val ≠ 5 := fun e => hx2_ns5 (mkS5 x2 j hj e)
          have hs1' : s7 j.val = 1 := by
            have h := hcol_S x2 j hj hj5
            simp only [colNC, hx2_ns5, ite_false] at h
            rw [← h]; exact hx2_c
          have e1 := edge_anchors_cycDist (by decide) C hs2 hs5.2.1 hj.2.1
          have hj1 := g7_s5_hits_I2_at_v1.1 j hj5 e1 hs1'
          have hf : j = ⟨1, by decide⟩ := Fin.ext hj1
          exact hf ▸ hj.2.1
    have hv12 : G.adj (C.v ⟨1, by decide⟩) (C.v ⟨2, by decide⟩) := C.adj_next ⟨1, by decide⟩
    exact C.oddGirth s 5 (by decide) (by decide)
      (Walk.cons hs1 (Walk.cons hx1_v2 (Walk.cons (G.symm hv12) (Walk.cons (G.symm hx2_v1) (Walk.cons (G.symm hs2) (Walk.nil s))))))

  have hcolNC_valid : ∀ u w, ClosedN G onC u → ClosedN G onC w → G.adj u w → colNC u ≠ colNC w := by
    intro u w hu hw huw
    have hmem : ∀ x, ClosedN G onC x → onC x ∨ inX x := by
      intro x hx
      by_cases hc : onC x
      · exact Or.inl hc
      · right; refine ⟨hc, ?_⟩
        rcases hx with h1 | ⟨y, ⟨i, rfl⟩, hy⟩
        · exact absurd h1 hc
        · exact ⟨i, G.symm hy⟩
    by_cases hu5 : isS5 u
    · by_cases hw5 : isS5 w
      · exact False.elim (triangleFree_of_oddGirthAtLeast (by decide) C.oddGirth huw hw5.2.1 (G.symm hu5.2.1))
      · have hw_mem : onC w ∨ (inX w ∧ ¬ isS5 w) := by
          rcases hmem w hw with h1 | h2
          · exact Or.inl h1
          · exact Or.inr ⟨h2, hw5⟩
        have hcol_w : colNC w = baseCol w := by simp only [colNC, hw5, ite_false]
        rw [hcol_w]
        by_cases hI1 : ∃ y, inI1 y ∧ G.adj u y
        · have hcol_u : colNC u = 1 := by simp only [colNC, hu5, hI1, ite_true]
          rw [hcol_u]
          intro heq
          obtain ⟨y, hyI1, huy⟩ := hI1
          exact hS5_no_both u y w hu5 hyI1 ⟨hw_mem, heq.symm⟩ huy huw
        · have hcol_u : colNC u = 0 := by simp only [colNC, hu5, ite_true, hI1, ite_false]
          rw [hcol_u]
          intro heq
          exact hI1 ⟨w, ⟨hw_mem, heq.symm⟩, huw⟩
    · by_cases hw5 : isS5 w
      · have hu_mem : onC u ∨ (inX u ∧ ¬ isS5 u) := by
          rcases hmem u hu with h1 | h2
          · exact Or.inl h1
          · exact Or.inr ⟨h2, hu5⟩
        have hcol_u : colNC u = baseCol u := by simp only [colNC, hu5, ite_false]
        rw [hcol_u]
        by_cases hI1 : ∃ y, inI1 y ∧ G.adj w y
        · have hcol_w : colNC w = 1 := by simp only [colNC, hw5, hI1, ite_true]
          rw [hcol_w]
          intro heq
          obtain ⟨y, hyI1, hwy⟩ := hI1
          exact hS5_no_both w y u hw5 hyI1 ⟨hu_mem, heq⟩ hwy (G.symm huw)
        · have hcol_w : colNC w = 0 := by simp only [colNC, hw5, ite_true, hI1, ite_false]
          rw [hcol_w]
          intro heq
          exact hI1 ⟨u, ⟨hu_mem, heq⟩, G.symm huw⟩
      · rcases hmem u hu with ⟨i, rfl⟩ | huX
        · rcases hmem w hw with ⟨j, rfl⟩ | hwX
          · rw [hcol_onC i, hcol_onC j]
            rcases cycle_chordless C huw with h1 | h6
            · unfold cycDist at h1
              have hj : j.val = (i.val + 1) % 7 := by have := i.isLt; have := j.isLt; omega
              rw [hj]; exact g7_v_adj_valid i
            · unfold cycDist at h6
              have hi : i.val = (j.val + 1) % 7 := by have := i.isLt; have := j.isLt; omega
              rw [hi]; exact (g7_v_adj_valid j).symm
          · rw [hcol_onC i]
            rcases hX_class w hwX with ⟨m, hm⟩ | ⟨j, hj⟩
            · rw [hcol_D w m hm]
              have t := at_most_two_anchors (by decide) C hm.2.1 hm.2.2 (G.symm huw)
              rcases t with e | e | e
              · have := congrArg Fin.val e; dsimp only at this; have := m.isLt; omega
              · have hi := congrArg Fin.val e; dsimp only at hi; rw [← hi]; exact (g7_d_v_valid m).1.symm
              · have hi := congrArg Fin.val e; dsimp only at hi; rw [← hi]; exact (g7_d_v_valid m).2.symm
            · have hj5 : j.val ≠ 5 := fun e => hw5 (mkS5 w j hj e)
              rw [hcol_S w j hj hj5]
              have e := hj.2.2 i (G.symm huw)
              subst e; exact (g7_s_v_valid i hj5).symm
        · rcases hmem w hw with ⟨j, rfl⟩ | hwX
          · rw [hcol_onC j]
            rcases hX_class u huX with ⟨m, hm⟩ | ⟨i, hi⟩
            · rw [hcol_D u m hm]
              have t := at_most_two_anchors (by decide) C hm.2.1 hm.2.2 huw
              rcases t with e | e | e
              · have := congrArg Fin.val e; dsimp only at this; have := m.isLt; omega
              · have hj := congrArg Fin.val e; dsimp only at hj; rw [← hj]; exact (g7_d_v_valid m).1
              · have hj := congrArg Fin.val e; dsimp only at hj; rw [← hj]; exact (g7_d_v_valid m).2
            · have hi5 : i.val ≠ 5 := fun e => hu5 (mkS5 u i hi e)
              rw [hcol_S u i hi hi5]
              have e := hi.2.2 j huw
              subst e; exact g7_s_v_valid j hi5
          · rcases hX_class u huX with ⟨m1, hm1⟩ | ⟨i1, hi1⟩
            · rcases hX_class w hwX with ⟨m2, hm2⟩ | ⟨i2, hi2⟩
              · rw [hcol_D u m1 hm1, hcol_D w m2 hm2]
                have e1 := edge_anchors_cycDist (by decide) C huw hm1.2.1 hm2.2.1
                have e2 := edge_anchors_cycDist (by decide) C huw hm1.2.1 hm2.2.2
                have e3 := edge_anchors_cycDist (by decide) C huw hm1.2.2 hm2.2.1
                have e4 := edge_anchors_cycDist (by decide) C huw hm1.2.2 hm2.2.2
                have hdm : cycDist 7 m1.val m2.val = 1 ∨ cycDist 7 m1.val m2.val = 6 := by
                  unfold cycDist at e1 e2 e3 e4 ⊢; dsimp only at e1 e2 e3 e4; have := m1.isLt; have := m2.isLt; omega
                exact g7_dd_valid m1 m2 hdm
              · have hi25 : i2.val ≠ 5 := fun e => hw5 (mkS5 w i2 hi2 e)
                rw [hcol_D u m1 hm1, hcol_S w i2 hi2 hi25]
                have e1 := edge_anchors_cycDist (by decide) C (G.symm huw) hi2.2.1 hm1.2.1
                have e2 := edge_anchors_cycDist (by decide) C (G.symm huw) hi2.2.1 hm1.2.2
                have hdm : cycDist 7 i2.val m1.val = 0 ∨ cycDist 7 i2.val m1.val = 2 ∨ cycDist 7 i2.val m1.val = 5 := by
                  unfold cycDist at e1 e2 ⊢; dsimp only at e1 e2; have := m1.isLt; have := i2.isLt; omega
                exact (g7_sd_valid i2 m1 hi25 hdm).symm
            · have hi15 : i1.val ≠ 5 := fun e => hu5 (mkS5 u i1 hi1 e)
              rcases hX_class w hwX with ⟨m2, hm2⟩ | ⟨i2, hi2⟩
              · rw [hcol_S u i1 hi1 hi15, hcol_D w m2 hm2]
                have e1 := edge_anchors_cycDist (by decide) C huw hi1.2.1 hm2.2.1
                have e2 := edge_anchors_cycDist (by decide) C huw hi1.2.1 hm2.2.2
                have hdm : cycDist 7 i1.val m2.val = 0 ∨ cycDist 7 i1.val m2.val = 2 ∨ cycDist 7 i1.val m2.val = 5 := by
                  unfold cycDist at e1 e2 ⊢; dsimp only at e1 e2; have := m2.isLt; have := i1.isLt; omega
                exact g7_sd_valid i1 m2 hi15 hdm
              · have hi25 : i2.val ≠ 5 := fun e => hw5 (mkS5 w i2 hi2 e)
                rw [hcol_S u i1 hi1 hi15, hcol_S w i2 hi2 hi25]
                have e1 := edge_anchors_cycDist (by decide) C huw hi1.2.1 hi2.2.1
                exact g7_ss_valid i1 i2 hi15 hi25 e1

  have hR_miss : ∀ r, ¬ ClosedN G onC r → ∃ c : Fin 3, ∀ x, ClosedN G onC x → G.adj r x → c ≠ colNC x := by
    intro r hrR
    let P (p : Fin 7) : Prop := ∃ x, G.adj r x ∧ G.adj x (C.v p)
    have hP_ind : ∀ a b : Fin 7, P a → P b → cycDist 7 a.val b.val ≠ 1 ∧ cycDist 7 a.val b.val ≠ 6 := by
      intro a b ⟨x1, hr1, hx1⟩ ⟨x2, hr2, hx2⟩
      exact (two_hop_anchors_cycDist (by decide) C hr1 hr2 hx1 hx2).1 rfl
    obtain ⟨j, hj⟩ := window_exists_7 P hP_ind
    refine ⟨miss7 j.val, fun x hxNC hrx => ?_⟩
    have hx_noC : ¬ onC x := fun h => hrR (Or.inr ⟨x, h, G.symm hrx⟩)
    have hxX : inX x := by
      refine ⟨hx_noC, ?_⟩
      rcases hxNC with h1 | ⟨y, ⟨i, rfl⟩, hy⟩
      · exact absurd h1 hx_noC
      · exact ⟨i, G.symm hy⟩
    rcases hX_class x hxX with ⟨m, hm⟩ | ⟨i, hi⟩
    · rw [hcol_D x m hm]
      have p1 := hj ⟨(m.val + 6) % 7, Nat.mod_lt _ (by decide)⟩ ⟨x, hrx, hm.2.1⟩
      have p2 := hj ⟨(m.val + 1) % 7, Nat.mod_lt _ (by decide)⟩ ⟨x, hrx, hm.2.2⟩
      dsimp only at p1 p2
      exact g7_miss_valid.2 j m ⟨p1, p2⟩
    · have pi := hj i ⟨x, hrx, hi.2.1⟩
      have hm := g7_miss_valid.1 j i pi
      by_cases hi5 : i.val = 5
      · simp only [hi5, ite_true] at hm
        have hs5 : isS5 x := mkS5 x i hi hi5
        simp only [colNC, hs5, ite_true]
        split
        · exact hm.2
        · exact hm.1
      · simp only [hi5, ite_false] at hm
        rw [hcol_S x i hi hi5]
        exact hm

  let emb3 (c : Fin 3) : Fin 4 := ⟨c.val, by omega⟩
  have hemb3_inj : ∀ a b : Fin 3, emb3 a = emb3 b → a = b := fun a b h =>
    Fin.ext (congrArg (Fin.val : Fin 4 → Nat) h)
  have hemb3_ne3 : ∀ a : Fin 3, emb3 a ≠ ⟨3, by decide⟩ := fun a h => by
    have hv := congrArg Fin.val h; dsimp only [emb3] at hv; have := a.isLt; omega

  let fullCol' (x : V) : Fin 4 :=
    if hx : ClosedN G onC x then emb3 (colNC x)
    else if cR x = true then emb3 (hR_miss x hx).choose
    else ⟨3, by decide⟩

  refine ⟨fullCol', fun u w huw => ?_⟩
  by_cases hu : ClosedN G onC u
  · by_cases hw : ClosedN G onC w
    · simp only [fullCol', hu, hw, dite_true]
      intro h; exact hcolNC_valid u w hu hw huw (hemb3_inj _ _ h)
    · simp only [fullCol', hu, dite_true, hw, dite_false]
      split
      · intro h
        exact (hR_miss w hw).choose_spec u hu (G.symm huw) (hemb3_inj _ _ h).symm
      · exact hemb3_ne3 _
  · by_cases hw : ClosedN G onC w
    · simp only [fullCol', hu, dite_false, hw, dite_true]
      split
      · intro h
        exact (hR_miss u hu).choose_spec w hw huw (hemb3_inj _ _ h)
      · exact (hemb3_ne3 _).symm
    · have hneR := hcR u w hu hw huw
      simp only [fullCol', hu, hw, dite_false]
      cases hcu : cR u <;> cases hcw : cR w
      · rw [hcu, hcw] at hneR; exact absurd rfl hneR
      · simp; exact (hemb3_ne3 _).symm
      · simp; exact hemb3_ne3 _
      · rw [hcu, hcw] at hneR; exact absurd rfl hneR

end CaseG7

section CaseGe9

/-- Suffix values for `aWord` (`[0, 1, 2, 1, 2, 0, 2]`). -/
def aTail : Nat → Fin 3
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 1
  | 4 => 2
  | 5 => 0
  | _ => 2

/-- Suffix values for `cWord` (`[0, 1, 0, 1, 2, 0, 1]`). -/
def cTail : Nat → Fin 3
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => 1
  | 4 => 2
  | 5 => 0
  | _ => 1

/-- Periodic color word `a` for odd `g = 2*k + 9`. -/
def aWord (k i : Nat) : Fin 3 :=
  let r := i % (2 * k + 9)
  if r < 2 * k + 2 then (if r % 2 = 0 then 0 else 1)
  else aTail (r - (2 * k + 2))

/-- Periodic cycle-vertex word `c` for odd `g = 2*k + 9`. -/
def cWord (k i : Nat) : Fin 3 :=
  let r := i % (2 * k + 9)
  if r < 2 * k + 2 then (if r % 2 = 0 then 0 else 1)
  else cTail (r - (2 * k + 2))

/-- Explicit missing color in `{0, 1, 2}` for window `{j-2, j, j+2} (mod 2*k+9)`. -/
def missWord (k j : Nat) : Fin 3 :=
  let r := j % (2 * k + 9)
  if r = 0 ∨ r = 2 * k + 7 then 0
  else if r % 2 = 1 then 1
  else 2

theorem aWord_lt (k i : Nat) (h : i < 2 * k + 2) :
    aWord k i = if i % 2 = 0 then 0 else 1 := by
  unfold aWord
  have hlt : i < 2 * k + 9 := by omega
  simp only [Nat.mod_eq_of_lt hlt, h, ite_true]

theorem aWord_tail (k d : Nat) (hd : d < 7) :
    aWord k (2 * k + 2 + d) = aTail d := by
  unfold aWord
  have hlt : 2 * k + 2 + d < 2 * k + 9 := by omega
  have hnot : ¬ (2 * k + 2 + d < 2 * k + 2) := by omega
  have hsub : 2 * k + 2 + d - (2 * k + 2) = d := by omega
  simp only [Nat.mod_eq_of_lt hlt, hnot, ite_false, hsub]

theorem cWord_lt (k i : Nat) (h : i < 2 * k + 2) :
    cWord k i = if i % 2 = 0 then 0 else 1 := by
  unfold cWord
  have hlt : i < 2 * k + 9 := by omega
  simp only [Nat.mod_eq_of_lt hlt, h, ite_true]

theorem cWord_tail (k d : Nat) (hd : d < 7) :
    cWord k (2 * k + 2 + d) = cTail d := by
  unfold cWord
  have hlt : 2 * k + 2 + d < 2 * k + 9 := by omega
  have hnot : ¬ (2 * k + 2 + d < 2 * k + 2) := by omega
  have hsub : 2 * k + 2 + d - (2 * k + 2) = d := by omega
  simp only [Nat.mod_eq_of_lt hlt, hnot, ite_false, hsub]

theorem aWord_ne_next (k i : Nat) (hi : i < 2 * k + 9) :
    aWord k i ≠ aWord k ((i + 1) % (2 * k + 9)) := by
  by_cases h1 : i < 2 * k + 1
  · have h2 : (i + 1) % (2 * k + 9) = i + 1 := Nat.mod_eq_of_lt (by omega)
    rw [h2, aWord_lt k i (by omega), aWord_lt k (i + 1) (by omega)]
    by_cases hp : i % 2 = 0
    · have hp1 : ¬ (i + 1) % 2 = 0 := by omega
      simp only [hp, ite_true, hp1, ite_false]; decide
    · have hp1 : (i + 1) % 2 = 0 := by omega
      simp only [hp, ite_false, hp1, ite_true]; decide
  · have hcases : i = 2 * k + 1 ∨ i = 2 * k + 2 ∨ i = 2 * k + 3 ∨ i = 2 * k + 4 ∨
                  i = 2 * k + 5 ∨ i = 2 * k + 6 ∨ i = 2 * k + 7 ∨ i = 2 * k + 8 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h2 : (2 * k + 1 + 1) % (2 * k + 9) = 2 * k + 2 + 0 := Nat.mod_eq_of_lt (by omega)
      rw [h2, aWord_lt k (2 * k + 1) (by omega), aWord_tail k 0 (by decide)]
      have hp : ¬ (2 * k + 1) % 2 = 0 := by omega
      simp only [hp, ite_false]; decide
    · have h2 : (2 * k + 2 + 1) % (2 * k + 9) = 2 * k + 2 + 1 := Nat.mod_eq_of_lt (by omega)
      rw [h2, show 2 * k + 2 = 2 * k + 2 + 0 by omega, aWord_tail k 0 (by decide), aWord_tail k 1 (by decide)]
      decide
    · have h2 : (2 * k + 3 + 1) % (2 * k + 9) = 2 * k + 2 + 2 := Nat.mod_eq_of_lt (by omega)
      rw [h2, show 2 * k + 3 = 2 * k + 2 + 1 by omega, aWord_tail k 1 (by decide), aWord_tail k 2 (by decide)]
      decide
    · have h2 : (2 * k + 4 + 1) % (2 * k + 9) = 2 * k + 2 + 3 := Nat.mod_eq_of_lt (by omega)
      rw [h2, show 2 * k + 4 = 2 * k + 2 + 2 by omega, aWord_tail k 2 (by decide), aWord_tail k 3 (by decide)]
      decide
    · have h2 : (2 * k + 5 + 1) % (2 * k + 9) = 2 * k + 2 + 4 := Nat.mod_eq_of_lt (by omega)
      rw [h2, show 2 * k + 5 = 2 * k + 2 + 3 by omega, aWord_tail k 3 (by decide), aWord_tail k 4 (by decide)]
      decide
    · have h2 : (2 * k + 6 + 1) % (2 * k + 9) = 2 * k + 2 + 5 := Nat.mod_eq_of_lt (by omega)
      rw [h2, show 2 * k + 6 = 2 * k + 2 + 4 by omega, aWord_tail k 4 (by decide), aWord_tail k 5 (by decide)]
      decide
    · have h2 : (2 * k + 7 + 1) % (2 * k + 9) = 2 * k + 2 + 6 := Nat.mod_eq_of_lt (by omega)
      rw [h2, show 2 * k + 7 = 2 * k + 2 + 5 by omega, aWord_tail k 5 (by decide), aWord_tail k 6 (by decide)]
      decide
    · have h2 : (2 * k + 8 + 1) % (2 * k + 9) = 0 := by
        rw [show 2 * k + 8 + 1 = 2 * k + 9 by omega, Nat.mod_self]
      rw [h2, show 2 * k + 8 = 2 * k + 2 + 6 by omega, aWord_tail k 6 (by decide), aWord_lt k 0 (by omega)]
      decide

theorem aWord_ne_plus3 (k i : Nat) (hi : i < 2 * k + 9) :
    aWord k i ≠ aWord k ((i + 3) % (2 * k + 9)) := by
  by_cases h1 : i + 3 < 2 * k + 2
  · have h2 : (i + 3) % (2 * k + 9) = i + 3 := Nat.mod_eq_of_lt (by omega)
    rw [h2, aWord_lt k i (by omega), aWord_lt k (i + 3) (by omega)]
    by_cases hp : i % 2 = 0
    · have hp1 : ¬ (i + 3) % 2 = 0 := by omega
      simp only [hp, ite_true, hp1, ite_false]; decide
    · have hp1 : (i + 3) % 2 = 0 := by omega
      simp only [hp, ite_false, hp1, ite_true]; decide
  · have hcases : i = 2 * k - 1 ∨ i = 2 * k ∨ i = 2 * k + 1 ∨ i = 2 * k + 2 ∨ i = 2 * k + 3 ∨
                  i = 2 * k + 4 ∨ i = 2 * k + 5 ∨ i = 2 * k + 6 ∨ i = 2 * k + 7 ∨ i = 2 * k + 8 := by omega
    rcases hcases with h | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · by_cases hk : k = 0
      · subst hk; have : i = 0 := by omega
        subst this; decide
      · have h2 : (i + 3) % (2 * k + 9) = 2 * k + 2 + 0 := by
          rw [show i + 3 = 2 * k + 2 + 0 by omega]; exact Nat.mod_eq_of_lt (by omega)
        rw [h2, aWord_lt k i (by omega), aWord_tail k 0 (by decide)]
        have hp : ¬ i % 2 = 0 := by omega
        simp only [hp, ite_false]; decide
    · have h2 : (2 * k + 3) % (2 * k + 9) = 2 * k + 2 + 1 := Nat.mod_eq_of_lt (by omega)
      rw [h2, aWord_lt k (2 * k) (by omega), aWord_tail k 1 (by decide)]
      have hp : (2 * k) % 2 = 0 := by omega
      simp only [hp, ite_true]; decide
    · have h2 : (2 * k + 1 + 3) % (2 * k + 9) = 2 * k + 2 + 2 := Nat.mod_eq_of_lt (by omega)
      rw [h2, aWord_lt k (2 * k + 1) (by omega), aWord_tail k 2 (by decide)]
      have hp : ¬ (2 * k + 1) % 2 = 0 := by omega
      simp only [hp, ite_false]; decide
    · have h2 : (2 * k + 2 + 3) % (2 * k + 9) = 2 * k + 2 + 3 := Nat.mod_eq_of_lt (by omega)
      rw [h2, show 2 * k + 2 = 2 * k + 2 + 0 by omega, aWord_tail k 0 (by decide), aWord_tail k 3 (by decide)]
      decide
    · have h2 : (2 * k + 3 + 3) % (2 * k + 9) = 2 * k + 2 + 4 := Nat.mod_eq_of_lt (by omega)
      rw [h2, show 2 * k + 3 = 2 * k + 2 + 1 by omega, aWord_tail k 1 (by decide), aWord_tail k 4 (by decide)]
      decide
    · have h2 : (2 * k + 4 + 3) % (2 * k + 9) = 2 * k + 2 + 5 := Nat.mod_eq_of_lt (by omega)
      rw [h2, show 2 * k + 4 = 2 * k + 2 + 2 by omega, aWord_tail k 2 (by decide), aWord_tail k 5 (by decide)]
      decide
    · have h2 : (2 * k + 5 + 3) % (2 * k + 9) = 2 * k + 2 + 6 := Nat.mod_eq_of_lt (by omega)
      rw [h2, show 2 * k + 5 = 2 * k + 2 + 3 by omega, aWord_tail k 3 (by decide), aWord_tail k 6 (by decide)]
      decide
    · have h2 : (2 * k + 6 + 3) % (2 * k + 9) = 0 := by
        rw [show 2 * k + 6 + 3 = 2 * k + 9 by omega, Nat.mod_self]
      rw [h2, show 2 * k + 6 = 2 * k + 2 + 4 by omega, aWord_tail k 4 (by decide), aWord_lt k 0 (by omega)]
      decide
    · have h2 : (2 * k + 7 + 3) % (2 * k + 9) = 1 := by
        rw [show 2 * k + 7 + 3 = 1 + (2 * k + 9) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h2, show 2 * k + 7 = 2 * k + 2 + 5 by omega, aWord_tail k 5 (by decide), aWord_lt k 1 (by omega)]
      decide
    · have h2 : (2 * k + 8 + 3) % (2 * k + 9) = 2 := by
        rw [show 2 * k + 8 + 3 = 2 + (2 * k + 9) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h2, show 2 * k + 8 = 2 * k + 2 + 6 by omega, aWord_tail k 6 (by decide)]
      by_cases hk : k = 0
      · subst hk; decide
      · rw [aWord_lt k 2 (by omega)]; decide

theorem cWord_ne_next (k i : Nat) (hi : i < 2 * k + 9) :
    cWord k i ≠ cWord k ((i + 1) % (2 * k + 9)) := by
  by_cases h1 : i < 2 * k + 1
  · have h2 : (i + 1) % (2 * k + 9) = i + 1 := Nat.mod_eq_of_lt (by omega)
    rw [h2, cWord_lt k i (by omega), cWord_lt k (i + 1) (by omega)]
    by_cases hp : i % 2 = 0
    · have hp1 : ¬ (i + 1) % 2 = 0 := by omega
      simp only [hp, ite_true, hp1, ite_false]; decide
    · have hp1 : (i + 1) % 2 = 0 := by omega
      simp only [hp, ite_false, hp1, ite_true]; decide
  · have hcases : i = 2 * k + 1 ∨ i = 2 * k + 2 ∨ i = 2 * k + 3 ∨ i = 2 * k + 4 ∨
                  i = 2 * k + 5 ∨ i = 2 * k + 6 ∨ i = 2 * k + 7 ∨ i = 2 * k + 8 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h2 : (2 * k + 1 + 1) % (2 * k + 9) = 2 * k + 2 + 0 := Nat.mod_eq_of_lt (by omega)
      rw [h2, cWord_lt k (2 * k + 1) (by omega), cWord_tail k 0 (by decide)]
      have hp : ¬ (2 * k + 1) % 2 = 0 := by omega
      simp only [hp, ite_false]; decide
    · have h2 : (2 * k + 2 + 1) % (2 * k + 9) = 2 * k + 2 + 1 := Nat.mod_eq_of_lt (by omega)
      rw [h2, show 2 * k + 2 = 2 * k + 2 + 0 by omega, cWord_tail k 0 (by decide), cWord_tail k 1 (by decide)]
      decide
    · have h2 : (2 * k + 3 + 1) % (2 * k + 9) = 2 * k + 2 + 2 := Nat.mod_eq_of_lt (by omega)
      rw [h2, show 2 * k + 3 = 2 * k + 2 + 1 by omega, cWord_tail k 1 (by decide), cWord_tail k 2 (by decide)]
      decide
    · have h2 : (2 * k + 4 + 1) % (2 * k + 9) = 2 * k + 2 + 3 := Nat.mod_eq_of_lt (by omega)
      rw [h2, show 2 * k + 4 = 2 * k + 2 + 2 by omega, cWord_tail k 2 (by decide), cWord_tail k 3 (by decide)]
      decide
    · have h2 : (2 * k + 5 + 1) % (2 * k + 9) = 2 * k + 2 + 4 := Nat.mod_eq_of_lt (by omega)
      rw [h2, show 2 * k + 5 = 2 * k + 2 + 3 by omega, cWord_tail k 3 (by decide), cWord_tail k 4 (by decide)]
      decide
    · have h2 : (2 * k + 6 + 1) % (2 * k + 9) = 2 * k + 2 + 5 := Nat.mod_eq_of_lt (by omega)
      rw [h2, show 2 * k + 6 = 2 * k + 2 + 4 by omega, cWord_tail k 4 (by decide), cWord_tail k 5 (by decide)]
      decide
    · have h2 : (2 * k + 7 + 1) % (2 * k + 9) = 2 * k + 2 + 6 := Nat.mod_eq_of_lt (by omega)
      rw [h2, show 2 * k + 7 = 2 * k + 2 + 5 by omega, cWord_tail k 5 (by decide), cWord_tail k 6 (by decide)]
      decide
    · have h2 : (2 * k + 8 + 1) % (2 * k + 9) = 0 := by
        rw [show 2 * k + 8 + 1 = 2 * k + 9 by omega, Nat.mod_self]
      rw [h2, show 2 * k + 8 = 2 * k + 2 + 6 by omega, cWord_tail k 6 (by decide), cWord_lt k 0 (by omega)]
      decide

theorem cWord_ne_a_adj (k i : Nat) (hi : i < 2 * k + 9) :
    cWord k i ≠ aWord k ((i + 1) % (2 * k + 9)) ∧
    cWord k i ≠ aWord k ((i + 2 * k + 8) % (2 * k + 9)) := by
  by_cases h0 : i = 0
  · subst h0
    have h1 : (0 + 1) % (2 * k + 9) = 1 := Nat.mod_eq_of_lt (by omega)
    have h2 : (0 + 2 * k + 8) % (2 * k + 9) = 2 * k + 2 + 6 := by
      rw [show 0 + 2 * k + 8 = 2 * k + 2 + 6 by omega]; exact Nat.mod_eq_of_lt (by omega)
    rw [h1, h2, cWord_lt k 0 (by omega), aWord_lt k 1 (by omega), aWord_tail k 6 (by decide)]
    decide
  · by_cases hmid : i < 2 * k + 1
    · have h1 : (i + 1) % (2 * k + 9) = i + 1 := Nat.mod_eq_of_lt (by omega)
      have h2 : (i + 2 * k + 8) % (2 * k + 9) = i - 1 := by
        rw [show i + 2 * k + 8 = (i - 1) + (2 * k + 9) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2, cWord_lt k i (by omega), aWord_lt k (i + 1) (by omega), aWord_lt k (i - 1) (by omega)]
      by_cases hp : i % 2 = 0
      · have hp1 : ¬ (i + 1) % 2 = 0 := by omega
        have hp2 : ¬ (i - 1) % 2 = 0 := by omega
        simp only [hp, ite_true, hp1, hp2, ite_false]; decide
      · have hp1 : (i + 1) % 2 = 0 := by omega
        have hp2 : (i - 1) % 2 = 0 := by omega
        simp only [hp, ite_false, hp1, hp2, ite_true]; decide
    · have hcases : i = 2 * k + 1 ∨ i = 2 * k + 2 ∨ i = 2 * k + 3 ∨ i = 2 * k + 4 ∨
                    i = 2 * k + 5 ∨ i = 2 * k + 6 ∨ i = 2 * k + 7 ∨ i = 2 * k + 8 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have h1 : (2 * k + 1 + 1) % (2 * k + 9) = 2 * k + 2 + 0 := Nat.mod_eq_of_lt (by omega)
        have h2 : (2 * k + 1 + 2 * k + 8) % (2 * k + 9) = 2 * k := by
          rw [show 2 * k + 1 + 2 * k + 8 = 2 * k + (2 * k + 9) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, h2, cWord_lt k (2 * k + 1) (by omega), aWord_tail k 0 (by decide), aWord_lt k (2 * k) (by omega)]
        have hp1 : ¬ (2 * k + 1) % 2 = 0 := by omega
        have hp2 : (2 * k) % 2 = 0 := by omega
        simp only [hp1, ite_false, hp2, ite_true]; decide
      · have h1 : (2 * k + 2 + 1) % (2 * k + 9) = 2 * k + 2 + 1 := Nat.mod_eq_of_lt (by omega)
        have h2 : (2 * k + 2 + 2 * k + 8) % (2 * k + 9) = 2 * k + 1 := by
          rw [show 2 * k + 2 + 2 * k + 8 = (2 * k + 1) + (2 * k + 9) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, h2, show 2 * k + 2 = 2 * k + 2 + 0 by omega, cWord_tail k 0 (by decide), aWord_tail k 1 (by decide), aWord_lt k (2 * k + 1) (by omega)]
        have hp : ¬ (2 * k + 1) % 2 = 0 := by omega
        simp only [hp, ite_false]; decide
      · have h1 : (2 * k + 3 + 1) % (2 * k + 9) = 2 * k + 2 + 2 := Nat.mod_eq_of_lt (by omega)
        have h2 : (2 * k + 3 + 2 * k + 8) % (2 * k + 9) = 2 * k + 2 + 0 := by
          rw [show 2 * k + 3 + 2 * k + 8 = (2 * k + 2 + 0) + (2 * k + 9) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, h2, show 2 * k + 3 = 2 * k + 2 + 1 by omega, cWord_tail k 1 (by decide), aWord_tail k 2 (by decide), aWord_tail k 0 (by decide)]
        decide
      · have h1 : (2 * k + 4 + 1) % (2 * k + 9) = 2 * k + 2 + 3 := Nat.mod_eq_of_lt (by omega)
        have h2 : (2 * k + 4 + 2 * k + 8) % (2 * k + 9) = 2 * k + 2 + 1 := by
          rw [show 2 * k + 4 + 2 * k + 8 = (2 * k + 2 + 1) + (2 * k + 9) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, h2, show 2 * k + 4 = 2 * k + 2 + 2 by omega, cWord_tail k 2 (by decide), aWord_tail k 3 (by decide), aWord_tail k 1 (by decide)]
        decide
      · have h1 : (2 * k + 5 + 1) % (2 * k + 9) = 2 * k + 2 + 4 := Nat.mod_eq_of_lt (by omega)
        have h2 : (2 * k + 5 + 2 * k + 8) % (2 * k + 9) = 2 * k + 2 + 2 := by
          rw [show 2 * k + 5 + 2 * k + 8 = (2 * k + 2 + 2) + (2 * k + 9) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, h2, show 2 * k + 5 = 2 * k + 2 + 3 by omega, cWord_tail k 3 (by decide), aWord_tail k 4 (by decide), aWord_tail k 2 (by decide)]
        decide
      · have h1 : (2 * k + 6 + 1) % (2 * k + 9) = 2 * k + 2 + 5 := Nat.mod_eq_of_lt (by omega)
        have h2 : (2 * k + 6 + 2 * k + 8) % (2 * k + 9) = 2 * k + 2 + 3 := by
          rw [show 2 * k + 6 + 2 * k + 8 = (2 * k + 2 + 3) + (2 * k + 9) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, h2, show 2 * k + 6 = 2 * k + 2 + 4 by omega, cWord_tail k 4 (by decide), aWord_tail k 5 (by decide), aWord_tail k 3 (by decide)]
        decide
      · have h1 : (2 * k + 7 + 1) % (2 * k + 9) = 2 * k + 2 + 6 := Nat.mod_eq_of_lt (by omega)
        have h2 : (2 * k + 7 + 2 * k + 8) % (2 * k + 9) = 2 * k + 2 + 4 := by
          rw [show 2 * k + 7 + 2 * k + 8 = (2 * k + 2 + 4) + (2 * k + 9) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, h2, show 2 * k + 7 = 2 * k + 2 + 5 by omega, cWord_tail k 5 (by decide), aWord_tail k 6 (by decide), aWord_tail k 4 (by decide)]
        decide
      · have h1 : (2 * k + 8 + 1) % (2 * k + 9) = 0 := by
          rw [show 2 * k + 8 + 1 = 2 * k + 9 by omega, Nat.mod_self]
        have h2 : (2 * k + 8 + 2 * k + 8) % (2 * k + 9) = 2 * k + 2 + 5 := by
          rw [show 2 * k + 8 + 2 * k + 8 = (2 * k + 2 + 5) + (2 * k + 9) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, h2, show 2 * k + 8 = 2 * k + 2 + 6 by omega, cWord_tail k 6 (by decide), aWord_lt k 0 (by omega), aWord_tail k 5 (by decide)]
        decide

theorem aWord_even_ne_1 (k i : Nat) (hi : i < 2 * k + 9) (he : i % 2 = 0) : aWord k i ≠ 1 := by
  by_cases h1 : i < 2 * k + 2
  · rw [aWord_lt k i h1]; simp only [he, ite_true]; decide
  · have : i = 2 * k + 2 + 0 ∨ i = 2 * k + 2 + 2 ∨ i = 2 * k + 2 + 4 ∨ i = 2 * k + 2 + 6 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · rw [aWord_tail k 0 (by decide)]; decide
    · rw [aWord_tail k 2 (by decide)]; decide
    · rw [aWord_tail k 4 (by decide)]; decide
    · rw [aWord_tail k 6 (by decide)]; decide

theorem aWord_odd_ne_2 (k i : Nat) (hi : i < 2 * k + 9) (ho : i % 2 = 1) : aWord k i ≠ 2 := by
  by_cases h1 : i < 2 * k + 2
  · rw [aWord_lt k i h1]
    have hne : ¬ i % 2 = 0 := by omega
    simp only [hne, ite_false]; decide
  · have : i = 2 * k + 2 + 1 ∨ i = 2 * k + 2 + 3 ∨ i = 2 * k + 2 + 5 := by omega
    rcases this with rfl | rfl | rfl
    · rw [aWord_tail k 1 (by decide)]; decide
    · rw [aWord_tail k 3 (by decide)]; decide
    · rw [aWord_tail k 5 (by decide)]; decide

/-- **Key Absorption Lemma (`g >= 9`)**: For ALL `k : Nat` and ALL `j < 2*k+9`,
    `missWord k j` misses ALL THREE colors `a(j-1), a(j+1), a(j+3)`. -/
theorem missWord_valid (k j : Nat) (hj : j < 2 * k + 9) :
    missWord k j ≠ aWord k ((j + 2 * k + 8) % (2 * k + 9)) ∧
    missWord k j ≠ aWord k ((j + 1) % (2 * k + 9)) ∧
    missWord k j ≠ aWord k ((j + 3) % (2 * k + 9)) := by
  by_cases h0 : j = 0
  · subst h0
    have hm : missWord k 0 = 0 := by unfold missWord; simp
    rw [hm]
    have e1 : (0 + 2 * k + 8) % (2 * k + 9) = 2 * k + 2 + 6 := by
      rw [show 0 + 2 * k + 8 = 2 * k + 2 + 6 by omega]; exact Nat.mod_eq_of_lt (by omega)
    have e2 : (0 + 1) % (2 * k + 9) = 1 := Nat.mod_eq_of_lt (by omega)
    have e3 : (0 + 3) % (2 * k + 9) = 3 := Nat.mod_eq_of_lt (by omega)
    rw [e1, e2, e3, aWord_tail k 6 (by decide), aWord_lt k 1 (by omega)]
    refine ⟨by decide, by decide, ?_⟩
    by_cases hk : k = 0
    · subst hk; decide
    · rw [aWord_lt k 3 (by omega)]; decide
  · by_cases htop : j ≥ 2 * k + 6
    · have hcases : j = 2 * k + 6 ∨ j = 2 * k + 7 ∨ j = 2 * k + 8 := by omega
      rcases hcases with rfl | rfl | rfl
      · have hm : missWord k (2 * k + 6) = 2 := by
          unfold missWord
          rw [Nat.mod_eq_of_lt (by omega : 2 * k + 6 < 2 * k + 9)]
          have hc1 : ¬ (2 * k + 6 = 0 ∨ 2 * k + 6 = 2 * k + 7) := by omega
          have hc2 : ¬ (2 * k + 6) % 2 = 1 := by omega
          simp only [hc1, hc2, ite_false]
        rw [hm]
        have e1 : (2 * k + 6 + 2 * k + 8) % (2 * k + 9) = 2 * k + 5 := by
          rw [show 2 * k + 6 + 2 * k + 8 = (2 * k + 5) + (2 * k + 9) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have e2 : (2 * k + 6 + 1) % (2 * k + 9) = 2 * k + 7 := Nat.mod_eq_of_lt (by omega)
        have e3 : (2 * k + 6 + 3) % (2 * k + 9) = 0 := by
          rw [show 2 * k + 6 + 3 = 2 * k + 9 by omega, Nat.mod_self]
        rw [e1, e2, e3, aWord_lt k 0 (by omega)]
        exact ⟨(aWord_odd_ne_2 k (2 * k + 5) (by omega) (by omega)).symm,
               (aWord_odd_ne_2 k (2 * k + 7) (by omega) (by omega)).symm, by decide⟩
      · have hm : missWord k (2 * k + 7) = 0 := by
          unfold missWord
          rw [Nat.mod_eq_of_lt (by omega : 2 * k + 7 < 2 * k + 9)]
          simp
        rw [hm]
        have e1 : (2 * k + 7 + 2 * k + 8) % (2 * k + 9) = 2 * k + 2 + 4 := by
          rw [show 2 * k + 7 + 2 * k + 8 = (2 * k + 2 + 4) + (2 * k + 9) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have e2 : (2 * k + 7 + 1) % (2 * k + 9) = 2 * k + 2 + 6 := Nat.mod_eq_of_lt (by omega)
        have e3 : (2 * k + 7 + 3) % (2 * k + 9) = 1 := by
          rw [show 2 * k + 7 + 3 = 1 + (2 * k + 9) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [e1, e2, e3, aWord_tail k 4 (by decide), aWord_tail k 6 (by decide), aWord_lt k 1 (by omega)]
        decide
      · have hm : missWord k (2 * k + 8) = 2 := by
          unfold missWord
          rw [Nat.mod_eq_of_lt (by omega : 2 * k + 8 < 2 * k + 9)]
          have hc1 : ¬ (2 * k + 8 = 0 ∨ 2 * k + 8 = 2 * k + 7) := by omega
          have hc2 : ¬ (2 * k + 8) % 2 = 1 := by omega
          simp only [hc1, hc2, ite_false]
        rw [hm]
        have e1 : (2 * k + 8 + 2 * k + 8) % (2 * k + 9) = 2 * k + 7 := by
          rw [show 2 * k + 8 + 2 * k + 8 = (2 * k + 7) + (2 * k + 9) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have e2 : (2 * k + 8 + 1) % (2 * k + 9) = 0 := by
          rw [show 2 * k + 8 + 1 = 2 * k + 9 by omega, Nat.mod_self]
        have e3 : (2 * k + 8 + 3) % (2 * k + 9) = 2 := by
          rw [show 2 * k + 8 + 3 = 2 + (2 * k + 9) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [e1, e2, e3, aWord_lt k 0 (by omega)]
        refine ⟨(aWord_odd_ne_2 k (2 * k + 7) (by omega) (by omega)).symm, by decide, ?_⟩
        by_cases hk : k = 0
        · subst hk; decide
        · rw [aWord_lt k 2 (by omega)]; decide
    · have e1 : (j + 2 * k + 8) % (2 * k + 9) = j - 1 := by
        rw [show j + 2 * k + 8 = (j - 1) + (2 * k + 9) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have e2 : (j + 1) % (2 * k + 9) = j + 1 := Nat.mod_eq_of_lt (by omega)
      have e3 : (j + 3) % (2 * k + 9) = j + 3 := Nat.mod_eq_of_lt (by omega)
      rw [e1, e2, e3]
      have hne07 : ¬ (j = 0 ∨ j = 2 * k + 7) := by omega
      by_cases hp : j % 2 = 1
      · have hm : missWord k j = 1 := by
          unfold missWord; rw [Nat.mod_eq_of_lt hj]; simp only [hne07, ite_false, hp, ite_true]
        rw [hm]
        exact ⟨(aWord_even_ne_1 k (j - 1) (by omega) (by omega)).symm,
               (aWord_even_ne_1 k (j + 1) (by omega) (by omega)).symm,
               (aWord_even_ne_1 k (j + 3) (by omega) (by omega)).symm⟩
      · have hm : missWord k j = 2 := by
          unfold missWord; rw [Nat.mod_eq_of_lt hj]; simp only [hne07, hp, ite_false]
        rw [hm]
        exact ⟨(aWord_odd_ne_2 k (j - 1) (by omega) (by omega)).symm,
               (aWord_odd_ne_2 k (j + 1) (by omega) (by omega)).symm,
               (aWord_odd_ne_2 k (j + 3) (by omega) (by omega)).symm⟩

/-- **Theorem 2 (Case ALL odd `g = 2*k + 9 >= 9`)**: Every graph of odd girth `g = 2*k+9 >= 9`
    possessing a `g`-cycle `C` whose anti-neighborhood `R = V \ N[C]` is bipartite is 4-colorable. -/
theorem odd_girth_ge9_four_colorable {V : Type u} (G : Graph V) (k : Nat)
    (C : ShortestOddCycle G (2 * k + 9))
    (hR : BipartiteOn G (fun x => ¬ ClosedN G (fun y => ∃ i : Fin (2 * k + 9), y = C.v i) x)) :
    Colorable G 4 := by
  classical
  let g := 2 * k + 9
  have hg9 : 9 ≤ g := by omega
  have hg7 : 7 ≤ g := by omega
  have hgpos : 0 < g := by omega
  obtain ⟨cR, hcR⟩ := hR
  let onC (x : V) : Prop := ∃ i : Fin g, x = C.v i
  let inX (x : V) : Prop := ¬ onC x ∧ ∃ i : Fin g, G.adj x (C.v i)
  let isD (x : V) (m : Fin g) : Prop :=
    inX x ∧ G.adj x (C.v ⟨(m.val + g - 1) % g, Nat.mod_lt _ hgpos⟩) ∧
            G.adj x (C.v ⟨(m.val + 1) % g, Nat.mod_lt _ hgpos⟩)
  let isS (x : V) (i : Fin g) : Prop :=
    inX x ∧ G.adj x (C.v i) ∧ ∀ j : Fin g, G.adj x (C.v j) → j = i

  have hX_class : ∀ x, inX x → (∃ m : Fin g, isD x m) ∨ (∃ i : Fin g, isS x i) := by
    intro x hx
    obtain ⟨hnoC, i, hi⟩ := hx
    by_cases h2 : ∃ j : Fin g, j ≠ i ∧ G.adj x (C.v j)
    · obtain ⟨j, hne, hj⟩ := h2
      left
      have hd := common_nbr_cycDist C hi hj
      have h_i := i.isLt; have h_j := j.isLt
      have hne' : i.val ≠ j.val := fun e => hne (Fin.ext e.symm)
      rcases hd with h0 | h2' | hm2
      · exfalso
        rw [cycDist_eq_ite h_i h_j] at h0; grind
      · let m : Fin g := ⟨(i.val + 1) % g, Nat.mod_lt _ hgpos⟩
        have hm1 : (⟨(m.val + g - 1) % g, Nat.mod_lt _ hgpos⟩ : Fin g) = i :=
          Fin.ext (add_sub_mod_eq (by omega) h_i)
        have hm2' : (⟨(m.val + 1) % g, Nat.mod_lt _ hgpos⟩ : Fin g) = j :=
          Fin.ext (add_one_add_one_mod hg7 h_i h_j h2')
        exact ⟨m, ⟨hnoC, i, hi⟩, hm1 ▸ hi, hm2' ▸ hj⟩
      · let m : Fin g := ⟨(j.val + 1) % g, Nat.mod_lt _ hgpos⟩
        have hji : cycDist g j.val i.val = 2 := by
          rw [cycDist_eq_ite h_i h_j] at hm2; rw [cycDist_eq_ite h_j h_i]; grind
        have hm1 : (⟨(m.val + g - 1) % g, Nat.mod_lt _ hgpos⟩ : Fin g) = j :=
          Fin.ext (add_sub_mod_eq (by omega) h_j)
        have hm2' : (⟨(m.val + 1) % g, Nat.mod_lt _ hgpos⟩ : Fin g) = i :=
          Fin.ext (add_one_add_one_mod hg7 h_j h_i hji)
        exact ⟨m, ⟨hnoC, i, hi⟩, hm1 ▸ hj, hm2' ▸ hi⟩
    · right
      refine ⟨i, ⟨hnoC, i, hi⟩, hi, fun j hj => ?_⟩
      exact Classical.byContradiction fun hne => h2 ⟨j, hne, hj⟩

  have hD_uniq : ∀ x m1 m2, isD x m1 → isD x m2 → m1 = m2 := by
    intro x m1 m2 ⟨_, h1a, h1b⟩ ⟨_, h2a, h2b⟩
    have t1 := at_most_two_anchors hg7 C h1a h1b h2a
    have t2 := at_most_two_anchors hg7 C h1a h1b h2b
    apply Fin.ext
    have e1 : (m1.val + g - 1) % g ≠ (m1.val + 1) % g := doubleton_mid_ne hg7 m1.isLt
    have p1 : (m1.val + g - 1) % g = (m2.val + g - 1) % g ∨ (m1.val + 1) % g = (m2.val + g - 1) % g := by
      rcases t1 with h | h | h
      · exact absurd (congrArg Fin.val h) e1
      · exact Or.inl (congrArg Fin.val h)
      · exact Or.inr (congrArg Fin.val h)
    have p2 : (m1.val + g - 1) % g = (m2.val + 1) % g ∨ (m1.val + 1) % g = (m2.val + 1) % g := by
      rcases t2 with h | h | h
      · exact absurd (congrArg Fin.val h) e1
      · exact Or.inl (congrArg Fin.val h)
      · exact Or.inr (congrArg Fin.val h)
    exact doubleton_mid_uniq hg7 m1.isLt m2.isLt p1 p2

  have hDS_disj : ∀ x m i, isD x m → isS x i → False := by
    intro x m i ⟨_, h1, h2⟩ ⟨_, _, huniq⟩
    have e1 := huniq _ h1; have e2 := huniq _ h2
    have h12 : (m.val + g - 1) % g = (m.val + 1) % g := congrArg Fin.val (e1.trans e2.symm)
    exact doubleton_mid_ne hg7 m.isLt h12

  let colNC (x : V) : Fin 3 :=
    if hC : onC x then cWord k hC.choose.val
    else if hD : ∃ m : Fin g, isD x m then aWord k hD.choose.val
    else if hS : ∃ i : Fin g, isS x i then aWord k ((hS.choose.val + 1) % g)
    else 0

  have hcol_onC : ∀ i : Fin g, colNC (C.v i) = cWord k i.val := by
    intro i
    have hon : onC (C.v i) := ⟨i, rfl⟩
    simp only [colNC, hon, dite_true]
    rw [cycle_v_inj C hon.choose_spec.symm]

  have hcol_D : ∀ x m, isD x m → colNC x = aWord k m.val := by
    intro x m hm
    have hexD : ∃ m' : Fin g, isD x m' := ⟨m, hm⟩
    simp only [colNC, hm.1.1, dite_false, hexD, dite_true]
    rw [hD_uniq x hexD.choose m hexD.choose_spec hm]

  have hcol_S : ∀ x i, isS x i → colNC x = aWord k ((i.val + 1) % g) := by
    intro x i hi
    have hnoD : ¬ ∃ m : Fin g, isD x m := fun ⟨m, hm⟩ => hDS_disj x m i hm hi
    have hexS : ∃ i' : Fin g, isS x i' := ⟨i, hi⟩
    simp only [colNC, hi.1.1, dite_false, hnoD, hexS, dite_true]
    rw [hi.2.2 hexS.choose hexS.choose_spec.2.1]

  have ha_diff : ∀ p q : Fin g,
      (cycDist g p.val q.val = 1 ∨ cycDist g p.val q.val = 3 ∨
       cycDist g p.val q.val = g - 3 ∨ cycDist g p.val q.val = g - 1) →
      aWord k p.val ≠ aWord k q.val := by
    intro p q hd
    have hp := p.isLt; have hq := q.isLt
    rcases hd with h1 | h3 | hm3 | hm1
    · have : q.val = (p.val + 1) % g := cycDist_eq_val_add hp hq (by omega) h1
      rw [this]; exact aWord_ne_next k p.val hp
    · have : q.val = (p.val + 3) % g := cycDist_eq_val_add hp hq (by omega) h3
      rw [this]; exact aWord_ne_plus3 k p.val hp
    · have hqp : cycDist g q.val p.val = 3 := by
        rw [cycDist_eq_ite hp hq] at hm3; rw [cycDist_eq_ite hq hp]; grind
      have : p.val = (q.val + 3) % g := cycDist_eq_val_add hq hp (by omega) hqp
      rw [this]; exact (aWord_ne_plus3 k q.val hq).symm
    · have hqp : cycDist g q.val p.val = 1 := by
        rw [cycDist_eq_ite hp hq] at hm1; rw [cycDist_eq_ite hq hp]; grind
      have : p.val = (q.val + 1) % g := cycDist_eq_val_add hq hp (by omega) hqp
      rw [this]; exact (aWord_ne_next k q.val hq).symm

  have hcolNC_valid : ∀ u w, ClosedN G onC u → ClosedN G onC w → G.adj u w → colNC u ≠ colNC w := by
    intro u w hu hw huw
    have hmem : ∀ x, ClosedN G onC x → onC x ∨ inX x := by
      intro x hx
      by_cases hc : onC x
      · exact Or.inl hc
      · right; refine ⟨hc, ?_⟩
        rcases hx with h1 | ⟨y, ⟨i, rfl⟩, hy⟩
        · exact absurd h1 hc
        · exact ⟨i, G.symm hy⟩
    rcases hmem u hu with ⟨i, rfl⟩ | huX
    · rcases hmem w hw with ⟨j, rfl⟩ | hwX
      · rw [hcol_onC i, hcol_onC j]
        rcases cycle_chordless C huw with h1 | hm1
        · have hj : j.val = (i.val + 1) % g := cycDist_eq_val_add i.isLt j.isLt (by omega) h1
          rw [hj]; exact cWord_ne_next k i.val i.isLt
        · have hji : cycDist g j.val i.val = 1 := by
            rw [cycDist_eq_ite i.isLt j.isLt] at hm1; rw [cycDist_eq_ite j.isLt i.isLt]; grind
          have hi : i.val = (j.val + 1) % g := cycDist_eq_val_add j.isLt i.isLt (by omega) hji
          rw [hi]; exact (cWord_ne_next k j.val j.isLt).symm
      · rw [hcol_onC i]
        rcases hX_class w hwX with ⟨m, hm⟩ | ⟨j, hj⟩
        · rw [hcol_D w m hm]
          have t := at_most_two_anchors hg7 C hm.2.1 hm.2.2 (G.symm huw)
          have h_m := m.isLt; have h_i := i.isLt
          rcases t with e | e | e
          · exact absurd (congrArg Fin.val e) (doubleton_mid_ne hg7 h_m)
          · have ei : (m.val + g - 1) % g = i.val := congrArg Fin.val e
            have hmv : m.val = (i.val + 1) % g := (doubleton_nbr_to_mid hg7 h_m h_i).1 ei
            rw [hmv]; exact (cWord_ne_a_adj k i.val h_i).1
          · have ei : (m.val + 1) % g = i.val := congrArg Fin.val e
            have hmv : m.val = (i.val + g - 1) % g := (doubleton_nbr_to_mid hg7 h_m h_i).2 ei
            have hmv' : m.val = (i.val + 2 * k + 8) % (2 * k + 9) := by
              rw [hmv]; show (i.val + (2 * k + 9) - 1) % (2 * k + 9) = _; rw [show i.val + (2 * k + 9) - 1 = i.val + 2 * k + 8 by omega]
            rw [hmv']; exact (cWord_ne_a_adj k i.val h_i).2
        · rw [hcol_S w j hj]
          have e := hj.2.2 i (G.symm huw)
          subst e; exact (cWord_ne_a_adj k i.val i.isLt).1
    · rcases hmem w hw with ⟨j, rfl⟩ | hwX
      · rw [hcol_onC j]
        rcases hX_class u huX with ⟨m, hm⟩ | ⟨i, hi⟩
        · rw [hcol_D u m hm]
          have t := at_most_two_anchors hg7 C hm.2.1 hm.2.2 huw
          have h_m := m.isLt; have h_j := j.isLt
          rcases t with e | e | e
          · exact absurd (congrArg Fin.val e) (doubleton_mid_ne hg7 h_m)
          · have ej : (m.val + g - 1) % g = j.val := congrArg Fin.val e
            have hmv : m.val = (j.val + 1) % g := (doubleton_nbr_to_mid hg7 h_m h_j).1 ej
            rw [hmv]; exact (cWord_ne_a_adj k j.val h_j).1.symm
          · have ej : (m.val + 1) % g = j.val := congrArg Fin.val e
            have hmv : m.val = (j.val + g - 1) % g := (doubleton_nbr_to_mid hg7 h_m h_j).2 ej
            have hmv' : m.val = (j.val + 2 * k + 8) % (2 * k + 9) := by
              rw [hmv]; show (j.val + (2 * k + 9) - 1) % (2 * k + 9) = _; rw [show j.val + (2 * k + 9) - 1 = j.val + 2 * k + 8 by omega]
            rw [hmv']; exact (cWord_ne_a_adj k j.val h_j).2.symm
        · rw [hcol_S u i hi]
          have e := hi.2.2 j huw
          subst e; exact (cWord_ne_a_adj k j.val j.isLt).1.symm
      · rcases hX_class u huX with ⟨m1, hm1⟩ | ⟨i1, hi1⟩
        · rcases hX_class w hwX with ⟨m2, hm2⟩ | ⟨i2, hi2⟩
          · rw [hcol_D u m1 hm1, hcol_D w m2 hm2]
            have e1 := edge_anchors_cycDist hg7 C huw hm1.2.1 hm2.2.1
            have hsh := (cycDist_shift_same hg9 m1.isLt m2.isLt).1
            dsimp only at e1; rw [hsh] at e1
            exact ha_diff m1 m2 e1
          · rw [hcol_D u m1 hm1, hcol_S w i2 hi2]
            have e1 := edge_anchors_cycDist hg7 C (G.symm huw) hi2.2.1 hm1.2.1
            have e2 := edge_anchors_cycDist hg7 C (G.symm huw) hi2.2.1 hm1.2.2
            dsimp only at e1 e2
            exact ha_diff m1 ⟨(i2.val + 1) % g, Nat.mod_lt _ hgpos⟩
              (doubleton_to_single_cycDist hg9 m1.isLt i2.isLt e1 e2)
        · rcases hX_class w hwX with ⟨m2, hm2⟩ | ⟨i2, hi2⟩
          · rw [hcol_S u i1 hi1, hcol_D w m2 hm2]
            have e1 := edge_anchors_cycDist hg7 C huw hi1.2.1 hm2.2.1
            have e2 := edge_anchors_cycDist hg7 C huw hi1.2.1 hm2.2.2
            dsimp only at e1 e2
            exact ha_diff ⟨(i1.val + 1) % g, Nat.mod_lt _ hgpos⟩ m2
              (single_to_doubleton_cycDist hg9 i1.isLt m2.isLt e1 e2)
          · rw [hcol_S u i1 hi1, hcol_S w i2 hi2]
            have e1 := edge_anchors_cycDist hg7 C huw hi1.2.1 hi2.2.1
            have hsh := (cycDist_shift_same hg9 i1.isLt i2.isLt).2
            refine ha_diff ⟨(i1.val + 1) % g, Nat.mod_lt _ hgpos⟩ ⟨(i2.val + 1) % g, Nat.mod_lt _ hgpos⟩ ?_
            dsimp only; rw [hsh]; exact e1

  have hR_miss : ∀ r, ¬ ClosedN G onC r → ∃ c : Fin 3, ∀ x, ClosedN G onC x → G.adj r x → c ≠ colNC x := by
    intro r hrR
    let P (p : Fin g) : Prop := ∃ x, G.adj r x ∧ G.adj x (C.v p)
    have hP_span : ∀ a b : Fin g, P a → P b →
        cycDist g a.val b.val = 0 ∨ cycDist g a.val b.val = 2 ∨ cycDist g a.val b.val = 4 ∨
        cycDist g a.val b.val = g - 4 ∨ cycDist g a.val b.val = g - 2 := by
      intro a b ⟨x1, hr1, hx1⟩ ⟨x2, hr2, hx2⟩
      exact (two_hop_anchors_cycDist hg7 C hr1 hr2 hx1 hx2).2 hg9
    obtain ⟨j, hj⟩ := window_exists_ge9 hg9 C.g_odd P hP_span
    have ⟨hm1, hm2, hm3⟩ := missWord_valid k j.val j.isLt
    refine ⟨missWord k j.val, fun x hxNC hrx => ?_⟩
    have hx_noC : ¬ onC x := fun h => hrR (Or.inr ⟨x, h, G.symm hrx⟩)
    have hxX : inX x := by
      refine ⟨hx_noC, ?_⟩
      rcases hxNC with h1 | ⟨y, ⟨i, rfl⟩, hy⟩
      · exact absurd h1 hx_noC
      · exact ⟨i, G.symm hy⟩
    have hjlt := j.isLt
    rcases hX_class x hxX with ⟨m, hm⟩ | ⟨i, hi⟩
    · rw [hcol_D x m hm]
      have p1 := hj ⟨(m.val + g - 1) % g, Nat.mod_lt _ hgpos⟩ ⟨x, hrx, hm.2.1⟩
      have p2 := hj ⟨(m.val + 1) % g, Nat.mod_lt _ hgpos⟩ ⟨x, hrx, hm.2.2⟩
      dsimp only at p1 p2
      rcases window_doubleton_mid hg9 hjlt m.isLt p1 p2 with heq | heq
      · have heq' : m.val = (j.val + 2 * k + 8) % (2 * k + 9) := by
          rw [heq]; show (j.val + (2 * k + 9) - 1) % (2 * k + 9) = _; rw [show j.val + (2 * k + 9) - 1 = j.val + 2 * k + 8 by omega]
        rw [heq']; exact hm1
      · rw [heq]; exact hm2
    · rw [hcol_S x i hi]
      have pi := hj i ⟨x, hrx, hi.2.1⟩
      have hilt := i.isLt
      rcases pi with hL | hM | hR'
      · have h1 := (window_single_shift hg9 hjlt hilt).1 hL
        have h1' : (i.val + 1) % g = (j.val + 2 * k + 8) % (2 * k + 9) := by
          rw [h1]; show (j.val + (2 * k + 9) - 1) % (2 * k + 9) = _; rw [show j.val + (2 * k + 9) - 1 = j.val + 2 * k + 8 by omega]
        rw [h1']; exact hm1
      · rw [hM]; exact hm2
      · rw [(window_single_shift hg9 hjlt hilt).2 hR']; exact hm3

  let emb3 (c : Fin 3) : Fin 4 := ⟨c.val, by omega⟩
  have hemb3_inj : ∀ a b : Fin 3, emb3 a = emb3 b → a = b := fun a b h =>
    Fin.ext (congrArg (Fin.val : Fin 4 → Nat) h)
  have hemb3_ne3 : ∀ a : Fin 3, emb3 a ≠ ⟨3, by decide⟩ := fun a h => by
    have hv := congrArg Fin.val h; dsimp only [emb3] at hv; have := a.isLt; omega

  let fullCol (x : V) : Fin 4 :=
    if hx : ClosedN G onC x then emb3 (colNC x)
    else if cR x = true then emb3 (hR_miss x hx).choose
    else ⟨3, by decide⟩

  refine ⟨fullCol, fun u w huw => ?_⟩
  by_cases hu : ClosedN G onC u
  · by_cases hw : ClosedN G onC w
    · simp only [fullCol, hu, hw, dite_true]
      intro h; exact hcolNC_valid u w hu hw huw (hemb3_inj _ _ h)
    · simp only [fullCol, hu, dite_true, hw, dite_false]
      split
      · intro h
        exact (hR_miss w hw).choose_spec u hu (G.symm huw) (hemb3_inj _ _ h).symm
      · exact hemb3_ne3 _
  · by_cases hw : ClosedN G onC w
    · simp only [fullCol, hu, dite_false, hw, dite_true]
      split
      · intro h
        exact (hR_miss u hu).choose_spec w hw huw (hemb3_inj _ _ h)
      · exact (hemb3_ne3 _).symm
    · have hneR := hcR u w hu hw huw
      simp only [fullCol, hu, hw, dite_false]
      cases hcu : cR u <;> cases hcw : cR w
      · rw [hcu, hcw] at hneR; exact absurd rfl hneR
      · simp; exact (hemb3_ne3 _).symm
      · simp; exact hemb3_ne3 _
      · rw [hcu, hcw] at hneR; exact absurd rfl hneR

end CaseGe9

section UnifiedAndCorollaries

/-- **Unified Main Theorem (Exact Sharp Bound `chi*(F_g) = 4`, `d_g(3,3) = 5` for All Odd `g >= 7`)**:
    Every graph `G` of odd girth `g >= 7` containing a shortest odd cycle `C` whose
    anti-neighborhood `V \ N[C]` is bipartite is 4-colorable (`chi(G) <= 4`). -/
theorem odd_girth_ge7_four_colorable {V : Type u} (G : Graph V) {g : Nat} (hg : 7 ≤ g)
    (C : ShortestOddCycle G g)
    (hR : BipartiteOn G (fun x => ¬ ClosedN G (fun y => ∃ i : Fin g, y = C.v i) x)) :
    Colorable G 4 := by
  by_cases hg7 : g = 7
  · subst hg7; exact odd_girth_7_four_colorable G C hR
  · have hodd := C.g_odd
    obtain ⟨k, rfl⟩ : ∃ k, g = 2 * k + 9 := ⟨(g - 9) / 2, by omega⟩
    exact odd_girth_ge9_four_colorable G k C hR

/-- **Unified Main Theorem (Including Bipartite Graphs)**:
    Every graph `G` that is either bipartite or has a shortest odd cycle `C` of odd length `g >= 7`
    with bipartite anti-neighborhood `V \ N[C]` is 4-colorable. -/
theorem odd_girth_ge7_or_bipartite_four_colorable {V : Type u} (G : Graph V)
    (h : BipartiteOn G (fun _ => True) ∨
         ∃ g, 7 ≤ g ∧ ∃ C : ShortestOddCycle G g,
           BipartiteOn G (fun x => ¬ ClosedN G (fun y => ∃ i : Fin g, y = C.v i) x)) :
    Colorable G 4 := by
  rcases h with ⟨c, hc⟩ | ⟨g, hg, C, hR⟩
  · refine ⟨fun x => if c x then ⟨0, by decide⟩ else ⟨1, by decide⟩, fun u w huw => ?_⟩
    have hne := hc u w trivial trivial huw
    cases h1 : c u <;> cases h2 : c w <;> simp_all
  · exact odd_girth_ge7_four_colorable G hg C hR

/-- Dropping one vertex's closed neighborhood `N[v]` in a triangle-free graph adds at most 1 color. -/
theorem colorable_succ_of_delete_closedN {V : Type u} (G : Graph V)
    (hTF : OddGirthAtLeast G 5) (v : V) {k : Nat} (hk : 1 ≤ k)
    (hsub : Colorable (G.induce (fun x => x ≠ v ∧ ¬ G.adj v x)) k) :
    Colorable G (k + 1) := by
  classical
  obtain ⟨f, hf⟩ := hsub
  let col (x : V) : Fin (k + 1) :=
    if hx : x = v then ⟨0, by omega⟩
    else if ha : G.adj v x then ⟨k, by omega⟩
    else ⟨(f ⟨x, hx, ha⟩).val, by have := (f ⟨x, hx, ha⟩).isLt; omega⟩
  refine ⟨col, fun u w huw => ?_⟩
  by_cases hu : u = v
  · subst hu
    have hne : w ≠ u := fun e => G.loopless u (e ▸ huw)
    simp only [col, dite_true, hne, dite_false, huw]
    intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
  · by_cases hw : w = v
    · subst hw
      have hvu : G.adj w u := G.symm huw
      simp only [col, hu, dite_false, hvu, dite_true]
      intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
    · by_cases hau : G.adj v u
      · by_cases haw : G.adj v w
        · exact False.elim (triangleFree_of_oddGirthAtLeast (by decide) hTF hau huw (G.symm haw))
        · simp only [col, hu, hw, haw, dite_false, hau, dite_true]
          intro h; have hv := congrArg Fin.val h; dsimp only at hv; have := (f ⟨w, hw, haw⟩).isLt; omega
      · by_cases haw : G.adj v w
        · simp only [col, hu, hau, hw, dite_false, haw, dite_true]
          intro h; have hv := congrArg Fin.val h; dsimp only at hv; have := (f ⟨u, hu, hau⟩).isLt; omega
        · simp only [col, hu, hau, hw, haw, dite_false]
          intro h
          have hv : (f ⟨u, hu, hau⟩).val = (f ⟨w, hw, haw⟩).val := congrArg (Fin.val : Fin (k + 1) → Nat) h
          exact hf ⟨u, hu, hau⟩ ⟨w, hw, haw⟩ huw (Fin.ext hv)

/-- **Corollary 1a (Single-Vertex `C5`-Domination)**:
    If `G` is triangle-free and `G - N[v]` is 4-colorable, then `G` is 5-colorable. -/
theorem one_vertex_C5_domination_five_colorable {V : Type u} (G : Graph V)
    (hTF : OddGirthAtLeast G 5) (v : V)
    (h4 : Colorable (G.induce (fun x => x ≠ v ∧ ¬ G.adj v x)) 4) :
    Colorable G 5 :=
  colorable_succ_of_delete_closedN G hTF v (by decide) h4

/-- **Corollary 1b (Two-Vertex `C5`-Domination -> `d(3,3) <= 7`)**:
    If `G` is triangle-free and `G - N[{u, v}]` is 4-colorable, then `G` is 6-colorable. -/
theorem two_vertex_C5_domination_six_colorable {V : Type u} (G : Graph V)
    (hTF : OddGirthAtLeast G 5) (u v : V)
    (h4 : Colorable (G.induce (fun x => (x ≠ u ∧ ¬ G.adj u x) ∧ (x ≠ v ∧ ¬ G.adj v x))) 4) :
    Colorable G 6 := by
  classical
  let P_u (x : V) : Prop := x ≠ u ∧ ¬ G.adj u x
  have h5 : Colorable (G.induce P_u) 5 := by
    by_cases hv : P_u v
    · have hTF_u : OddGirthAtLeast (G.induce P_u) 5 := by
        intro a L hodd hlt hw
        have mapW : ∀ {p q : {x // P_u x}} {n : Nat}, Walk (G.induce P_u) p q n → Walk G p.val q.val n := by
          intro p q n w; induction w with
          | nil x => exact Walk.nil x.val
          | cons h _ ih => exact Walk.cons h ih
        exact hTF a.val L hodd hlt (mapW hw)
      refine colorable_succ_of_delete_closedN (G.induce P_u) hTF_u ⟨v, hv⟩ (by decide) ?_
      obtain ⟨f, hf⟩ := h4
      refine ⟨fun z => f ⟨z.val.val, z.val.property, fun e => z.property.1 (Subtype.ext e), z.property.2⟩, ?_⟩
      intro a b hab
      exact hf _ _ hab
    · obtain ⟨f, hf⟩ := h4
      let col (x : {y // P_u y}) : Fin 5 :=
        if hx : x.val = v then ⟨0, by decide⟩
        else if ha : G.adj v x.val then ⟨4, by decide⟩
        else ⟨(f ⟨x.val, x.property, hx, ha⟩).val, by have := (f ⟨x.val, x.property, hx, ha⟩).isLt; omega⟩
      refine ⟨col, fun a b hab => ?_⟩
      have hav_ne : a.val ≠ v := fun e => hv (e ▸ a.property)
      have hbv_ne : b.val ≠ v := fun e => hv (e ▸ b.property)
      by_cases ha : G.adj v a.val
      · by_cases hb : G.adj v b.val
        · exact False.elim (triangleFree_of_oddGirthAtLeast (by decide) hTF ha hab (G.symm hb))
        · simp only [col, hav_ne, hbv_ne, hb, dite_false, ha, dite_true]
          intro h; have hv' := congrArg Fin.val h; dsimp only at hv'; have := (f ⟨b.val, b.property, hbv_ne, hb⟩).isLt; omega
      · by_cases hb : G.adj v b.val
        · simp only [col, hav_ne, ha, hbv_ne, dite_false, hb, dite_true]
          intro h; have hv' := congrArg Fin.val h; dsimp only at hv'; have := (f ⟨a.val, a.property, hav_ne, ha⟩).isLt; omega
        · simp only [col, hav_ne, ha, hbv_ne, hb, dite_false]
          intro h
          have hv' : (f ⟨a.val, a.property, hav_ne, ha⟩).val = (f ⟨b.val, b.property, hbv_ne, hb⟩).val :=
            congrArg (Fin.val : Fin 5 → Nat) h
          exact hf ⟨a.val, a.property, hav_ne, ha⟩ ⟨b.val, b.property, hbv_ne, hb⟩ hab (Fin.ext hv')
  exact colorable_succ_of_delete_closedN G hTF u (by decide) h5

/-- Helper for Proposition 1: coloring any subset `P` of a triangle-free graph `G`
    using `|T| + 2` colors whenever `P \ N[T]` is bipartite. -/
theorem colorable_on_of_domination {V : Type u} (G : Graph V)
    (hTF : OddGirthAtLeast G 5) :
    ∀ (T : List V) (P : V → Prop),
      BipartiteOn G (fun x => P x ∧ ∀ t ∈ T, x ≠ t ∧ ¬ G.adj t x) →
      ∃ f : V → Fin (T.length + 2), ∀ u w, P u → P w → G.adj u w → f u ≠ f w
  | [], P, hbip => by
    obtain ⟨c, hc⟩ := hbip
    refine ⟨fun x => if c x then ⟨0, by simp⟩ else ⟨1, by simp⟩, fun u w hu hw huw => ?_⟩
    have hne := hc u w ⟨hu, fun _ h => nomatch h⟩ ⟨hw, fun _ h => nomatch h⟩ huw
    cases h1 : c u <;> cases h2 : c w <;> simp_all
  | t :: ts, P, hbip => by
    classical
    let P' (x : V) : Prop := P x ∧ x ≠ t ∧ ¬ G.adj t x
    have hbip' : BipartiteOn G (fun x => P' x ∧ ∀ s ∈ ts, x ≠ s ∧ ¬ G.adj s x) := by
      obtain ⟨c, hc⟩ := hbip
      refine ⟨c, fun u w hu hw huw => hc u w ?_ ?_ huw⟩
      · refine ⟨hu.1.1, fun s hs => ?_⟩
        rcases List.mem_cons.mp hs with rfl | hmem
        · exact hu.1.2
        · exact hu.2 s hmem
      · refine ⟨hw.1.1, fun s hs => ?_⟩
        rcases List.mem_cons.mp hs with rfl | hmem
        · exact hw.1.2
        · exact hw.2 s hmem
    obtain ⟨f, hf⟩ := colorable_on_of_domination G hTF ts P' hbip'
    let col (x : V) : Fin (ts.length + 1 + 2) :=
      if x = t then ⟨0, by omega⟩
      else if G.adj t x then ⟨ts.length + 2, by omega⟩
      else ⟨(f x).val, by have := (f x).isLt; omega⟩
    refine ⟨col, fun u w hu hw huw => ?_⟩
    by_cases hut : u = t
    · subst hut
      have hwt : w ≠ u := fun e => G.loopless u (e ▸ huw)
      simp only [col, ite_true, hwt, ite_false, huw]
      intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
    · by_cases hwt : w = t
      · subst hwt
        have hwu : G.adj w u := G.symm huw
        simp only [col, hut, ite_false, hwu, ite_true]
        intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
      · by_cases hau : G.adj t u
        · by_cases haw : G.adj t w
          · exact False.elim (triangleFree_of_oddGirthAtLeast (by decide) hTF hau huw (G.symm haw))
          · simp only [col, hut, hwt, haw, ite_false, hau, ite_true]
            intro h; have hv := congrArg Fin.val h; dsimp only at hv; have := (f w).isLt; omega
        · by_cases haw : G.adj t w
          · simp only [col, hut, hau, hwt, ite_false, haw, ite_true]
            intro h; have hv := congrArg Fin.val h; dsimp only at hv; have := (f u).isLt; omega
          · simp only [col, hut, hau, hwt, haw, ite_false]
            intro h
            have hv : (f u).val = (f w).val := congrArg (Fin.val : Fin (ts.length + 1 + 2) → Nat) h
            exact hf u w ⟨hu, hut, hau⟩ ⟨hw, hwt, haw⟩ huw (Fin.ext hv)

/-- **Proposition 1 (`domination_chromatic_bound`)**:
    In any triangle-free graph `G`, if a list `T` of `k` vertices leaves `G - N[T]` bipartite,
    then `G` is `(k + 2)`-colorable. -/
theorem domination_chromatic_bound {V : Type u} (G : Graph V)
    (hTF : OddGirthAtLeast G 5) (T : List V)
    (hbip : BipartiteOn G (fun x => ∀ t ∈ T, x ≠ t ∧ ¬ G.adj t x)) :
    Colorable G (T.length + 2) := by
  have hbip' : BipartiteOn G (fun x => True ∧ ∀ t ∈ T, x ≠ t ∧ ¬ G.adj t x) := by
    obtain ⟨c, hc⟩ := hbip
    exact ⟨c, fun u w hu hw huw => hc u w hu.2 hw.2 huw⟩
  obtain ⟨f, hf⟩ := colorable_on_of_domination G hTF T (fun _ => True) hbip'
  exact ⟨f, fun u w huw => hf u w trivial trivial huw⟩

/-- **Corollary 1a (Full Composed Chain)**: If `G` is triangle-free and `G - N[v]`
    contains a shortest odd cycle `C` of odd length `g >= 7` with bipartite anti-neighborhood,
    then `G` is 5-colorable. -/
theorem one_vertex_C5_domination_oddGirth7 {V : Type u} (G : Graph V)
    (hTF : OddGirthAtLeast G 5) (v : V) {g : Nat} (hg : 7 ≤ g)
    (C : ShortestOddCycle (G.induce (fun x => x ≠ v ∧ ¬ G.adj v x)) g)
    (hR : BipartiteOn (G.induce (fun x => x ≠ v ∧ ¬ G.adj v x))
            (fun x => ¬ ClosedN (G.induce (fun y => y ≠ v ∧ ¬ G.adj v y))
                        (fun y => ∃ i : Fin g, y = C.v i) x)) :
    Colorable G 5 :=
  one_vertex_C5_domination_five_colorable G hTF v (odd_girth_ge7_four_colorable _ hg C hR)

/-- **Corollary 1b (Full Composed Chain -> `d(3,3) <= 7` for `gamma_{C5} <= 2`)**:
    If `G` is triangle-free and `G - N[{u, v}]` contains a shortest odd cycle `C` of odd length
    `g >= 7` with bipartite anti-neighborhood, then `G` is 6-colorable. -/
theorem two_vertex_C5_domination_oddGirth7 {V : Type u} (G : Graph V)
    (hTF : OddGirthAtLeast G 5) (u v : V) {g : Nat} (hg : 7 ≤ g)
    (C : ShortestOddCycle (G.induce (fun x => (x ≠ u ∧ ¬ G.adj u x) ∧ (x ≠ v ∧ ¬ G.adj v x))) g)
    (hR : BipartiteOn (G.induce (fun x => (x ≠ u ∧ ¬ G.adj u x) ∧ (x ≠ v ∧ ¬ G.adj v x)))
            (fun x => ¬ ClosedN (G.induce (fun y => (y ≠ u ∧ ¬ G.adj u y) ∧ (y ≠ v ∧ ¬ G.adj v y)))
                        (fun y => ∃ i : Fin g, y = C.v i) x)) :
    Colorable G 6 :=
  two_vertex_C5_domination_six_colorable G hTF u v (odd_girth_ge7_four_colorable _ hg C hR)

/-- **Corollary 1a (Complete Single-Vertex `C5`-Domination, Bipartite or Odd Girth >= 7)**:
    If `G` is triangle-free and `G - N[v]` is either bipartite or has a shortest odd cycle `C`
    of length `g >= 7` with bipartite anti-neighborhood, then `G` is 5-colorable. -/
theorem one_vertex_C5_domination_complete {V : Type u} (G : Graph V)
    (hTF : OddGirthAtLeast G 5) (v : V)
    (h : BipartiteOn (G.induce (fun x => x ≠ v ∧ ¬ G.adj v x)) (fun _ => True) ∨
         ∃ g, 7 ≤ g ∧ ∃ C : ShortestOddCycle (G.induce (fun x => x ≠ v ∧ ¬ G.adj v x)) g,
           BipartiteOn (G.induce (fun x => x ≠ v ∧ ¬ G.adj v x))
             (fun x => ¬ ClosedN (G.induce (fun y => y ≠ v ∧ ¬ G.adj v y))
                         (fun y => ∃ i : Fin g, y = C.v i) x)) :
    Colorable G 5 :=
  one_vertex_C5_domination_five_colorable G hTF v (odd_girth_ge7_or_bipartite_four_colorable _ h)

/-- **Corollary 1b (Complete Two-Vertex `C5`-Domination, Bipartite or Odd Girth >= 7)**:
    If `G` is triangle-free and `G - N[{u, v}]` is either bipartite or has a shortest odd cycle `C`
    of length `g >= 7` with bipartite anti-neighborhood, then `G` is 6-colorable. -/
theorem two_vertex_C5_domination_complete {V : Type u} (G : Graph V)
    (hTF : OddGirthAtLeast G 5) (u v : V)
    (h : BipartiteOn (G.induce (fun x => (x ≠ u ∧ ¬ G.adj u x) ∧ (x ≠ v ∧ ¬ G.adj v x))) (fun _ => True) ∨
         ∃ g, 7 ≤ g ∧ ∃ C : ShortestOddCycle (G.induce (fun x => (x ≠ u ∧ ¬ G.adj u x) ∧ (x ≠ v ∧ ¬ G.adj v x))) g,
           BipartiteOn (G.induce (fun x => (x ≠ u ∧ ¬ G.adj u x) ∧ (x ≠ v ∧ ¬ G.adj v x)))
             (fun x => ¬ ClosedN (G.induce (fun y => (y ≠ u ∧ ¬ G.adj u y) ∧ (y ≠ v ∧ ¬ G.adj v y)))
                         (fun y => ∃ i : Fin g, y = C.v i) x)) :
    Colorable G 6 :=
  two_vertex_C5_domination_six_colorable G hTF u v (odd_girth_ge7_or_bipartite_four_colorable _ h)

end UnifiedAndCorollaries

section BFSLayerStructure

/-- BFS Layer 2 from root `v`: vertices at exact distance 2 from `v`. -/
def Layer2 {V : Type u} (G : Graph V) (v x : V) : Prop :=
  x ≠ v ∧ ¬ G.adj v x ∧ ∃ y, G.adj v y ∧ G.adj y x

/-- BFS Layer 3 from root `v`: vertices at exact distance 3 from `v`. -/
def Layer3 {V : Type u} (G : Graph V) (v x : V) : Prop :=
  x ≠ v ∧ ¬ G.adj v x ∧ ¬ Layer2 G v x ∧ ∃ y, Layer2 G v y ∧ G.adj y x

/-- BFS Layers `>= 4` from root `v`: vertices at distance at least 4 from `v`. -/
def LayerGe4 {V : Type u} (G : Graph V) (v x : V) : Prop :=
  x ≠ v ∧ ¬ G.adj v x ∧ ¬ Layer2 G v x ∧ ¬ Layer3 G v x

/-- **BFS-Layer Theorem (Part A — Layer `>= 4` Bipartiteness)**:
    In a triangle-free graph `G`, if `L_2(v)` contains an edge `x -- y` whose induced 5-cycle
    `C = (v, a, x, y, b)` has bipartite anti-neighborhood `V \ N[C]`, then `L_{>= 4}(v)` is bipartite. -/
theorem bfs_layer_four_bipartite {V : Type u} (G : Graph V) (v x y a b : V)
    (hva : G.adj v a) (_hax : G.adj a x) (_hxy : G.adj x y) (_hyb : G.adj y b) (hbv : G.adj b v)
    (hx2 : Layer2 G v x) (hy2 : Layer2 G v y)
    (hF : BipartiteOn G (fun z => ¬ ClosedN G (fun w => w = v ∨ w = a ∨ w = x ∨ w = y ∨ w = b) z)) :
    BipartiteOn G (LayerGe4 G v) := by
  let inC (w : V) : Prop := w = v ∨ w = a ∨ w = x ∨ w = y ∨ w = b
  have hsub : ∀ z, LayerGe4 G v z → ¬ ClosedN G inC z := by
    intro z ⟨hzv, hz1, hz2, hz3⟩ hcl
    rcases hcl with hmem | ⟨w, hw, hwz⟩
    · rcases hmem with rfl | rfl | rfl | rfl | rfl
      · exact hzv rfl
      · exact hz1 hva
      · exact hz2 hx2
      · exact hz2 hy2
      · exact hz1 (G.symm hbv)
    · rcases hw with heq | heq | heq | heq | heq <;> rw [heq] at hwz
      · exact hz1 hwz
      · exact hz2 ⟨hzv, hz1, a, hva, hwz⟩
      · exact hz3 ⟨hzv, hz1, hz2, x, hx2, hwz⟩
      · exact hz3 ⟨hzv, hz1, hz2, y, hy2, hwz⟩
      · exact hz2 ⟨hzv, hz1, b, G.symm hbv, hwz⟩
  obtain ⟨c, hc⟩ := hF
  exact ⟨c, fun u w hu hw huw => hc u w (hsub u hu) (hsub w hw) huw⟩

/-- **BFS-Layer Theorem (Part B — Layer 3 Odd-Cycle Vertex-Cover Law)**:
    In a triangle-free graph `G`, if `x -- y` is ANY edge in `L_2(v)` (witnessed by `a, b ∈ L_1(v)`),
    and `O ⊆ L_3(v)` is ANY vertex set not anticomplete to the 5-cycle `C = (v, a, x, y, b)`
    (e.g., any odd cycle `O ⊆ L_3(v)` when `G ∈ F`), then `O` has a neighbor in `{x, y}`.
    Equivalently, `N(O) ∩ L_2(v)` is a vertex cover of `L_2(v)`. -/
theorem bfs_layer_three_vertex_cover {V : Type u} (G : Graph V) (v x y a b : V)
    (hva : G.adj v a) (_hax : G.adj a x) (_hxy : G.adj x y) (_hyb : G.adj y b) (hbv : G.adj b v)
    (hx2 : Layer2 G v x) (hy2 : Layer2 G v y)
    (O : V → Prop) (hO3 : ∀ z, O z → Layer3 G v z)
    (hHit : ∃ z, O z ∧ ClosedN G (fun w => w = v ∨ w = a ∨ w = x ∨ w = y ∨ w = b) z) :
    ∃ z, O z ∧ (G.adj z x ∨ G.adj z y) := by
  obtain ⟨z, hzO, hcl⟩ := hHit
  obtain ⟨hzv, hz1, hz2, _⟩ := hO3 z hzO
  rcases hcl with hmem | ⟨w, hw, hwz⟩
  · rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hzv
    · exact absurd hva hz1
    · exact absurd hx2 hz2
    · exact absurd hy2 hz2
    · exact absurd (G.symm hbv) hz1
  · rcases hw with heq | heq | heq | heq | heq <;> rw [heq] at hwz
    · exact absurd hwz hz1
    · exact absurd ⟨hzv, hz1, a, hva, hwz⟩ hz2
    · exact ⟨z, hzO, Or.inl (G.symm hwz)⟩
    · exact ⟨z, hzO, Or.inr (G.symm hwz)⟩
    · exact absurd ⟨hzv, hz1, b, G.symm hbv, hwz⟩ hz2

/-- **BFS-Layer Theorem (Part C — Exact Layer-Sum Chromatic Bound)**:
    In any triangle-free graph `G`, if `L_{>= 4}(v)` is bipartite, `G[L_2(v)]` is `k2`-colorable,
    and `G[L_3(v)]` is `k3`-colorable (including `k2 = 0` or `k3 = 0` for empty layers),
    then `G` is `(max 2 k2 + max 1 k3)`-colorable. -/
theorem bfs_layer_chromatic_bound {V : Type u} (G : Graph V) (hTF : OddGirthAtLeast G 5)
    (v : V) {k2 k3 : Nat}
    (h2 : Colorable (G.induce (Layer2 G v)) k2)
    (h3 : Colorable (G.induce (Layer3 G v)) k3)
    (h4 : BipartiteOn G (LayerGe4 G v)) :
    Colorable G (max 2 k2 + max 1 k3) := by
  classical
  let A := max 2 k2
  let B := max 1 k3
  have hA2 : 2 ≤ A := Nat.le_max_left 2 k2
  have hAk2 : k2 ≤ A := Nat.le_max_right 2 k2
  have hB1 : 1 ≤ B := Nat.le_max_left 1 k3
  have hBk3 : k3 ≤ B := Nat.le_max_right 1 k3
  obtain ⟨f2, hf2⟩ := h2
  obtain ⟨f3, hf3⟩ := h3
  obtain ⟨c4, hc4⟩ := h4
  let col (x : V) : Fin (A + B) :=
    if x = v then ⟨0, by omega⟩
    else if G.adj v x then ⟨A, by omega⟩
    else if hx2 : Layer2 G v x then ⟨(f2 ⟨x, hx2⟩).val, by have := (f2 ⟨x, hx2⟩).isLt; omega⟩
    else if hx3 : Layer3 G v x then ⟨A + (f3 ⟨x, hx3⟩).val, by have := (f3 ⟨x, hx3⟩).isLt; omega⟩
    else if c4 x then ⟨0, by omega⟩ else ⟨1, by omega⟩
  refine ⟨col, fun u w huw => ?_⟩
  by_cases huv : u = v
  · subst huv
    have hwv : w ≠ u := fun e => G.loopless u (e ▸ huw)
    simp only [col, ite_true, hwv, ite_false, huw]
    intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
  · by_cases hwv : w = v
    · subst hwv
      have hwu : G.adj w u := G.symm huw
      simp only [col, huv, ite_false, hwu, ite_true]
      intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
    · by_cases hu1 : G.adj v u
      · by_cases hw1 : G.adj v w
        · exact False.elim (triangleFree_of_oddGirthAtLeast (by decide) hTF hu1 huw (G.symm hw1))
        · have hw2 : Layer2 G v w := ⟨hwv, hw1, u, hu1, huw⟩
          simp only [col, huv, hwv, hw1, ite_false, hu1, ite_true, hw2, dite_true]
          intro h; have hv := congrArg Fin.val h; dsimp only at hv; have := (f2 ⟨w, hw2⟩).isLt; omega
      · by_cases hw1 : G.adj v w
        · have hu2 : Layer2 G v u := ⟨huv, hu1, w, hw1, G.symm huw⟩
          simp only [col, huv, hu1, hwv, ite_false, hu2, dite_true, hw1, ite_true]
          intro h; have hv := congrArg Fin.val h; dsimp only at hv; have := (f2 ⟨u, hu2⟩).isLt; omega
        · by_cases hu2 : Layer2 G v u
          · by_cases hw2 : Layer2 G v w
            · simp only [col, huv, hu1, hwv, hw1, ite_false, hu2, hw2, dite_true]
              intro h; have hv : (f2 ⟨u, hu2⟩).val = (f2 ⟨w, hw2⟩).val := congrArg (Fin.val : Fin (A + B) → Nat) h
              exact hf2 ⟨u, hu2⟩ ⟨w, hw2⟩ huw (Fin.ext hv)
            · have hw3 : Layer3 G v w := ⟨hwv, hw1, hw2, u, hu2, huw⟩
              simp only [col, huv, hu1, hwv, hw1, ite_false, hw2, dite_false, hu2, hw3, dite_true]
              intro h; have hv := congrArg Fin.val h; dsimp only at hv; have := (f2 ⟨u, hu2⟩).isLt; omega
          · by_cases hw2 : Layer2 G v w
            · have hu3 : Layer3 G v u := ⟨huv, hu1, hu2, w, hw2, G.symm huw⟩
              simp only [col, huv, hu1, hwv, hw1, ite_false, hu2, dite_false, hu3, hw2, dite_true]
              intro h; have hv := congrArg Fin.val h; dsimp only at hv; have := (f2 ⟨w, hw2⟩).isLt; omega
            · by_cases hu3 : Layer3 G v u
              · by_cases hw3 : Layer3 G v w
                · simp only [col, huv, hu1, hwv, hw1, ite_false, hu2, hw2, dite_false, hu3, hw3, dite_true]
                  intro h; have hv := congrArg Fin.val h; dsimp only at hv
                  exact hf3 ⟨u, hu3⟩ ⟨w, hw3⟩ huw (Fin.ext (by omega))
                · simp only [col, huv, hu1, hwv, hw1, ite_false, hu2, hw2, hw3, dite_false, hu3, dite_true]
                  cases c4 w <;> simp <;> omega
              · by_cases hw3 : Layer3 G v w
                · simp only [col, huv, hu1, hwv, hw1, ite_false, hu2, hu3, hw2, dite_false, hw3, dite_true]
                  cases c4 u <;> simp <;> omega
                · have hne4 := hc4 u w ⟨huv, hu1, hu2, hu3⟩ ⟨hwv, hw1, hw2, hw3⟩ huw
                  simp only [col, huv, hu1, hwv, hw1, ite_false, hu2, hu3, hw2, hw3, dite_false]
                  cases hcu : c4 u <;> cases hcw : c4 w
                  · rw [hcu, hcw] at hne4; exact absurd rfl hne4
                  · simp
                  · simp
                  · rw [hcu, hcw] at hne4; exact absurd rfl hne4

end BFSLayerStructure

section SharpnessM3C7

/-- Boolean adjacency of the 22-vertex generalized Mycielskian `M_3(C_7)`:
    - `0..6`   : base cycle `C_7` (`L_0`)
    - `7..13`  : first shadow layer `L_1` (`7+i` adj to `(i±1) mod 7`)
    - `14..20` : second shadow layer `L_2` (`14+i` adj to `7 + (i±1) mod 7`)
    - `21`     : apex vertex (adj to all `14..20`) -/
def adjM3C7b (u v : Fin 22) : Bool :=
  let a := u.val
  let b := v.val
  if a < 7 && b < 7 then
    (a + 1) % 7 == b || (b + 1) % 7 == a
  else if a < 7 && 7 ≤ b && b < 14 then
    let j := b - 7
    (j + 1) % 7 == a || (j + 6) % 7 == a
  else if 7 ≤ a && a < 14 && b < 7 then
    let i := a - 7
    (i + 1) % 7 == b || (i + 6) % 7 == b
  else if 7 ≤ a && a < 14 && 14 ≤ b && b < 21 then
    let i := a - 7; let j := b - 14
    (i + 1) % 7 == j || (i + 6) % 7 == j
  else if 14 ≤ a && a < 21 && 7 ≤ b && b < 14 then
    let i := a - 14; let j := b - 7
    (i + 1) % 7 == j || (i + 6) % 7 == j
  else if a == 21 && 14 ≤ b && b < 21 then true
  else if 14 ≤ a && a < 21 && b == 21 then true
  else false

theorem adjM3C7b_symm : ∀ u v : Fin 22, adjM3C7b u v = adjM3C7b v u := by decide
theorem adjM3C7b_loopless : ∀ u : Fin 22, adjM3C7b u u = false := by decide

/-- The generalized Mycielskian `M_3(C_7)` as a `Graph (Fin 22)`. -/
def M3C7 : Graph (Fin 22) where
  adj u v := adjM3C7b u v = true
  symm h := by rw [adjM3C7b_symm]; exact h
  loopless u h := by rw [adjM3C7b_loopless] at h; exact Bool.noConfusion h

/-- Exact boolean `k`-step walk reachability in `M_3(C_7)` (for small `k <= 5`). -/
def reachM3C7 : Nat → Fin 22 → Fin 22 → Bool
  | 0, u, v => u == v
  | k + 1, u, v => (List.finRange 22).any fun w => adjM3C7b u w && reachM3C7 k w v

theorem walk_implies_reachM3C7 : ∀ {k : Nat} {u v : Fin 22},
    Walk M3C7 u v k → reachM3C7 k u v = true
  | 0, u, _, Walk.nil _ => by simp [reachM3C7]
  | k + 1, u, v, @Walk.cons _ _ _ w _ _ h hw => by
    simp only [reachM3C7, List.any_eq_true]
    have h' : adjM3C7b u w = true := h
    exact ⟨w, List.mem_finRange w, by simp [h', walk_implies_reachM3C7 hw]⟩

theorem M3C7_no_1_3_5_closed_walks :
    (∀ u : Fin 22, reachM3C7 1 u u = false) ∧
    (∀ u : Fin 22, reachM3C7 3 u u = false) ∧
    (∀ u : Fin 22, reachM3C7 5 u u = false) := by decide

/-- **Sharpness Witness Part 1**: `M_3(C_7)` has odd girth at least 7. -/
theorem M3C7_odd_girth_7 : OddGirthAtLeast M3C7 7 := by
  intro u L hodd hlt hw
  have hcases : L = 1 ∨ L = 3 ∨ L = 5 := by omega
  have hr := walk_implies_reachM3C7 hw
  rcases hcases with rfl | rfl | rfl
  · rw [M3C7_no_1_3_5_closed_walks.1 u] at hr; exact Bool.noConfusion hr
  · rw [M3C7_no_1_3_5_closed_walks.2.1 u] at hr; exact Bool.noConfusion hr
  · rw [M3C7_no_1_3_5_closed_walks.2.2 u] at hr; exact Bool.noConfusion hr

theorem M3C7_baseC7_adj_next :
    ∀ i : Fin 7, adjM3C7b ⟨i.val, by omega⟩ ⟨(i.val + 1) % 7, by omega⟩ = true := by decide

/-- The base 7-cycle `0..6` is a shortest odd cycle of `M_3(C_7)`. -/
def M3C7_baseC7 : ShortestOddCycle M3C7 7 where
  g_odd := by decide
  g_pos := by decide
  oddGirth := M3C7_odd_girth_7
  v i := ⟨i.val, by omega⟩
  adj_next i := M3C7_baseC7_adj_next i

theorem M3C7_L1_adj_L0 :
    ∀ x : Fin 22, 7 ≤ x.val → x.val < 14 →
      adjM3C7b ⟨(x.val - 7 + 1) % 7, by omega⟩ x = true := by decide

theorem M3C7_star_bipartite :
    ∀ a b : Fin 22, 14 ≤ a.val → 14 ≤ b.val → adjM3C7b a b = true →
      decide (a.val = 21) ≠ decide (b.val = 21) := by decide

/-- **Sharpness Witness Part 2**: `M_3(C_7) - N[C_7]` is bipartite (a star `K_{1,7}`). -/
theorem M3C7_anti_C7_bipartite :
    BipartiteOn M3C7 (fun x => ¬ ClosedN M3C7 (fun y => ∃ i : Fin 7, y = M3C7_baseC7.v i) x) := by
  refine ⟨fun x => decide (x.val = 21), fun u w hu hw huw => ?_⟩
  have h14 : ∀ z : Fin 22, ¬ ClosedN M3C7 (fun y => ∃ i : Fin 7, y = M3C7_baseC7.v i) z → 14 ≤ z.val := by
    intro z hz
    exact Classical.byContradiction fun hlt => by
      have hlt' : z.val < 14 := by omega
      by_cases h7 : z.val < 7
      · exact hz (Or.inl ⟨⟨z.val, h7⟩, Fin.ext rfl⟩)
      · let i : Fin 7 := ⟨(z.val - 7 + 1) % 7, Nat.mod_lt _ (by decide)⟩
        have hadj : M3C7.adj (M3C7_baseC7.v i) z := M3C7_L1_adj_L0 z (by omega) hlt'
        exact hz (Or.inr ⟨M3C7_baseC7.v i, ⟨i, rfl⟩, hadj⟩)
  exact M3C7_star_bipartite u w (h14 u hu) (h14 w hw) huw

/-- **Sharpness Witness Part 3**: `M_3(C_7)` is 4-colorable (directly via our Main Theorem). -/
theorem M3C7_four_colorable : Colorable M3C7 4 :=
  odd_girth_7_four_colorable M3C7 M3C7_baseC7 M3C7_anti_C7_bipartite

/-- Walk contained entirely inside a vertex subset `S`. -/
inductive WalkIn {V : Type u} (G : Graph V) (S : V → Prop) : V → V → Nat → Prop
  | nil {u : V} : S u → WalkIn G S u u 0
  | cons {u w v : V} {n : Nat} : S u → G.adj u w → WalkIn G S w v n → WalkIn G S u v (n + 1)

theorem WalkIn.start_mem {V : Type u} {G : Graph V} {S : V → Prop} {u v : V} {n : Nat}
    (w : WalkIn G S u v n) : S u := by
  cases w with
  | nil h => exact h
  | cons h _ _ => exact h

theorem M3C7_non_L0_bipartite :
    ∀ x y : Fin 22, adjM3C7b x y = true → ¬ (x.val < 7 ∧ y.val < 7) →
      (if x.val < 7 ∨ (14 ≤ x.val ∧ x.val < 21) then 0 else 1) ≠
      (if y.val < 7 ∨ (14 ≤ y.val ∧ y.val < 21) then 0 else 1) := by decide

/-- In `M_3(C_7)`, any walk inside `S` using no `L_0`-edge preserves the parity of `(L_0 ∪ L_2)` vs `(L_1 ∪ {21})`. -/
theorem M3C7_walkIn_parity_no_L0 {S : Fin 22 → Prop}
    (hno : ¬ ∃ x y, S x ∧ S y ∧ x.val < 7 ∧ y.val < 7 ∧ M3C7.adj x y) :
    ∀ {u v : Fin 22} {n : Nat}, WalkIn M3C7 S u v n →
      let p (z : Fin 22) : Nat := if z.val < 7 ∨ (14 ≤ z.val ∧ z.val < 21) then 0 else 1
      (p u + n) % 2 = p v % 2
  | _, _, _, WalkIn.nil _ => by simp
  | _, _, _, WalkIn.cons ha hab hw => by
    have hih := M3C7_walkIn_parity_no_L0 hno hw
    have hb := hw.start_mem
    have hnotL0 : ¬ (_ ∧ _) := fun ⟨ha7, hb7⟩ => hno ⟨_, _, ha, hb, ha7, hb7, hab⟩
    have hf := M3C7_non_L0_bipartite _ _ hab hnotL0
    dsimp only at hih ⊢
    grind

theorem M3C7_no_apex_step_parity :
    ∀ (rr : Fin 7) (x y : Fin 22),
      adjM3C7b x y = true → x.val ≠ 21 → y.val ≠ 21 →
      x.val % 7 ≠ rr.val → y.val % 7 ≠ rr.val →
      ((x.val % 7 + 7 - rr.val) % 7 + 1) % 2 = ((y.val % 7 + 7 - rr.val) % 7) % 2 := by decide

/-- Any walk in `S ⊆ M_3(C_7) \ {apex}` avoiding residue `r (mod 7)` preserves path parity around `C_7 \ {r}`. -/
theorem M3C7_walkIn_no_apex_parity (r : Fin 7) {S : Fin 22 → Prop}
    (hna : ∀ z, S z → z.val ≠ 21) (hnr : ∀ z, S z → z.val % 7 ≠ r.val) :
    ∀ {u v : Fin 22} {n : Nat}, WalkIn M3C7 S u v n →
      ((u.val % 7 + 7 - r.val) % 7 + n) % 2 = ((v.val % 7 + 7 - r.val) % 7) % 2
  | _, _, _, WalkIn.nil _ => by simp
  | _, _, _, WalkIn.cons ha hab hw => by
    have hih := M3C7_walkIn_no_apex_parity r hna hnr hw
    have hb := hw.start_mem
    have hs := M3C7_no_apex_step_parity r _ _ hab (hna _ ha) (hna _ hb) (hnr _ ha) (hnr _ hb)
    omega

/-- Any walk in `S` visiting a residue `r` has an adjacent vertex `c'` in `S` (since `S` can be restricted
    to the actual walk vertices; even simpler: any closed odd walk in `S` contains a vertex `z ∈ S` of residue `r`
    that has a neighbor `z' ∈ S`!). -/
theorem M3C7_walkIn_hits_residue_with_nbr (r : Fin 7) {S : Fin 22 → Prop}
    (hna : ∀ z, S z → z.val ≠ 21) :
    ∀ {u v : Fin 22} {n : Nat}, WalkIn M3C7 S u v n →
      (¬ ∃ z z', S z ∧ S z' ∧ z.val % 7 = r.val ∧ M3C7.adj z z') →
      1 ≤ n →
      ((u.val % 7 + 7 - r.val) % 7 + n) % 2 = ((v.val % 7 + 7 - r.val) % 7) % 2
  | _, _, _, WalkIn.nil _, _, h1 => by omega
  | _, _, _, WalkIn.cons ha hab (WalkIn.nil hb), hno, _ => by
    have har : _ ≠ r.val := fun e => hno ⟨_, _, ha, hb, e, hab⟩
    have hbr : _ ≠ r.val := fun e => hno ⟨_, _, hb, ha, e, M3C7.symm hab⟩
    exact M3C7_no_apex_step_parity r _ _ hab (hna _ ha) (hna _ hb) har hbr
  | _, _, _, WalkIn.cons ha hab (WalkIn.cons hb hbc hw), hno, _ => by
    have hih := M3C7_walkIn_hits_residue_with_nbr r hna (WalkIn.cons hb hbc hw) hno (by omega)
    have har : _ ≠ r.val := fun e => hno ⟨_, _, ha, hb, e, hab⟩
    have hbr : _ ≠ r.val := fun e => hno ⟨_, _, hb, ha, e, M3C7.symm hab⟩
    have hs := M3C7_no_apex_step_parity r _ _ hab (hna _ ha) (hna _ hb) har hbr
    omega

theorem M3C7_fiber_close :
    ∀ (a b : Fin 7) (layer : Fin 3) (c' : Fin 22),
      adjM3C7b ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ = true →
      c'.val ≠ 21 →
      adjM3C7b ⟨7 * layer.val + b.val, by omega⟩ c' = true →
      (⟨b.val, by omega⟩ = (⟨7 * layer.val + b.val, by omega⟩ : Fin 22) ∨
       adjM3C7b ⟨a.val, by omega⟩ ⟨7 * layer.val + b.val, by omega⟩ = true ∨
       adjM3C7b ⟨b.val, by omega⟩ c' = true) := by decide

/-- **Sharpness Witness Part 4 (`M_3(C_7) ∈ F` — Full Universal Property)**:
    NO two vertex subsets `S1, S2` of `M_3(C_7)` each containing an odd closed walk can be anticomplete! -/
theorem M3C7_no_anticomplete_odd_walks {S1 S2 : Fin 22 → Prop}
    (hW1 : ∃ u1 L1, L1 % 2 = 1 ∧ WalkIn M3C7 S1 u1 u1 L1)
    (hW2 : ∃ u2 L2, L2 % 2 = 1 ∧ WalkIn M3C7 S2 u2 u2 L2) :
    ∃ a b, S1 a ∧ S2 b ∧ (a = b ∨ M3C7.adj a b) := by
  classical
  obtain ⟨u1, L1, h1, w1⟩ := hW1
  obtain ⟨u2, L2, h2, w2⟩ := hW2
  have hHelper : ∀ (A B : Fin 22 → Prop) (vA vB : Fin 22) (LA LB : Nat),
      LA % 2 = 1 → LB % 2 = 1 → WalkIn M3C7 A vA vA LA → WalkIn M3C7 B vB vB LB →
      ¬ B ⟨21, by decide⟩ →
      ∃ a b, A a ∧ B b ∧ (a = b ∨ M3C7.adj a b) := by
    intro A B vA vB LA LB hLA hLB wA wB hnoApex
    have hL0 : ∃ x y, A x ∧ A y ∧ x.val < 7 ∧ y.val < 7 ∧ M3C7.adj x y :=
      Classical.byContradiction fun hno => by
        have hp := M3C7_walkIn_parity_no_L0 hno wA
        dsimp only at hp; omega
    obtain ⟨x, y, hxA, hyA, hx7, hy7, hxy⟩ := hL0
    have hnaB : ∀ z, B z → z.val ≠ 21 := fun z hz heq =>
      hnoApex ((Fin.ext heq : z = ⟨21, by decide⟩) ▸ hz)
    have hhit : ∃ z z', B z ∧ B z' ∧ z.val % 7 = y.val ∧ M3C7.adj z z' :=
      Classical.byContradiction fun hno => by
        have hp := M3C7_walkIn_hits_residue_with_nbr ⟨y.val, hy7⟩ hnaB wB hno (by omega)
        omega
    obtain ⟨z, z', hzB, hz'B, hzr, hzz'⟩ := hhit
    have hz21 : z.val ≠ 21 := hnaB z hzB
    have hzlt21 : z.val < 21 := by have := z.isLt; omega
    let layer : Fin 3 := ⟨z.val / 7, by omega⟩
    have hz_eq : z = ⟨7 * layer.val + y.val, by omega⟩ := by
      apply Fin.ext; dsimp only [layer]; omega
    have hx_eq : x = ⟨x.val, by omega⟩ := Fin.ext rfl
    have hy_eq : y = ⟨y.val, by omega⟩ := Fin.ext rfl
    have hxy' : adjM3C7b ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ = true := hxy
    have hzz'' : adjM3C7b ⟨7 * layer.val + y.val, by omega⟩ z' = true := hz_eq ▸ hzz'
    rcases M3C7_fiber_close ⟨x.val, hx7⟩ ⟨y.val, hy7⟩ layer z' hxy' (hnaB z' hz'B) hzz'' with hEq | hAC | hBC'
    · exact ⟨y, z, hyA, hzB, Or.inl (hy_eq.trans (hEq.trans hz_eq.symm))⟩
    · exact ⟨x, z, hxA, hzB, Or.inr ((congr (congrArg adjM3C7b hx_eq) hz_eq).trans hAC)⟩
    · exact ⟨y, z', hyA, hz'B, Or.inr ((congrArg (fun u => adjM3C7b u z') hy_eq).trans hBC')⟩
  by_cases ha1 : S1 ⟨21, by decide⟩
  · by_cases ha2 : S2 ⟨21, by decide⟩
    · exact ⟨⟨21, by decide⟩, ⟨21, by decide⟩, ha1, ha2, Or.inl rfl⟩
    · exact hHelper S1 S2 u1 u2 L1 L2 h1 h2 w1 w2 ha2
  · obtain ⟨b, a, hb, ha, hrel⟩ := hHelper S2 S1 u2 u1 L2 L1 h2 h1 w2 w1 ha1
    exact ⟨a, b, ha, hb, hrel.elim (fun e => Or.inl e.symm) (fun h => Or.inr (M3C7.symm h))⟩

/-- Exact kernel-checked refutation of 3-colorability of `M_3(C_7)` (252 total `(L0, L1)` leaves,
    zero `native_decide`, zero non-standard axioms). -/
def noValidL2Apex (l1 : List (Fin 3)) : Bool :=
  ([0, 1, 2] : List (Fin 3)).all fun a =>
    (List.finRange 7).any fun i =>
      let x := l1.getD ((i.val + 6) % 7) 0
      let y := l1.getD ((i.val + 1) % 7) 0
      a != x && a != y && x != y

def checkAllL1From (l0 : List (Fin 3)) : Nat → List (Fin 3) → Bool
  | 0, acc => noValidL2Apex acc.reverse
  | idx + 1, acc =>
    let pos := 6 - idx
    let left := l0.getD ((pos + 6) % 7) 0
    let right := l0.getD ((pos + 1) % 7) 0
    ([0, 1, 2] : List (Fin 3)).all fun c =>
      if c == left || c == right then true
      else checkAllL1From l0 idx (c :: acc)

def checkAllL0From : Nat → List (Fin 3) → Bool
  | 0, acc =>
    let l0 := acc.reverse
    if l0.getD 6 0 == l0.getD 0 0 then true
    else checkAllL1From l0 7 []
  | idx + 1, acc =>
    let prev := acc.headD 0
    ([0, 1, 2] : List (Fin 3)).all fun c =>
      if c == prev then true
      else checkAllL0From idx (c :: acc)

theorem M3C7_kernel_refutation_ok : checkAllL0From 5 [1, 0] = true := by decide

theorem fin3_mem_list (c : Fin 3) : c ∈ ([0, 1, 2] : List (Fin 3)) := by
  have h : ∀ x : Fin 3, x ∈ ([0, 1, 2] : List (Fin 3)) := by decide
  exact h c

theorem M3C7_adj_apex_L2 : ∀ j : Fin 7, adjM3C7b ⟨21, by decide⟩ ⟨14 + j.val, by omega⟩ = true := by decide
theorem M3C7_adj_L1L_L2 : ∀ j : Fin 7, adjM3C7b ⟨7 + (j.val + 6) % 7, by omega⟩ ⟨14 + j.val, by omega⟩ = true := by decide
theorem M3C7_adj_L1R_L2 : ∀ j : Fin 7, adjM3C7b ⟨7 + (j.val + 1) % 7, by omega⟩ ⟨14 + j.val, by omega⟩ = true := by decide
theorem M3C7_adj_L1_L0L : ∀ j : Fin 7, adjM3C7b ⟨7 + j.val, by omega⟩ ⟨(j.val + 6) % 7, by omega⟩ = true := by decide
theorem M3C7_adj_L1_L0R : ∀ j : Fin 7, adjM3C7b ⟨7 + j.val, by omega⟩ ⟨(j.val + 1) % 7, by omega⟩ = true := by decide
theorem M3C7_adj_L0_prev : ∀ j : Fin 7, 1 ≤ j.val → adjM3C7b ⟨j.val, by omega⟩ ⟨j.val - 1, by omega⟩ = true := by decide
theorem fin3_no_fourth : ∀ a b c d : Fin 3,
    (a != b && a != c && b != c) = true → a ≠ d → b ≠ d → c ≠ d → False := by decide

theorem getD_append_singleton {α : Type u} :
    ∀ (l : List α) (c d : α) (j : Nat),
      (l ++ [c]).getD j d = if j < l.length then l.getD j d else if j = l.length then c else d
  | [], _, _, 0 => rfl
  | [], _, _, _ + 1 => rfl
  | _ :: _, _, _, 0 => rfl
  | _ :: xs, c, d, j + 1 => by
    have ih := getD_append_singleton xs c d j
    simpa [List.getD] using ih

theorem M3C7_adj_6_0 : adjM3C7b ⟨6, by decide⟩ ⟨0, by decide⟩ = true := by decide
theorem M3C7_adj_0_1 : adjM3C7b ⟨0, by decide⟩ ⟨1, by decide⟩ = true := by decide

theorem checkAllL1From_sound (g : Fin 22 → Fin 3) (hg : ProperColoring M3C7 3 g)
    (l0 : List (Fin 3)) (hl0 : ∀ i : Fin 7, l0.getD i.val 0 = g ⟨i.val, by omega⟩) :
    ∀ (k : Nat) (hk : k ≤ 7) (acc : List (Fin 3)),
      acc.length = 7 - k →
      (∀ j : Nat, (hj : j < 7 - k) → acc.reverse.getD j 0 = g ⟨7 + j, by omega⟩) →
      checkAllL1From l0 k acc = true → False
  | 0, _, acc, _hlen, hacc, hok => by
    unfold checkAllL1From noValidL2Apex at hok
    rw [List.all_eq_true] at hok
    have hstep := hok (g ⟨21, by decide⟩) (fin3_mem_list _)
    rw [List.any_eq_true] at hstep
    obtain ⟨i, _, hi⟩ := hstep
    have h1 := hacc ((i.val + 6) % 7) (by have := Nat.mod_lt (i.val + 6) (by decide : 0 < 7); omega)
    have h2 := hacc ((i.val + 1) % 7) (by have := Nat.mod_lt (i.val + 1) (by decide : 0 < 7); omega)
    rw [h1, h2] at hi
    have ne1 : g ⟨21, by decide⟩ ≠ g ⟨14 + i.val, by omega⟩ := hg _ _ (M3C7_adj_apex_L2 i)
    have ne2 : g ⟨7 + (i.val + 6) % 7, by omega⟩ ≠ g ⟨14 + i.val, by omega⟩ := hg _ _ (M3C7_adj_L1L_L2 i)
    have ne3 : g ⟨7 + (i.val + 1) % 7, by omega⟩ ≠ g ⟨14 + i.val, by omega⟩ := hg _ _ (M3C7_adj_L1R_L2 i)
    exact fin3_no_fourth _ _ _ _ hi ne1 ne2 ne3
  | k + 1, hk, acc, hlen, hacc, hok => by
    unfold checkAllL1From at hok
    rw [List.all_eq_true] at hok
    let pos := 6 - k
    have hpos7 : pos < 7 := by omega
    let c := g ⟨7 + pos, by omega⟩
    have hstep := hok c (fin3_mem_list c)
    have hleft_eq := hl0 ⟨(pos + 6) % 7, Nat.mod_lt _ (by decide)⟩
    have hright_eq := hl0 ⟨(pos + 1) % 7, Nat.mod_lt _ (by decide)⟩
    have hneL : c ≠ g ⟨(pos + 6) % 7, by omega⟩ := hg _ _ (M3C7_adj_L1_L0L ⟨pos, hpos7⟩)
    have hneR : c ≠ g ⟨(pos + 1) % 7, by omega⟩ := hg _ _ (M3C7_adj_L1_L0R ⟨pos, hpos7⟩)
    have hcond : (c == l0.getD ((6 - k + 6) % 7) 0 || c == l0.getD ((6 - k + 1) % 7) 0) = false := by
      show (c == l0.getD ((pos + 6) % 7) 0 || c == l0.getD ((pos + 1) % 7) 0) = false
      rw [hleft_eq, hright_eq]
      simp [beq_eq_false_iff_ne.mpr hneL, beq_eq_false_iff_ne.mpr hneR]
    simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hstep
    refine checkAllL1From_sound g hg l0 hl0 k (by omega) (c :: acc) (by simp [hlen]; omega) ?_ hstep
    intro j hj
    rw [List.reverse_cons, getD_append_singleton, List.length_reverse, hlen]
    by_cases hlt : j < 7 - (k + 1)
    · simp only [hlt, ite_true]; exact hacc j hlt
    · have hj_eq : j = 7 - (k + 1) := by omega
      subst hj_eq
      simp only [Nat.lt_irrefl, ite_false, ite_true]
      exact congrArg g (Fin.ext (by dsimp only [pos]; omega))

theorem checkAllL0From_sound (g : Fin 22 → Fin 3) (hg : ProperColoring M3C7 3 g) :
    ∀ (k : Nat) (hk : k ≤ 5) (acc : List (Fin 3)),
      acc.length = 7 - k →
      (∀ j : Nat, (hj : j < 7 - k) → acc.reverse.getD j 0 = g ⟨j, by omega⟩) →
      acc.headD 0 = g ⟨6 - k, by omega⟩ →
      checkAllL0From k acc = true → False
  | 0, _, acc, _hlen, hacc, _, hok => by
    unfold checkAllL0From at hok
    have h6 := hacc 6 (by omega)
    have h0 := hacc 0 (by omega)
    have hne60 : g ⟨6, by decide⟩ ≠ g ⟨0, by decide⟩ := hg _ _ M3C7_adj_6_0
    have hcond : (acc.reverse.getD 6 0 == acc.reverse.getD 0 0) = false := by
      rw [h6, h0]; exact beq_eq_false_iff_ne.mpr hne60
    simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hok
    exact checkAllL1From_sound g hg acc.reverse (fun i => hacc i.val i.isLt) 7 (by decide) [] (by simp)
      (fun j hj => by omega) hok
  | k + 1, hk, acc, hlen, hacc, hhead, hok => by
    unfold checkAllL0From at hok
    rw [List.all_eq_true] at hok
    let pos := 6 - k
    have hpos7 : pos < 7 := by omega
    let c := g ⟨pos, by omega⟩
    have hstep := hok c (fin3_mem_list c)
    have hneP : c ≠ g ⟨pos - 1, by omega⟩ := hg _ _ (M3C7_adj_L0_prev ⟨pos, hpos7⟩ (by dsimp only [pos]; omega))
    have hprev_eq : acc.headD 0 = g ⟨pos - 1, by omega⟩ := by
      have hidx : (⟨6 - (k + 1), by omega⟩ : Fin 22) = ⟨pos - 1, by omega⟩ := Fin.ext (by dsimp only [pos]; omega)
      rw [hhead, hidx]
    have hcond : (c == acc.headD 0) = false := by
      rw [hprev_eq]; exact beq_eq_false_iff_ne.mpr hneP
    simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hstep
    refine checkAllL0From_sound g hg k (by omega) (c :: acc) (by simp [hlen]; omega) ?_ rfl hstep
    intro j hj
    rw [List.reverse_cons, getD_append_singleton, List.length_reverse, hlen]
    by_cases hlt : j < 7 - (k + 1)
    · simp only [hlt, ite_true]; exact hacc j hlt
    · have hj_eq : j = 7 - (k + 1) := by omega
      subst hj_eq
      simp only [Nat.lt_irrefl, ite_false, ite_true]
      exact congrArg g (Fin.ext (by dsimp only [pos]; omega))

theorem fin3_perm_inj : ∀ x y p q : Fin 3, x ≠ y →
    (if p = x then (0 : Fin 3) else if p = y then 1 else 2) =
    (if q = x then 0 else if q = y then 1 else 2) → p = q := by decide

/-- **Sharpness Witness Part 5**: `M_3(C_7)` is NOT 3-colorable (`chi(M_3(C_7)) = 4` exact). -/
theorem M3C7_not_three_colorable : ¬ Colorable M3C7 3 := by
  intro ⟨f, hf⟩
  have hne01 : f ⟨0, by decide⟩ ≠ f ⟨1, by decide⟩ := hf _ _ M3C7_adj_0_1
  let c0 := f ⟨0, by decide⟩
  let c1 := f ⟨1, by decide⟩
  let perm (x : Fin 3) : Fin 3 :=
    if x = c0 then 0 else if x = c1 then 1 else 2
  have hperm_inj : ∀ a b : Fin 3, perm a = perm b → a = b :=
    fun a b hab => fin3_perm_inj c0 c1 a b hne01 hab
  let g (v : Fin 22) : Fin 3 := perm (f v)
  have hg : ProperColoring M3C7 3 g := fun u w huw heq => hf u w huw (hperm_inj _ _ heq)
  have hg0 : g ⟨0, by decide⟩ = 0 := by
    show (if f ⟨0, by decide⟩ = c0 then (0 : Fin 3) else if f ⟨0, by decide⟩ = c1 then 1 else 2) = 0
    simp only [c0, ite_true]
  have hg1 : g ⟨1, by decide⟩ = 1 := by
    show (if f ⟨1, by decide⟩ = c0 then (0 : Fin 3) else if f ⟨1, by decide⟩ = c1 then 1 else 2) = 1
    have hne : f ⟨1, by decide⟩ ≠ c0 := hne01.symm
    simp only [hne, ite_false, c1, ite_true]
  refine checkAllL0From_sound g hg 5 (by decide) [1, 0] (by decide) ?_ ?_ M3C7_kernel_refutation_ok
  · intro j hj
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl
    · exact hg0.symm
    · exact hg1.symm
  · exact hg1.symm

end SharpnessM3C7

end Erdos1111
