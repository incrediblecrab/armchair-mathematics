import Mathlib

/-!
# A lower bound 6t + 3 for singleton rainbow 3-domination of P(6t, t), t ≡ 3 (mod 6)

The generalized Petersen graph P(n, t) has vertices u_i, v_i (i ∈ ℤ/n) and edges u_i u_{i+1}, u_i v_i and v_i v_{i+t}. A singleton rainbow 3-dominating function assigns to each vertex the empty set or one of the singletons {1}, {2}, {3}, so that every vertex with the empty set sees all three colours among its neighbours; its weight is the number of vertices with a nonempty set.

`RainbowPetersen.singleton_rainbow3_lower_bound`: for t ≡ 3 (mod 6), every such function on P(6t, t) has weight at least 6t + 3. This is the lower half of Conjecture 1 of Erveš and Žerovnik (Symmetry 13 (2021) 1860). The upper bound 6t + 6 is not proved here.

Proof outline. Empty vertices form an independent set, and every spoke u_i v_i has at most one empty endpoint. A function of weight at most 6t + 2 can be padded to weight exactly 6t + 2 (`pad`), which leaves exactly two spokes with both endpoints coloured. The support lemma (`support_core`, `support`) shows that one side of the bipartition then holds at most one empty vertex. The adjacency matrix is injective over F₂ when 3 ∣ t (`kernel`), and a colour count on the two sides (`endgame`) then gives a contradiction.
-/

set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace RainbowPetersen

/-! ## Definitions -/

/-- Vertices of P(n,t): `(i, false)` is the outer vertex u_i, `(i, true)` the inner vertex v_i. -/
abbrev Vtx (n : ℕ) := ZMod n × Bool

/-- Adjacency of the generalized Petersen graph P(n,t): edges u_i u_{i+1}, u_i v_i, v_i v_{i+t}. -/
def Adj (n t : ℕ) (a b : Vtx n) : Prop :=
  (a.2 = false ∧ b.2 = false ∧ (b.1 = a.1 + 1 ∨ a.1 = b.1 + 1)) ∨
  (a.2 ≠ b.2 ∧ a.1 = b.1) ∨
  (a.2 = true ∧ b.2 = true ∧ (b.1 = a.1 + (t : ZMod n) ∨ a.1 = b.1 + (t : ZMod n)))

/-- Singleton rainbow 3-dominating function (`none` = ∅, `some c` = {c}):
every vertex with the empty set sees every colour in its open neighbourhood. -/
def IsRDF (n t : ℕ) (f : Vtx n → Option (Fin 3)) : Prop :=
  ∀ v, f v = none → ∀ c : Fin 3, ∃ w, Adj n t v w ∧ f w = some c

/-- The three neighbours of a vertex. -/
def nb1 (n t : ℕ) (v : Vtx n) : Vtx n :=
  if v.2 then (v.1 + (t : ZMod n), true) else (v.1 + 1, false)
def nb2 (n t : ℕ) (v : Vtx n) : Vtx n :=
  if v.2 then (v.1 - (t : ZMod n), true) else (v.1 - 1, false)
def nb3 (n : ℕ) (v : Vtx n) : Vtx n := (v.1, !v.2)

/-- Parity of an index (meaningful when n is even), and the side of the bipartition:
side `false` = {u_i : i even} ∪ {v_i : i odd}. -/
def par (n : ℕ) (i : ZMod n) : Bool := decide (i.val % 2 = 1)
def side (n : ℕ) (v : Vtx n) : Bool := Bool.xor (par n v.1) v.2

/-- Validity in neighbour-map form. -/
def Valid (n t : ℕ) (f : Vtx n → Option (Fin 3)) : Prop :=
  ∀ v, f v = none → ∀ c : Fin 3,
    f (nb1 n t v) = some c ∨ f (nb2 n t v) = some c ∨ f (nb3 n v) = some c

/-! ## Step 4: the endgame for an abstract bipartite cubic graph (counting and the F₂ kernel) -/

open BigOperators

set_option linter.deprecated false

/-! ### Finite facts about three neighbours' colours (by `decide`) -/

theorem E_O1 : ∀ (a : Option (Fin 3)) (j : Fin 3),
    (if a = none then (0:ℕ) else if a = some j then 0 else 1) + (if a = some j then (1:ℕ) else 0)
      + (if a = none then (1:ℕ) else 0) = 1 := by decide

theorem E_O4 : ∀ a : Option (Fin 3),
    (if a = some 0 then (1:ℕ) else 0) + (if a = some 1 then (1:ℕ) else 0)
      + (if a = some 2 then (1:ℕ) else 0) + (if a = none then (1:ℕ) else 0) = 1 := by decide

set_option maxRecDepth 100000 in
theorem E_O3 : ∀ a b c : Option (Fin 3),
    (∀ col : Fin 3, a = some col ∨ b = some col ∨ c = some col) → ∀ j : Fin 3,
    ((if a = some j then (1:ℕ) else 0) + (if b = some j then (1:ℕ) else 0)
      + (if c = some j then (1:ℕ) else 0) = 1) ∧
    ((if a = none then (1:ℕ) else 0) + (if b = none then (1:ℕ) else 0)
      + (if c = none then (1:ℕ) else 0) = 0) := by decide

theorem E_B1 : ∀ x b : Bool,
    (if x = b then (1:ℕ) else 0) + (if x = !b then (1:ℕ) else 0) = 1 := by decide
theorem E_B2 : ∀ x b : Bool,
    (if (!x) = b then (1:ℕ) else 0) = (if x = !b then (1:ℕ) else 0) := by decide
theorem E_B3 : ∀ x b : Bool, x ≠ b → (!x) = b := by decide
theorem E_B4 : ∀ x b : Bool, x = b → (!x) ≠ b := by decide

/-! ### Indicator functions -/

/-- on side `b` and coloured `j` -/
def E_phi {V : Type} (sd : V → Bool) (f : V → Option (Fin 3)) (b : Bool) (j : Fin 3) (v : V) : ℕ :=
  if sd v = b then (if f v = some j then 1 else 0) else 0
/-- on side `b` and empty -/
def E_psi {V : Type} (sd : V → Bool) (f : V → Option (Fin 3)) (b : Bool) (v : V) : ℕ :=
  if sd v = b then (if f v = none then 1 else 0) else 0
/-- on side `b` and coloured with a colour other than `j` -/
def E_zn {V : Type} (sd : V → Bool) (f : V → Option (Fin 3)) (b : Bool) (j : Fin 3) (v : V) : ℕ :=
  if sd v = b then (if f v = none then 0 else if f v = some j then 0 else 1) else 0
/-- on side `b` and coloured -/
def E_xc {V : Type} (sd : V → Bool) (f : V → Option (Fin 3)) (b : Bool) (v : V) : ℕ :=
  if sd v = b then (if f v = none then 0 else 1) else 0
/-- off side `b` and coloured -/
def E_yc {V : Type} (sd : V → Bool) (f : V → Option (Fin 3)) (b : Bool) (v : V) : ℕ :=
  if sd v = b then 0 else (if f v = none then 0 else 1)
/-- off side `b` and empty -/
def E_ye {V : Type} (sd : V → Bool) (f : V → Option (Fin 3)) (b : Bool) (v : V) : ℕ :=
  if sd v = b then 0 else (if f v = none then 1 else 0)
/-- number of neighbours on side `b` coloured `j` -/
def E_c {V : Type} (n1 n2 n3 : V → V) (sd : V → Bool) (f : V → Option (Fin 3)) (b : Bool)
    (j : Fin 3) (v : V) : ℕ :=
  E_phi sd f b j (n1 v) + E_phi sd f b j (n2 v) + E_phi sd f b j (n3 v)
/-- number of empty neighbours on side `b` -/
def E_p {V : Type} (n1 n2 n3 : V → V) (sd : V → Bool) (f : V → Option (Fin 3)) (b : Bool)
    (v : V) : ℕ :=
  E_psi sd f b (n1 v) + E_psi sd f b (n2 v) + E_psi sd f b (n3 v)

theorem E_c_def {V : Type} (n1 n2 n3 : V → V) (sd : V → Bool) (f : V → Option (Fin 3)) (b : Bool)
    (j : Fin 3) (v : V) : E_c n1 n2 n3 sd f b j v =
      E_phi sd f b j (n1 v) + E_phi sd f b j (n2 v) + E_phi sd f b j (n3 v) := rfl
theorem E_p_def {V : Type} (n1 n2 n3 : V → V) (sd : V → Bool) (f : V → Option (Fin 3)) (b : Bool)
    (v : V) : E_p n1 n2 n3 sd f b v =
      E_psi sd f b (n1 v) + E_psi sd f b (n2 v) + E_psi sd f b (n3 v) := rfl

theorem E_phi_on {V : Type} (sd : V → Bool) (f : V → Option (Fin 3)) (b : Bool) (j : Fin 3) (w : V)
    (h : sd w = b) : E_phi sd f b j w = if f w = some j then 1 else 0 := by
  unfold E_phi; exact if_pos h
theorem E_phi_off {V : Type} (sd : V → Bool) (f : V → Option (Fin 3)) (b : Bool) (j : Fin 3) (w : V)
    (h : sd w ≠ b) : E_phi sd f b j w = 0 := by
  unfold E_phi; exact if_neg h
theorem E_psi_on {V : Type} (sd : V → Bool) (f : V → Option (Fin 3)) (b : Bool) (w : V)
    (h : sd w = b) : E_psi sd f b w = if f w = none then 1 else 0 := by
  unfold E_psi; exact if_pos h
theorem E_psi_off {V : Type} (sd : V → Bool) (f : V → Option (Fin 3)) (b : Bool) (w : V)
    (h : sd w ≠ b) : E_psi sd f b w = 0 := by
  unfold E_psi; exact if_neg h
theorem E_zn_on {V : Type} (sd : V → Bool) (f : V → Option (Fin 3)) (b : Bool) (j : Fin 3) (w : V)
    (h : sd w = b) :
    E_zn sd f b j w = if f w = none then 0 else if f w = some j then 0 else 1 := by
  unfold E_zn; exact if_pos h
theorem E_zn_off {V : Type} (sd : V → Bool) (f : V → Option (Fin 3)) (b : Bool) (j : Fin 3) (w : V)
    (h : sd w ≠ b) : E_zn sd f b j w = 0 := by
  unfold E_zn; exact if_neg h

theorem E_psi01 {V : Type} (sd : V → Bool) (f : V → Option (Fin 3)) (b : Bool) (w : V) :
    E_psi sd f b w = 0 ∨ E_psi sd f b w = 1 := by
  unfold E_psi; split_ifs <;> omega
theorem E_zn01 {V : Type} (sd : V → Bool) (f : V → Option (Fin 3)) (b : Bool) (j : Fin 3) (w : V) :
    E_zn sd f b j w = 0 ∨ E_zn sd f b j w = 1 := by
  unfold E_zn; split_ifs <;> omega

theorem E_psi_one {V : Type} (sd : V → Bool) (f : V → Option (Fin 3)) (b : Bool) (p : V)
    (h : E_psi sd f b p = 1) : f p = none ∧ sd p = b := by
  by_cases h1 : sd p = b
  · by_cases h2 : f p = none
    · exact ⟨h2, h1⟩
    · have h0 : E_psi sd f b p = 0 := by unfold E_psi; rw [if_pos h1, if_neg h2]
      exfalso; omega
  · have h0 : E_psi sd f b p = 0 := by unfold E_psi; rw [if_neg h1]
    exfalso; omega

theorem E_ye_a {V : Type} (sd : V → Bool) (f : V → Option (Fin 3)) (b : Bool) (v : V)
    (h : sd v = b) : E_ye sd f b v = 0 := by
  unfold E_ye; exact if_pos h
theorem E_ye_b {V : Type} (sd : V → Bool) (f : V → Option (Fin 3)) (b : Bool) (v : V)
    (h1 : sd v ≠ b) (h2 : f v = none) : E_ye sd f b v = 1 := by
  unfold E_ye; rw [if_neg h1, if_pos h2]
theorem E_ye_c {V : Type} (sd : V → Bool) (f : V → Option (Fin 3)) (b : Bool) (v : V)
    (h1 : sd v ≠ b) (h2 : f v ≠ none) : E_ye sd f b v = 0 := by
  unfold E_ye; rw [if_neg h1, if_neg h2]
theorem E_ye_pos {V : Type} (sd : V → Bool) (f : V → Option (Fin 3)) (b : Bool) (v : V)
    (h : E_ye sd f b v ≠ 0) : sd v ≠ b ∧ f v = none := by
  by_cases h1 : sd v = b
  · exact absurd (E_ye_a sd f b v h1) h
  · by_cases h2 : f v = none
    · exact ⟨h1, h2⟩
    · exact absurd (E_ye_c sd f b v h1 h2) h

/-- the four classes partition the vertices -/
theorem E_i {V : Type} (sd : V → Bool) (f : V → Option (Fin 3)) (b : Bool) (v : V) :
    E_xc sd f b v + E_psi sd f b v + E_yc sd f b v + E_ye sd f b v = 1 := by
  unfold E_xc E_psi E_yc E_ye
  by_cases h1 : sd v = b <;> by_cases h2 : f v = none <;> simp [h1, h2]
theorem E_ii {V : Type} (sd : V → Bool) (f : V → Option (Fin 3)) (b : Bool) (v : V) :
    E_xc sd f b v + E_psi sd f b v = if sd v = b then 1 else 0 := by
  unfold E_xc E_psi
  by_cases h1 : sd v = b <;> by_cases h2 : f v = none <;> simp [h1, h2]
theorem E_iii {V : Type} (sd : V → Bool) (f : V → Option (Fin 3)) (b : Bool) (v : V) :
    E_xc sd f b v + E_yc sd f b v = if f v ≠ none then 1 else 0 := by
  unfold E_xc E_yc
  by_cases h1 : sd v = b <;> by_cases h2 : f v = none <;> simp [h1, h2]
theorem E_psi_eq {V : Type} (sd : V → Bool) (f : V → Option (Fin 3)) (b : Bool) (v : V) :
    E_psi sd f b v = if f v = none ∧ sd v = b then 1 else 0 := by
  unfold E_psi
  by_cases h1 : sd v = b <;> by_cases h2 : f v = none <;> simp [h1, h2]
theorem E_yc_eq {V : Type} (sd : V → Bool) (f : V → Option (Fin 3)) (b : Bool) (v : V) :
    E_yc sd f b v = if sd v ≠ b ∧ f v ≠ none then 1 else 0 := by
  unfold E_yc
  by_cases h1 : sd v = b <;> by_cases h2 : f v = none <;> simp [h1, h2]

/-- a vertex on side `b` is empty, coloured `j`, or coloured otherwise -/
theorem E_part {V : Type} (sd : V → Bool) (f : V → Option (Fin 3)) (b : Bool) (j : Fin 3) (w : V)
    (h : sd w = b) : E_zn sd f b j w + E_phi sd f b j w + E_psi sd f b w = 1 := by
  rw [E_zn_on sd f b j w h, E_phi_on sd f b j w h, E_psi_on sd f b w h]
  exact E_O1 (f w) j

theorem E_part4 {V : Type} (sd : V → Bool) (f : V → Option (Fin 3)) (b : Bool) (w : V)
    (h : sd w = b) :
    E_phi sd f b 0 w + E_phi sd f b 1 w + E_phi sd f b 2 w + E_psi sd f b w = 1 := by
  rw [E_phi_on sd f b 0 w h, E_phi_on sd f b 1 w h, E_phi_on sd f b 2 w h, E_psi_on sd f b w h]
  exact E_O4 (f w)

/-- double counting through the three neighbour bijections -/
theorem E_sum3 {V : Type} [Fintype V] (n1 n2 n3 : V → V)
    (h12 : ∀ v, n2 (n1 v) = v) (h21 : ∀ v, n1 (n2 v) = v) (h33 : ∀ v, n3 (n3 v) = v)
    (g : V → ℕ) : ∑ v, (g (n1 v) + g (n2 v) + g (n3 v)) = 3 * ∑ v, g v := by
  have e1 : ∑ v, g (n1 v) = ∑ v, g v := Equiv.sum_comp (⟨n1, n2, h12, h21⟩ : V ≃ V) g
  have e2 : ∑ v, g (n2 v) = ∑ v, g v := Equiv.sum_comp (⟨n2, n1, h21, h12⟩ : V ≃ V) g
  have e3 : ∑ v, g (n3 v) = ∑ v, g v := Equiv.sum_comp (⟨n3, n3, h33, h33⟩ : V ≃ V) g
  have h : ∑ v, (g (n1 v) + g (n2 v) + g (n3 v))
      = ∑ v, g (n1 v) + ∑ v, g (n2 v) + ∑ v, g (n3 v) := by
    simp only [Finset.sum_add_distrib]
  omega


/-! ### Sums over all vertices, behind an irreducible wrapper (keeps `omega` atoms cheap) -/

def E_S {V : Type} [Fintype V] (g : V → ℕ) : ℕ := ∑ v, g v

theorem E_S_congr {V : Type} [Fintype V] (g h : V → ℕ) (e : ∀ v, g v = h v) : E_S g = E_S h := by
  unfold E_S; exact Finset.sum_congr rfl (fun v _ => e v)
theorem E_S_add {V : Type} [Fintype V] (g h : V → ℕ) :
    E_S (fun v => g v + h v) = E_S g + E_S h := by
  unfold E_S; exact Finset.sum_add_distrib
theorem E_S_card {V : Type} [Fintype V] (p : V → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = E_S (fun v => if p v then 1 else 0) := by
  unfold E_S; rw [Finset.card_filter]
theorem E_S_one {V : Type} [Fintype V] : E_S (fun _ : V => 1) = Fintype.card V := by
  unfold E_S; simp
theorem E_S_zero {V : Type} [Fintype V] (g : V → ℕ) (h : E_S g = 0) (v : V) : g v = 0 := by
  unfold E_S at h; exact Finset.sum_eq_zero_iff.mp h v (Finset.mem_univ v)
theorem E_S_eq_zero {V : Type} [Fintype V] (g : V → ℕ) (h : ∀ v, g v = 0) : E_S g = 0 := by
  unfold E_S; exact Finset.sum_eq_zero (fun v _ => h v)
theorem E_S_filter {V : Type} [Fintype V] (p : V → Prop) [DecidablePred p] (g : V → ℕ) :
    ∑ v ∈ Finset.univ.filter p, g v = E_S (fun v => if p v then g v else 0) := by
  unfold E_S; exact Finset.sum_filter p g
theorem E_S_comp3 {V : Type} [Fintype V] (n3 : V → V) (h33 : ∀ v, n3 (n3 v) = v) (g : V → ℕ) :
    E_S (fun v => g (n3 v)) = E_S g := by
  unfold E_S
  exact Equiv.sum_comp (⟨n3, n3, h33, h33⟩ : V ≃ V) g
theorem E_c_sum {V : Type} [Fintype V] (n1 n2 n3 : V → V)
    (h12 : ∀ v, n2 (n1 v) = v) (h21 : ∀ v, n1 (n2 v) = v) (h33 : ∀ v, n3 (n3 v) = v)
    (sd : V → Bool) (f : V → Option (Fin 3)) (b : Bool) (j : Fin 3) :
    E_S (fun v => E_c n1 n2 n3 sd f b j v) = 3 * E_S (fun v => E_phi sd f b j v) := by
  unfold E_S
  exact E_sum3 n1 n2 n3 h12 h21 h33 (E_phi sd f b j)
theorem E_p_sum {V : Type} [Fintype V] (n1 n2 n3 : V → V)
    (h12 : ∀ v, n2 (n1 v) = v) (h21 : ∀ v, n1 (n2 v) = v) (h33 : ∀ v, n3 (n3 v) = v)
    (sd : V → Bool) (f : V → Option (Fin 3)) (b : Bool) :
    E_S (fun v => E_p n1 n2 n3 sd f b v) = 3 * E_S (fun v => E_psi sd f b v) := by
  unfold E_S
  exact E_sum3 n1 n2 n3 h12 h21 h33 (E_psi sd f b)

theorem E_S_add3 {V : Type} [Fintype V] (g1 g2 g3 : V → ℕ) :
    E_S (fun v => g1 v + g2 v + g3 v) = E_S g1 + E_S g2 + E_S g3 := by
  unfold E_S; simp only [Finset.sum_add_distrib]
theorem E_S_add4 {V : Type} [Fintype V] (g1 g2 g3 g4 : V → ℕ) :
    E_S (fun v => g1 v + g2 v + g3 v + g4 v) = E_S g1 + E_S g2 + E_S g3 + E_S g4 := by
  unfold E_S; simp only [Finset.sum_add_distrib]

attribute [irreducible] E_S E_phi E_psi E_zn E_xc E_yc E_ye E_c E_p

set_option maxHeartbeats 4000000 in
theorem endgame {V : Type} [Fintype V] [DecidableEq V]
    (n1 n2 n3 : V → V) (sd : V → Bool)
    (h12 : ∀ v, n2 (n1 v) = v) (h21 : ∀ v, n1 (n2 v) = v) (h33 : ∀ v, n3 (n3 v) = v)
    (d12 : ∀ v, n1 v ≠ n2 v) (d13 : ∀ v, n1 v ≠ n3 v) (d23 : ∀ v, n2 v ≠ n3 v)
    (s1 : ∀ v, sd (n1 v) = !sd v) (s2 : ∀ v, sd (n2 v) = !sd v) (s3 : ∀ v, sd (n3 v) = !sd v)
    (N : ℕ) (hN : Fintype.card V = 2 * N) (h3 : 3 ∣ N) (hN6 : 6 ≤ N)
    (ker : ∀ z : V → ZMod 2, (∀ v, z (n1 v) + z (n2 v) + z (n3 v) = 0) → ∀ v, z v = 0)
    (f : V → Option (Fin 3))
    (hf : ∀ v, f v = none → ∀ c : Fin 3,
      f (n1 v) = some c ∨ f (n2 v) = some c ∨ f (n3 v) = some c)
    (hw : (Finset.univ.filter (fun v => f v ≠ none)).card = N + 2)
    (hs : ∃ b : Bool, (Finset.univ.filter (fun v => f v = none ∧ sd v = b)).card ≤ 1) :
    False := by
  obtain ⟨b, hb⟩ := hs
  obtain ⟨k, hk⟩ := h3
  -- sides of neighbours
  have sb1 : ∀ v, sd v = b → sd (n1 v) ≠ b := fun v h => by rw [s1 v]; exact E_B4 _ _ h
  have sb2 : ∀ v, sd v = b → sd (n2 v) ≠ b := fun v h => by rw [s2 v]; exact E_B4 _ _ h
  have sb3 : ∀ v, sd v = b → sd (n3 v) ≠ b := fun v h => by rw [s3 v]; exact E_B4 _ _ h
  have sn1 : ∀ v, sd v ≠ b → sd (n1 v) = b := fun v h => by rw [s1 v]; exact E_B3 _ _ h
  have sn2 : ∀ v, sd v ≠ b → sd (n2 v) = b := fun v h => by rw [s2 v]; exact E_B3 _ _ h
  have sn3 : ∀ v, sd v ≠ b → sd (n3 v) = b := fun v h => by rw [s3 v]; exact E_B3 _ _ h
  -- at most one empty vertex on side b
  have uniq : ∀ p q, E_psi sd f b p = 1 → E_psi sd f b q = 1 → p = q := by
    intro p q hp hq
    have mp := E_psi_one sd f b p hp
    have mq := E_psi_one sd f b q hq
    exact Finset.card_le_one.mp hb p (Finset.mem_filter.mpr ⟨Finset.mem_univ p, mp⟩)
      q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, mq⟩)
  have hA : E_S (fun v => E_psi sd f b v) ≤ 1 := by
    have e : E_S (fun v => E_psi sd f b v)
        = E_S (fun v => if f v = none ∧ sd v = b then 1 else 0) :=
      E_S_congr _ _ (fun v => E_psi_eq sd f b v)
    have h := E_S_card (fun v => f v = none ∧ sd v = b)
    rw [e.trans h.symm]
    exact hb
  have hW : E_S (fun v => if f v ≠ none then 1 else 0) = N + 2 :=
    (E_S_card (fun v => f v ≠ none)).symm.trans hw
  clear hb hw
  -- pointwise neighbour counts
  have hCoff : ∀ j v, sd v = b → E_c n1 n2 n3 sd f b j v = 0 := by
    intro j v h
    have a1 := E_phi_off sd f b j (n1 v) (sb1 v h)
    have a2 := E_phi_off sd f b j (n2 v) (sb2 v h)
    have a3 := E_phi_off sd f b j (n3 v) (sb3 v h)
    have d := E_c_def n1 n2 n3 sd f b j v
    omega
  have hPoff : ∀ v, sd v = b → E_p n1 n2 n3 sd f b v = 0 := by
    intro v h
    have a1 := E_psi_off sd f b (n1 v) (sb1 v h)
    have a2 := E_psi_off sd f b (n2 v) (sb2 v h)
    have a3 := E_psi_off sd f b (n3 v) (sb3 v h)
    have d := E_p_def n1 n2 n3 sd f b v
    omega
  have hCemp : ∀ j v, sd v ≠ b → f v = none → E_c n1 n2 n3 sd f b j v = 1 := by
    intro j v h1 h2
    rw [E_c_def, E_phi_on sd f b j (n1 v) (sn1 v h1), E_phi_on sd f b j (n2 v) (sn2 v h1),
      E_phi_on sd f b j (n3 v) (sn3 v h1)]
    exact (E_O3 _ _ _ (hf v h2) j).1
  have hPemp : ∀ v, sd v ≠ b → f v = none → E_p n1 n2 n3 sd f b v = 0 := by
    intro v h1 h2
    rw [E_p_def, E_psi_on sd f b (n1 v) (sn1 v h1), E_psi_on sd f b (n2 v) (sn2 v h1),
      E_psi_on sd f b (n3 v) (sn3 v h1)]
    exact (E_O3 _ _ _ (hf v h2) 0).2
  have hP2 : ∀ j v, E_c n1 n2 n3 sd f b j v = E_ye sd f b v +
      (if sd v ≠ b ∧ f v ≠ none then E_c n1 n2 n3 sd f b j v else 0) := by
    intro j v
    by_cases h1 : sd v = b
    · have a := hCoff j v h1
      have c := E_ye_a sd f b v h1
      rw [if_neg (show ¬(sd v ≠ b ∧ f v ≠ none) from fun h => h.1 h1)]
      omega
    · by_cases h2 : f v = none
      · have a := hCemp j v h1 h2
        have c := E_ye_b sd f b v h1 h2
        rw [if_neg (show ¬(sd v ≠ b ∧ f v ≠ none) from fun h => h.2 h2)]
        omega
      · have c := E_ye_c sd f b v h1 h2
        rw [if_pos (show sd v ≠ b ∧ f v ≠ none from ⟨h1, h2⟩)]
        omega
  have hP3 : ∀ v, E_p n1 n2 n3 sd f b v =
      (if sd v ≠ b ∧ f v ≠ none then E_p n1 n2 n3 sd f b v else 0) := by
    intro v
    by_cases hc : sd v ≠ b ∧ f v ≠ none
    · exact (if_pos hc).symm
    · have a : E_p n1 n2 n3 sd f b v = 0 := by
        by_cases h1 : sd v = b
        · exact hPoff v h1
        · by_cases h2 : f v = none
          · exact hPemp v h1 h2
          · exact absurd ⟨h1, h2⟩ hc
      exact a.trans (if_neg hc).symm
  have hP4 : ∀ v, sd v ≠ b → E_c n1 n2 n3 sd f b 0 v + E_c n1 n2 n3 sd f b 1 v
      + E_c n1 n2 n3 sd f b 2 v + E_p n1 n2 n3 sd f b v = 3 := by
    intro v h
    have a1 := E_part4 sd f b (n1 v) (sn1 v h)
    have a2 := E_part4 sd f b (n2 v) (sn2 v h)
    have a3 := E_part4 sd f b (n3 v) (sn3 v h)
    have d0 := E_c_def n1 n2 n3 sd f b 0 v
    have d1 := E_c_def n1 n2 n3 sd f b 1 v
    have d2 := E_c_def n1 n2 n3 sd f b 2 v
    have dp := E_p_def n1 n2 n3 sd f b v
    omega
  have hp1 : ∀ v, E_p n1 n2 n3 sd f b v ≤ 1 := by
    intro v
    have d := E_p_def n1 n2 n3 sd f b v
    have a1 := E_psi01 sd f b (n1 v)
    have a2 := E_psi01 sd f b (n2 v)
    have a3 := E_psi01 sd f b (n3 v)
    have u12 : ¬(E_psi sd f b (n1 v) = 1 ∧ E_psi sd f b (n2 v) = 1) :=
      fun h => d12 v (uniq _ _ h.1 h.2)
    have u13 : ¬(E_psi sd f b (n1 v) = 1 ∧ E_psi sd f b (n3 v) = 1) :=
      fun h => d13 v (uniq _ _ h.1 h.2)
    have u23 : ¬(E_psi sd f b (n2 v) = 1 ∧ E_psi sd f b (n3 v) = 1) :=
      fun h => d23 v (uniq _ _ h.1 h.2)
    omega
  have hemp : ∀ (j : Fin 3) v, sd v ≠ b → f v = none →
      (E_c n1 n2 n3 sd f b j v + E_p n1 n2 n3 sd f b v) % 2 = 1 := by
    intro j v h1 h2
    have a := hCemp j v h1 h2
    have c := hPemp v h1 h2
    omega
  -- pointwise identities used under sums
  have hP4pt : ∀ v, (if sd v ≠ b ∧ f v ≠ none then E_c n1 n2 n3 sd f b 0 v else 0)
      + (if sd v ≠ b ∧ f v ≠ none then E_c n1 n2 n3 sd f b 1 v else 0)
      + (if sd v ≠ b ∧ f v ≠ none then E_c n1 n2 n3 sd f b 2 v else 0)
      + (if sd v ≠ b ∧ f v ≠ none then E_p n1 n2 n3 sd f b v else 0)
      = E_yc sd f b v + E_yc sd f b v + E_yc sd f b v := by
    intro v
    have c := E_yc_eq sd f b v
    by_cases hc : sd v ≠ b ∧ f v ≠ none
    · have a := hP4 v hc.1
      rw [if_pos hc] at c
      simp only [if_pos hc]
      omega
    · rw [if_neg hc] at c
      simp only [if_neg hc]
      omega
  have hZpt : ∀ v, E_yc sd f b v
      = (if sd v ≠ b ∧ f v ≠ none then E_p n1 n2 n3 sd f b v else 0)
      + (if (sd v ≠ b ∧ f v ≠ none) ∧ E_p n1 n2 n3 sd f b v = 0 then (1:ℕ) else 0) := by
    intro v
    have c := E_yc_eq sd f b v
    have a := hp1 v
    by_cases hc : sd v ≠ b ∧ f v ≠ none
    · rw [if_pos hc] at c
      by_cases h0 : E_p n1 n2 n3 sd f b v = 0
      · rw [if_pos hc, if_pos (show (sd v ≠ b ∧ f v ≠ none) ∧
          E_p n1 n2 n3 sd f b v = 0 from ⟨hc, h0⟩)]
        omega
      · rw [if_pos hc, if_neg (show ¬((sd v ≠ b ∧ f v ≠ none) ∧
          E_p n1 n2 n3 sd f b v = 0) from fun h => h0 h.2)]
        omega
    · rw [if_neg hc] at c
      rw [if_neg hc, if_neg (show ¬((sd v ≠ b ∧ f v ≠ none) ∧
        E_p n1 n2 n3 sd f b v = 0) from fun h => hc h.1)]
      omega
  -- global counts
  have hT : E_S (fun _ : V => 1) = 2 * N := by rw [E_S_one, hN]
  have hS : E_S (fun v => if sd v = b then (1:ℕ) else 0) = N := by
    have e : E_S (fun v => if sd (n3 v) = b then (1:ℕ) else 0)
        = E_S (fun v => if sd v = b then (1:ℕ) else 0) :=
      E_S_comp3 n3 h33 (fun v => if sd v = b then (1:ℕ) else 0)
    have e' : E_S (fun v => if sd (n3 v) = b then (1:ℕ) else 0)
        = E_S (fun v => if sd v = !b then (1:ℕ) else 0) :=
      E_S_congr _ _ (fun v => by rw [s3 v]; exact E_B2 _ _)
    have e'' : E_S (fun v => (if sd v = b then (1:ℕ) else 0)
        + (if sd v = !b then (1:ℕ) else 0)) = 2 * N :=
      (E_S_congr _ _ (fun v => E_B1 _ _)).trans hT
    rw [E_S_add] at e''
    omega
  have hsum1 : E_S (fun v => E_xc sd f b v) + E_S (fun v => E_psi sd f b v)
      + E_S (fun v => E_yc sd f b v) + E_S (fun v => E_ye sd f b v) = 2 * N := by
    have h : E_S (fun v => E_xc sd f b v + E_psi sd f b v + E_yc sd f b v + E_ye sd f b v)
        = 2 * N :=
      (E_S_congr _ _ (fun v => E_i sd f b v)).trans hT
    simp only [E_S_add] at h
    exact h
  have hsum2 : E_S (fun v => E_xc sd f b v) + E_S (fun v => E_psi sd f b v) = N := by
    have h : E_S (fun v => E_xc sd f b v + E_psi sd f b v) = N :=
      (E_S_congr _ _ (fun v => E_ii sd f b v)).trans hS
    simp only [E_S_add] at h
    exact h
  have hsum3 : E_S (fun v => E_xc sd f b v) + E_S (fun v => E_yc sd f b v) = N + 2 := by
    have h : E_S (fun v => E_xc sd f b v + E_yc sd f b v) = N + 2 :=
      (E_S_congr _ _ (fun v => E_iii sd f b v)).trans hW
    simp only [E_S_add] at h
    exact h
  have hYCv : E_S (fun v => E_yc sd f b v) = 2 + E_S (fun v => E_psi sd f b v) := by omega
  have hYEv : E_S (fun v => E_ye sd f b v) + 2 + E_S (fun v => E_psi sd f b v) = N := by omega
  clear hT hS hW hsum1 hsum2 hsum3
  -- weighted sums
  have hCs : ∀ j, 3 * E_S (fun v => E_phi sd f b j v) = E_S (fun v => E_ye sd f b v) +
      E_S (fun v => if sd v ≠ b ∧ f v ≠ none then E_c n1 n2 n3 sd f b j v else 0) := by
    intro j
    have g1 := E_c_sum n1 n2 n3 h12 h21 h33 sd f b j
    have g2 : E_S (fun v => E_c n1 n2 n3 sd f b j v) = E_S (fun v => E_ye sd f b v) +
        E_S (fun v => if sd v ≠ b ∧ f v ≠ none then E_c n1 n2 n3 sd f b j v else 0) :=
      (E_S_congr _ _ (fun v => hP2 j v)).trans (E_S_add _ _)
    omega
  have hPs : 3 * E_S (fun v => E_psi sd f b v) =
      E_S (fun v => if sd v ≠ b ∧ f v ≠ none then E_p n1 n2 n3 sd f b v else 0) := by
    have g1 := E_p_sum n1 n2 n3 h12 h21 h33 sd f b
    have g2 : E_S (fun v => E_p n1 n2 n3 sd f b v) =
        E_S (fun v => if sd v ≠ b ∧ f v ≠ none then E_p n1 n2 n3 sd f b v else 0) :=
      E_S_congr _ _ (fun v => hP3 v)
    omega
  have hW6 : E_S (fun v => if sd v ≠ b ∧ f v ≠ none then E_c n1 n2 n3 sd f b 0 v else 0)
      + E_S (fun v => if sd v ≠ b ∧ f v ≠ none then E_c n1 n2 n3 sd f b 1 v else 0)
      + E_S (fun v => if sd v ≠ b ∧ f v ≠ none then E_c n1 n2 n3 sd f b 2 v else 0) = 6 := by
    have h : E_S (fun v => (if sd v ≠ b ∧ f v ≠ none then E_c n1 n2 n3 sd f b 0 v else 0)
        + (if sd v ≠ b ∧ f v ≠ none then E_c n1 n2 n3 sd f b 1 v else 0)
        + (if sd v ≠ b ∧ f v ≠ none then E_c n1 n2 n3 sd f b 2 v else 0)
        + (if sd v ≠ b ∧ f v ≠ none then E_p n1 n2 n3 sd f b v else 0))
        = E_S (fun v => E_yc sd f b v + E_yc sd f b v + E_yc sd f b v) :=
      E_S_congr _ _ hP4pt
    have l : E_S (fun v => (if sd v ≠ b ∧ f v ≠ none then E_c n1 n2 n3 sd f b 0 v else 0)
        + (if sd v ≠ b ∧ f v ≠ none then E_c n1 n2 n3 sd f b 1 v else 0)
        + (if sd v ≠ b ∧ f v ≠ none then E_c n1 n2 n3 sd f b 2 v else 0)
        + (if sd v ≠ b ∧ f v ≠ none then E_p n1 n2 n3 sd f b v else 0))
        = E_S (fun v => if sd v ≠ b ∧ f v ≠ none then E_c n1 n2 n3 sd f b 0 v else 0)
        + E_S (fun v => if sd v ≠ b ∧ f v ≠ none then E_c n1 n2 n3 sd f b 1 v else 0)
        + E_S (fun v => if sd v ≠ b ∧ f v ≠ none then E_c n1 n2 n3 sd f b 2 v else 0)
        + E_S (fun v => if sd v ≠ b ∧ f v ≠ none then E_p n1 n2 n3 sd f b v else 0) :=
      E_S_add4 _ _ _ _
    have r : E_S (fun v => E_yc sd f b v + E_yc sd f b v + E_yc sd f b v)
        = E_S (fun v => E_yc sd f b v) + E_S (fun v => E_yc sd f b v)
        + E_S (fun v => E_yc sd f b v) :=
      E_S_add3 _ _ _
    omega
  have hYC : (Finset.univ.filter (fun v => sd v ≠ b ∧ f v ≠ none)).card
      = E_S (fun v => E_yc sd f b v) :=
    (E_S_card (fun v => sd v ≠ b ∧ f v ≠ none)).trans
      (E_S_congr _ _ (fun v => (E_yc_eq sd f b v).symm))
  have hZ : E_S (fun v => E_yc sd f b v)
      = E_S (fun v => if sd v ≠ b ∧ f v ≠ none then E_p n1 n2 n3 sd f b v else 0)
      + E_S (fun v => if (sd v ≠ b ∧ f v ≠ none) ∧ E_p n1 n2 n3 sd f b v = 0
          then (1:ℕ) else 0) := by
    have h : E_S (fun v => E_yc sd f b v)
        = E_S (fun v => (if sd v ≠ b ∧ f v ≠ none then E_p n1 n2 n3 sd f b v else 0)
        + (if (sd v ≠ b ∧ f v ≠ none) ∧ E_p n1 n2 n3 sd f b v = 0 then (1:ℕ) else 0)) :=
      E_S_congr _ _ hZpt
    rw [E_S_add] at h
    exact h
  have hcase : E_S (fun v => E_psi sd f b v) = 0 ∨ E_S (fun v => E_psi sd f b v) = 1 := by
    omega
  have hC0 := hCs 0
  have hC1 := hCs 1
  have hC2 := hCs 2
  have hexY : ∃ y, E_ye sd f b y ≠ 0 := by
    by_contra hno
    have hz' : E_S (fun v => E_ye sd f b v) = 0 :=
      E_S_eq_zero _ (fun v => by
        by_contra h
        exact hno ⟨v, h⟩)
    omega
  clear hA hCs
  -- the key parity claim
  have key : ∃ j : Fin 3, ∀ v, sd v ≠ b →
      (E_c n1 n2 n3 sd f b j v + E_p n1 n2 n3 sd f b v) % 2 = 1 := by
    rcases hcase with hA0 | hA1
    · -- BEGIN CASEA
      -- Case A: no empty vertex on side b
      have hpsi0 : ∀ v, E_psi sd f b v = 0 := fun v => E_S_zero _ hA0 v
      have hp0 : ∀ v, E_p n1 n2 n3 sd f b v = 0 := by
        intro v
        have d := E_p_def n1 n2 n3 sd f b v
        have a1 := hpsi0 (n1 v)
        have a2 := hpsi0 (n2 v)
        have a3 := hpsi0 (n3 v)
        omega
      have hcard : (Finset.univ.filter (fun v => sd v ≠ b ∧ f v ≠ none)).card = 2 := by omega
      obtain ⟨y1, y2, hne, hCY⟩ := Finset.card_eq_two.mp hcard
      clear hcard hYC hZ
      have hWp : ∀ j : Fin 3,
          E_S (fun v => if sd v ≠ b ∧ f v ≠ none then E_c n1 n2 n3 sd f b j v else 0)
          = E_c n1 n2 n3 sd f b j y1 + E_c n1 n2 n3 sd f b j y2 := by
        intro j
        have e : ∑ v ∈ Finset.univ.filter (fun v => sd v ≠ b ∧ f v ≠ none),
            E_c n1 n2 n3 sd f b j v
            = E_S (fun v => if sd v ≠ b ∧ f v ≠ none then E_c n1 n2 n3 sd f b j v else 0) :=
          E_S_filter _ _
        rw [hCY, Finset.sum_pair hne] at e
        exact e.symm
      have hy1 : sd y1 ≠ b ∧ f y1 ≠ none := by
        have hm : y1 ∈ Finset.univ.filter (fun v => sd v ≠ b ∧ f v ≠ none) := by
          rw [hCY]; exact Finset.mem_insert_self _ _
        exact (Finset.mem_filter.mp hm).2
      have hmem : ∀ v, sd v ≠ b → f v ≠ none → v = y1 ∨ v = y2 := by
        intro v h1 h2
        have hm : v ∈ Finset.univ.filter (fun v => sd v ≠ b ∧ f v ≠ none) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, h1, h2⟩
        rw [hCY] at hm
        rcases Finset.mem_insert.mp hm with h | h
        · exact Or.inl h
        · exact Or.inr (Finset.mem_singleton.mp h)
      have q0 := hWp 0
      have q1 := hWp 1
      have q2 := hWp 2
      have q4 := hP4 y1 hy1.1
      have q5 := hp0 y1
      have hdisj :
          (E_c n1 n2 n3 sd f b 0 y1 % 2 = 1 ∧ E_c n1 n2 n3 sd f b 0 y2 % 2 = 1) ∨
          (E_c n1 n2 n3 sd f b 1 y1 % 2 = 1 ∧ E_c n1 n2 n3 sd f b 1 y2 % 2 = 1) ∨
          (E_c n1 n2 n3 sd f b 2 y1 % 2 = 1 ∧ E_c n1 n2 n3 sd f b 2 y2 % 2 = 1) := by
        omega
      have fin : ∀ j : Fin 3,
          (E_c n1 n2 n3 sd f b j y1 % 2 = 1 ∧ E_c n1 n2 n3 sd f b j y2 % 2 = 1) →
          ∀ v, sd v ≠ b → (E_c n1 n2 n3 sd f b j v + E_p n1 n2 n3 sd f b v) % 2 = 1 := by
        intro j hj v h1
        by_cases h2 : f v = none
        · exact hemp j v h1 h2
        · have c := hp0 v
          have hj1 := hj.1
          have hj2 := hj.2
          rcases hmem v h1 h2 with h | h
          · rw [h] at c ⊢
            omega
          · rw [h] at c ⊢
            omega
      rcases hdisj with h | h | h
      · exact ⟨0, fin 0 h⟩
      · exact ⟨1, fin 1 h⟩
      · exact ⟨2, fin 2 h⟩
      -- END CASEA
    · -- BEGIN CASEB
      -- Case B: exactly one empty vertex on side b
      clear hYC
      have hZ0 : E_S (fun v => if (sd v ≠ b ∧ f v ≠ none) ∧ E_p n1 n2 n3 sd f b v = 0
          then (1:ℕ) else 0) = 0 := by omega
      have hpc : ∀ v, sd v ≠ b → f v ≠ none → E_p n1 n2 n3 sd f b v ≠ 0 := by
        intro v h1 h2 h0
        have t : (if (sd v ≠ b ∧ f v ≠ none) ∧ E_p n1 n2 n3 sd f b v = 0
            then (1:ℕ) else 0) = 0 :=
          E_S_zero _ hZ0 v
        rw [if_pos (show (sd v ≠ b ∧ f v ≠ none) ∧ E_p n1 n2 n3 sd f b v = 0
          from ⟨⟨h1, h2⟩, h0⟩)] at t
        omega
      have hWz :
          E_S (fun v => if sd v ≠ b ∧ f v ≠ none then E_c n1 n2 n3 sd f b 0 v else 0) = 0 ∨
          E_S (fun v => if sd v ≠ b ∧ f v ≠ none then E_c n1 n2 n3 sd f b 1 v else 0) = 0 ∨
          E_S (fun v => if sd v ≠ b ∧ f v ≠ none then E_c n1 n2 n3 sd f b 2 v else 0) = 0 := by
        omega
      have fin : ∀ j : Fin 3,
          E_S (fun v => if sd v ≠ b ∧ f v ≠ none then E_c n1 n2 n3 sd f b j v else 0) = 0 →
          ∀ v, sd v ≠ b → (E_c n1 n2 n3 sd f b j v + E_p n1 n2 n3 sd f b v) % 2 = 1 := by
        intro j hj v h1
        by_cases h2 : f v = none
        · exact hemp j v h1 h2
        · have t : (if sd v ≠ b ∧ f v ≠ none then E_c n1 n2 n3 sd f b j v else 0) = 0 :=
            E_S_zero _ hj v
          rw [if_pos (show sd v ≠ b ∧ f v ≠ none from ⟨h1, h2⟩)] at t
          have a := hp1 v
          have c := hpc v h1 h2
          omega
      rcases hWz with h | h | h
      · exact ⟨0, fin 0 h⟩
      · exact ⟨1, fin 1 h⟩
      · exact ⟨2, fin 2 h⟩
      -- END CASEB
  obtain ⟨j, hodd⟩ := key
  clear hYCv hYEv hPs hW6 hYC hZ hC0 hC1 hC2
  -- the F₂ vector: indicator of side-b vertices coloured with a colour other than j
  have hev : ∀ v, 2 ∣ E_zn sd f b j (n1 v) + E_zn sd f b j (n2 v) + E_zn sd f b j (n3 v) := by
    intro v
    by_cases h1 : sd v = b
    · have a1 := E_zn_off sd f b j (n1 v) (sb1 v h1)
      have a2 := E_zn_off sd f b j (n2 v) (sb2 v h1)
      have a3 := E_zn_off sd f b j (n3 v) (sb3 v h1)
      omega
    · have p1 := E_part sd f b j (n1 v) (sn1 v h1)
      have p2 := E_part sd f b j (n2 v) (sn2 v h1)
      have p3 := E_part sd f b j (n3 v) (sn3 v h1)
      have o := hodd v h1
      have dc := E_c_def n1 n2 n3 sd f b j v
      have dp := E_p_def n1 n2 n3 sd f b v
      omega
  have hz : ∀ v, ((E_zn sd f b j (n1 v) : ℕ) : ZMod 2) + ((E_zn sd f b j (n2 v) : ℕ) : ZMod 2)
      + ((E_zn sd f b j (n3 v) : ℕ) : ZMod 2) = 0 := by
    intro v
    have h := (CharP.cast_eq_zero_iff (ZMod 2) 2 _).mpr (hev v)
    push_cast at h
    exact h
  have hker := ker (fun v => ((E_zn sd f b j v : ℕ) : ZMod 2)) hz
  have hzn0 : ∀ w, E_zn sd f b j w = 0 := by
    intro w
    have h : ((E_zn sd f b j w : ℕ) : ZMod 2) = 0 := hker w
    have h2 := (CharP.cast_eq_zero_iff (ZMod 2) 2 _).mp h
    have a := E_zn01 sd f b j w
    omega
  -- an empty vertex off side b exists and sees two colours other than j
  obtain ⟨y, hy⟩ := hexY
  obtain ⟨hy1, hy2⟩ := E_ye_pos sd f b y hy
  have p1 := E_part sd f b j (n1 y) (sn1 y hy1)
  have p2 := E_part sd f b j (n2 y) (sn2 y hy1)
  have p3 := E_part sd f b j (n3 y) (sn3 y hy1)
  have z1 := hzn0 (n1 y)
  have z2 := hzn0 (n2 y)
  have z3 := hzn0 (n3 y)
  have a := hCemp j y hy1 hy2
  have c := hPemp y hy1 hy2
  have dc := E_c_def n1 n2 n3 sd f b j y
  have dp := E_p_def n1 n2 n3 sd f b y
  omega

/-! ## Step 3: the adjacency matrix of P(6t,t) is injective over F₂ when t ≡ 3 (mod 6); structural facts -/

theorem K_two : ∀ x : ZMod 2, x + x = 0 := by
  decide

/-- Shift-sum operator: `(K_Q c g) i = g (i + c) + g (i - c)`. -/
def K_Q {n : ℕ} (c : ZMod n) (g : ZMod n → ZMod 2) (i : ZMod n) : ZMod 2 := g (i + c) + g (i - c)

theorem K_Q_comm {n : ℕ} (a b : ZMod n) (g : ZMod n → ZMod 2) :
    K_Q a (K_Q b g) = K_Q b (K_Q a g) := by
  funext i
  show g (i + a + b) + g (i + a - b) + (g (i - a + b) + g (i - a - b))
     = g (i + b + a) + g (i + b - a) + (g (i - b + a) + g (i - b - a))
  have e1 : g (i + b + a) = g (i + a + b) := congrArg g (by ring)
  have e2 : g (i + b - a) = g (i - a + b) := congrArg g (by ring)
  have e3 : g (i - b + a) = g (i + a - b) := congrArg g (by ring)
  have e4 : g (i - b - a) = g (i - a - b) := congrArg g (by ring)
  linear_combination (-1 : ZMod 2) * e1 - e2 - e3 - e4

theorem K_Q_cube {n : ℕ} (c : ZMod n) (h6 : c + c + c + c + c + c = 0) (g : ZMod n → ZMod 2) :
    K_Q c (K_Q c (K_Q c g)) = K_Q c g := by
  have h2 : ∀ x : ZMod 2, x + x = 0 := K_two
  funext i
  show (g (i + c + c + c) + g (i + c + c - c) + (g (i + c - c + c) + g (i + c - c - c)))
     + (g (i - c + c + c) + g (i - c + c - c) + (g (i - c - c + c) + g (i - c - c - c)))
     = g (i + c) + g (i - c)
  have e2 : g (i + c + c - c) = g (i + c) := congrArg g (by ring)
  have e3 : g (i + c - c + c) = g (i + c) := congrArg g (by ring)
  have e4 : g (i + c - c - c) = g (i - c) := congrArg g (by ring)
  have e5 : g (i - c + c + c) = g (i + c) := congrArg g (by ring)
  have e6 : g (i - c + c - c) = g (i - c) := congrArg g (by ring)
  have e7 : g (i - c - c + c) = g (i - c) := congrArg g (by ring)
  have e8 : g (i - c - c - c) = g (i + c + c + c) :=
    congrArg g (by linear_combination (-1 : ZMod n) * h6)
  linear_combination e2 + e3 + e4 + e5 + e6 + e7 + e8 + h2 (g (i + c + c + c))
    + h2 (g (i + c)) + h2 (g (i - c))

/-- If `u = Q_t (Q_1 u)` over F₂ on ZMod (6t) with t ≡ 3 (mod 6), then `u = 0`. -/
theorem K_core (t : ℕ) (ht : t % 6 = 3) (u : ZMod (6 * t) → ZMod 2)
    (hu : u = K_Q (t : ZMod (6 * t)) (K_Q 1 u)) : ∀ i, u i = 0 := by
  have h2 : ∀ x : ZMod 2, x + x = 0 := K_two
  have h6' : (6 : ZMod (6 * t)) * (t : ZMod (6 * t)) = 0 := by
    exact_mod_cast (CharP.cast_eq_zero (ZMod (6 * t)) (6 * t))
  have h6 : (t : ZMod (6 * t)) + t + t + t + t + t = 0 := by linear_combination h6'
  have h3 : u = K_Q (t : ZMod (6 * t)) (K_Q 1 (K_Q (t : ZMod (6 * t)) (K_Q 1
      (K_Q (t : ZMod (6 * t)) (K_Q 1 u))))) :=
    hu.trans (congrArg (fun g => K_Q (t : ZMod (6 * t)) (K_Q 1 g))
      (hu.trans (congrArg (fun g => K_Q (t : ZMod (6 * t)) (K_Q 1 g)) hu)))
  have hRR : u = K_Q 1 (K_Q 1 u) := by
    rw [K_Q_comm (t : ZMod (6 * t)) 1
          (K_Q (t : ZMod (6 * t)) (K_Q 1 (K_Q (t : ZMod (6 * t)) (K_Q 1 u)))),
        K_Q_comm (t : ZMod (6 * t)) 1 (K_Q (t : ZMod (6 * t)) (K_Q 1 u)),
        K_Q_comm (t : ZMod (6 * t)) 1
          (K_Q (t : ZMod (6 * t)) (K_Q (t : ZMod (6 * t)) (K_Q 1 u))),
        K_Q_cube (t : ZMod (6 * t)) h6 (K_Q 1 u), ← hu] at h3
    exact h3
  -- u i = u (i+2) + u (i-2)
  have h4 : ∀ i, u i = u (i + 2) + u (i - 2) := by
    intro i
    have e : u i = u (i + 1 + 1) + u (i + 1 - 1) + (u (i - 1 + 1) + u (i - 1 - 1)) :=
      congrFun hRR i
    have e1 : u (i + 1 + 1) = u (i + 2) := congrArg u (by ring)
    have e2 : u (i + 1 - 1) = u i := congrArg u (by ring)
    have e3 : u (i - 1 + 1) = u i := congrArg u (by ring)
    have e4 : u (i - 1 - 1) = u (i - 2) := congrArg u (by ring)
    linear_combination e + e1 + e2 + e3 + e4 + h2 (u i)
  -- period 6
  have h5 : ∀ i, u (i + 6) = u i := by
    intro i
    have a := h4 (i + 2)
    have b := h4 (i + 4)
    have e1 : u (i + 2 + 2) = u (i + 4) := congrArg u (by ring)
    have e2 : u (i + 2 - 2) = u i := congrArg u (by ring)
    have e3 : u (i + 4 + 2) = u (i + 6) := congrArg u (by ring)
    have e4 : u (i + 4 - 2) = u (i + 2) := congrArg u (by ring)
    linear_combination (-1 : ZMod 2) * a - b - e1 - e2 - e3 - e4 - h2 (u i)
  have h7 : ∀ (k : ℕ) (i : ZMod (6 * t)), u (i + 6 * (k : ZMod (6 * t))) = u i := by
    intro k
    induction k with
    | zero =>
      intro i
      exact congrArg u (by simp)
    | succ k ih =>
      intro i
      have e : u (i + 6 * ((k + 1 : ℕ) : ZMod (6 * t))) = u (i + 6 * (k : ZMod (6 * t)) + 6) :=
        congrArg u (by push_cast; ring)
      rw [e, h5, ih]
  obtain ⟨m, hm⟩ : ∃ m, t = 6 * m + 3 := ⟨t / 6, by omega⟩
  have htc : (t : ZMod (6 * t)) = 6 * (m : ZMod (6 * t)) + 3 := by
    have h : ((t : ℕ) : ZMod (6 * t)) = ((6 * m + 3 : ℕ) : ZMod (6 * t)) := by rw [← hm]
    exact_mod_cast h
  have h8 : ∀ i, u (i + (t : ZMod (6 * t))) = u (i + 3) := by
    intro i
    have e : u (i + 3 + 6 * (m : ZMod (6 * t))) = u (i + (t : ZMod (6 * t))) :=
      congrArg u (by linear_combination (-1 : ZMod (6 * t)) * htc)
    rw [← e]
    exact h7 m (i + 3)
  have h9 : ∀ i, u (i - (t : ZMod (6 * t))) = u (i + 3) := by
    intro i
    have e : u (i - (t : ZMod (6 * t)) + 6 * ((m + 1 : ℕ) : ZMod (6 * t))) = u (i + 3) :=
      congrArg u (by push_cast; linear_combination (-1 : ZMod (6 * t)) * htc)
    rw [← e]
    exact (h7 (m + 1) (i - (t : ZMod (6 * t)))).symm
  have hQ : ∀ j, K_Q (t : ZMod (6 * t)) u j = 0 := by
    intro j
    show u (j + (t : ZMod (6 * t))) + u (j - (t : ZMod (6 * t))) = 0
    rw [h8, h9]
    exact h2 _
  intro i
  have hui : u i = K_Q (t : ZMod (6 * t)) (K_Q 1 u) i := congrFun hu i
  have hcomm : K_Q (t : ZMod (6 * t)) (K_Q 1 u) i = K_Q 1 (K_Q (t : ZMod (6 * t)) u) i :=
    congrFun (K_Q_comm (t : ZMod (6 * t)) 1 u) i
  have hz0 : K_Q 1 (K_Q (t : ZMod (6 * t)) u) i = 0 := by
    show K_Q (t : ZMod (6 * t)) u (i + 1) + K_Q (t : ZMod (6 * t)) u (i - 1) = 0
    rw [hQ, hQ, add_zero]
  exact hui.trans (hcomm.trans hz0)

theorem kernel (t : ℕ) (ht : t % 6 = 3) (z : Vtx (6 * t) → ZMod 2)
    (hz : ∀ v, z (nb1 (6 * t) t v) + z (nb2 (6 * t) t v) + z (nb3 (6 * t) v) = 0) :
    ∀ v, z v = 0 := by
  have h2 : ∀ x : ZMod 2, x + x = 0 := K_two
  have hA : ∀ i : ZMod (6 * t), z (i + 1, false) + z (i - 1, false) + z (i, true) = 0 := by
    intro i
    exact hz (i, false)
  have hB : ∀ i : ZMod (6 * t), z (i + (t : ZMod (6 * t)), true)
      + z (i - (t : ZMod (6 * t)), true) + z (i, false) = 0 := by
    intro i
    exact hz (i, true)
  have hw : ∀ i : ZMod (6 * t), z (i, true) = z (i + 1, false) + z (i - 1, false) := by
    intro i
    linear_combination (-1 : ZMod 2) * hA i + h2 (z (i, true))
  have hu : (fun i : ZMod (6 * t) => z (i, false)) =
      K_Q (t : ZMod (6 * t)) (K_Q 1 (fun i : ZMod (6 * t) => z (i, false))) := by
    funext i
    show z (i, false) = (z (i + (t : ZMod (6 * t)) + 1, false)
        + z (i + (t : ZMod (6 * t)) - 1, false))
        + (z (i - (t : ZMod (6 * t)) + 1, false) + z (i - (t : ZMod (6 * t)) - 1, false))
    linear_combination (-1 : ZMod 2) * hB i + h2 (z (i, false))
      + hw (i + (t : ZMod (6 * t))) + hw (i - (t : ZMod (6 * t)))
  have hu0 : ∀ i : ZMod (6 * t), z (i, false) = 0 :=
    K_core t ht (fun i : ZMod (6 * t) => z (i, false)) hu
  intro v
  obtain ⟨i, b⟩ := v
  cases b
  · exact hu0 i
  · rw [hw i, hu0 (i + 1), hu0 (i - 1), add_zero]

/-! ### Structural facts about the neighbour maps -/

theorem nb21 (n t : ℕ) (v : Vtx n) : nb2 n t (nb1 n t v) = v := by
  obtain ⟨i, b⟩ := v
  cases b
  · show ((i + 1 - 1, false) : Vtx n) = (i, false)
    rw [show i + 1 - 1 = i by ring]
  · show ((i + (t : ZMod n) - (t : ZMod n), true) : Vtx n) = (i, true)
    rw [show i + (t : ZMod n) - (t : ZMod n) = i by ring]

theorem nb12 (n t : ℕ) (v : Vtx n) : nb1 n t (nb2 n t v) = v := by
  obtain ⟨i, b⟩ := v
  cases b
  · show ((i - 1 + 1, false) : Vtx n) = (i, false)
    rw [show i - 1 + 1 = i by ring]
  · show ((i - (t : ZMod n) + (t : ZMod n), true) : Vtx n) = (i, true)
    rw [show i - (t : ZMod n) + (t : ZMod n) = i by ring]

theorem nb33 (n : ℕ) (v : Vtx n) : nb3 n (nb3 n v) = v := by
  obtain ⟨i, b⟩ := v
  cases b <;> rfl

theorem K_two_ne (t : ℕ) (ht : t % 6 = 3) : (2 : ZMod (6 * t)) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod (6 * t)) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff (ZMod (6 * t)) (6 * t)] at h2
  have := Nat.le_of_dvd (by norm_num) h2
  omega

theorem K_tt_ne (t : ℕ) (ht : t % 6 = 3) :
    (t : ZMod (6 * t)) + (t : ZMod (6 * t)) ≠ 0 := by
  intro h
  have h2 : ((t + t : ℕ) : ZMod (6 * t)) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff (ZMod (6 * t)) (6 * t)] at h2
  have := Nat.le_of_dvd (by omega) h2
  omega

theorem nb1_ne_nb2 (t : ℕ) (ht : t % 6 = 3) (v : Vtx (6 * t)) :
    nb1 (6 * t) t v ≠ nb2 (6 * t) t v := by
  obtain ⟨i, b⟩ := v
  intro h
  cases b
  · have h1 : i + 1 = i - 1 := congrArg Prod.fst h
    exact K_two_ne t ht (by linear_combination h1)
  · have h1 : i + (t : ZMod (6 * t)) = i - (t : ZMod (6 * t)) := congrArg Prod.fst h
    exact K_tt_ne t ht (by linear_combination h1)

theorem nb1_ne_nb3 (n t : ℕ) (v : Vtx n) : nb1 n t v ≠ nb3 n v := by
  obtain ⟨i, b⟩ := v
  intro h
  cases b
  · have h2 : false = true := congrArg Prod.snd h
    exact Bool.noConfusion h2
  · have h2 : true = false := congrArg Prod.snd h
    exact Bool.noConfusion h2

theorem nb2_ne_nb3 (n t : ℕ) (v : Vtx n) : nb2 n t v ≠ nb3 n v := by
  obtain ⟨i, b⟩ := v
  intro h
  cases b
  · have h2 : false = true := congrArg Prod.snd h
    exact Bool.noConfusion h2
  · have h2 : true = false := congrArg Prod.snd h
    exact Bool.noConfusion h2

/-! ### Parity -/

theorem K_val_add (t : ℕ) (ht : t % 6 = 3) (a b : ZMod (6 * t)) :
    (a + b).val % 2 = (a.val + b.val) % 2 := by
  have : NeZero (6 * t) := ⟨by omega⟩
  rw [ZMod.val_add]
  exact Nat.mod_mod_of_dvd _ ⟨3 * t, by omega⟩

theorem K_val_one (t : ℕ) (ht : t % 6 = 3) : (1 : ZMod (6 * t)).val = 1 := by
  have : Fact (1 < 6 * t) := ⟨by omega⟩
  exact ZMod.val_one (6 * t)

theorem K_val_t (t : ℕ) (ht : t % 6 = 3) : ((t : ℕ) : ZMod (6 * t)).val = t := by
  rw [ZMod.val_natCast]
  exact Nat.mod_eq_of_lt (by omega)

theorem K_par_flip (t : ℕ) (i j : ZMod (6 * t))
    (h : j.val % 2 = (i.val + 1) % 2) : par (6 * t) j = !par (6 * t) i := by
  have h2 : i.val % 2 = 0 ∨ i.val % 2 = 1 := by omega
  rcases h2 with h2 | h2
  · have h3 : j.val % 2 = 1 := by omega
    simp [par, h3, h2]
  · have h3 : j.val % 2 = 0 := by omega
    simp [par, h3, h2]

theorem par_add_one (t : ℕ) (ht : t % 6 = 3) (i : ZMod (6 * t)) :
    par (6 * t) (i + 1) = !par (6 * t) i := by
  apply K_par_flip
  have h := K_val_add t ht i 1
  rw [K_val_one t ht] at h
  exact h

theorem par_sub_one (t : ℕ) (ht : t % 6 = 3) (i : ZMod (6 * t)) :
    par (6 * t) (i - 1) = !par (6 * t) i := by
  have h := par_add_one t ht (i - 1)
  rw [show i - 1 + 1 = i by ring] at h
  rw [h]
  generalize par (6 * t) (i - 1) = p
  cases p <;> rfl

theorem par_add_t (t : ℕ) (ht : t % 6 = 3) (i : ZMod (6 * t)) :
    par (6 * t) (i + (t : ZMod (6 * t))) = !par (6 * t) i := by
  apply K_par_flip
  have h := K_val_add t ht i (t : ZMod (6 * t))
  rw [K_val_t t ht] at h
  omega

theorem par_sub_t (t : ℕ) (ht : t % 6 = 3) (i : ZMod (6 * t)) :
    par (6 * t) (i - (t : ZMod (6 * t))) = !par (6 * t) i := by
  have h := par_add_t t ht (i - (t : ZMod (6 * t)))
  rw [show i - (t : ZMod (6 * t)) + (t : ZMod (6 * t)) = i by ring] at h
  rw [h]
  generalize par (6 * t) (i - (t : ZMod (6 * t))) = p
  cases p <;> rfl

theorem side_nb1 (t : ℕ) (ht : t % 6 = 3) (v : Vtx (6 * t)) :
    side (6 * t) (nb1 (6 * t) t v) = !side (6 * t) v := by
  obtain ⟨i, b⟩ := v
  cases b
  · show Bool.xor (par (6 * t) (i + 1)) false = !Bool.xor (par (6 * t) i) false
    rw [par_add_one t ht]
    generalize par (6 * t) i = p
    cases p <;> rfl
  · show Bool.xor (par (6 * t) (i + (t : ZMod (6 * t)))) true = !Bool.xor (par (6 * t) i) true
    rw [par_add_t t ht]
    generalize par (6 * t) i = p
    cases p <;> rfl

theorem side_nb2 (t : ℕ) (ht : t % 6 = 3) (v : Vtx (6 * t)) :
    side (6 * t) (nb2 (6 * t) t v) = !side (6 * t) v := by
  obtain ⟨i, b⟩ := v
  cases b
  · show Bool.xor (par (6 * t) (i - 1)) false = !Bool.xor (par (6 * t) i) false
    rw [par_sub_one t ht]
    generalize par (6 * t) i = p
    cases p <;> rfl
  · show Bool.xor (par (6 * t) (i - (t : ZMod (6 * t)))) true = !Bool.xor (par (6 * t) i) true
    rw [par_sub_t t ht]
    generalize par (6 * t) i = p
    cases p <;> rfl

theorem side_nb3 (n : ℕ) (v : Vtx n) : side n (nb3 n v) = !side n v := by
  obtain ⟨i, b⟩ := v
  show Bool.xor (par n i) (!b) = !Bool.xor (par n i) b
  generalize par n i = p
  cases p <;> cases b <;> rfl

/-! ## Step 2: the support lemma, at the level of indices -/

open Classical in
/-- Mark value of a spoke: 1 = X (side-false endpoint empty), 2 = Y, 0 = D (both coloured). -/
noncomputable def S_mkv (P Q : Prop) : ℕ := if P then 1 else if Q then 2 else 0

theorem S_mkv_ne_zero (P Q : Prop) : S_mkv P Q ≠ 0 ↔ P ∨ Q := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [S_mkv, hP, hQ]

theorem S_mkv_eq_one (P Q : Prop) : S_mkv P Q = 1 ↔ P := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [S_mkv, hP, hQ]

theorem S_mkv_eq_two (P Q : Prop) (h : ¬(P ∧ Q)) : S_mkv P Q = 2 ↔ Q := by
  by_cases hP : P
  · have hQ : ¬Q := fun q => h ⟨hP, q⟩
    simp [S_mkv, hP, hQ]
  · by_cases hQ : Q <;> simp [S_mkv, hP, hQ]

theorem S_mkv_congr (P Q P' Q' : Prop) (h : P ∨ Q) (h' : P' ∨ Q')
    (e : P ↔ P') : S_mkv P Q = S_mkv P' Q' := by
  by_cases hP : P
  · have hP' : P' := e.mp hP
    simp [S_mkv, hP, hP']
  · have hP' : ¬P' := fun p => hP (e.mpr p)
    have hQ : Q := h.resolve_left hP
    have hQ' : Q' := h'.resolve_left hP'
    simp [S_mkv, hP, hP', hQ, hQ']

/-- Square lemma: the indices i, i+1, i+t+1, i+t form a directed 4-cycle of the arc digraph
(even j → j±1, odd j → j±t), so if none of them is D they carry the same mark. -/
theorem S_sq (t : ℕ) (ht : t % 6 = 3) (eX eY : ZMod (6 * t) → Prop)
    (hrim : ∀ i, par (6 * t) i = false → eX i → ¬ eY (i + 1) ∧ ¬ eY (i - 1))
    (hinn : ∀ i, par (6 * t) i = true → eX i →
      ¬ eY (i + (t : ZMod (6 * t))) ∧ ¬ eY (i - (t : ZMod (6 * t))))
    (i : ZMod (6 * t))
    (h0 : eX i ∨ eY i) (h1 : eX (i + 1) ∨ eY (i + 1))
    (h2 : eX (i + (t : ZMod (6 * t))) ∨ eY (i + (t : ZMod (6 * t))))
    (h3 : eX (i + (t : ZMod (6 * t)) + 1) ∨ eY (i + (t : ZMod (6 * t)) + 1)) :
    (eX (i + 1) ↔ eX i) ∧ (eX (i + (t : ZMod (6 * t))) ↔ eX i) ∧
      (eX (i + (t : ZMod (6 * t)) + 1) ↔ eX i) := by
  have pa1 : ∀ j, par (6 * t) (j + 1) = !par (6 * t) j := par_add_one t ht
  have pat : ∀ j, par (6 * t) (j + (t : ZMod (6 * t))) = !par (6 * t) j := par_add_t t ht
  cases hp : par (6 * t) i with
  | false =>
    have A1 := hrim i hp
    have A2 := hinn (i + 1) (by simp [pa1, hp])
    have A3 := hrim (i + (t : ZMod (6 * t)) + 1) (by simp [pa1, pat, hp])
    have A4 := hinn (i + (t : ZMod (6 * t))) (by simp [pat, hp])
    have e2 : i + 1 + (t : ZMod (6 * t)) = i + (t : ZMod (6 * t)) + 1 := by ring
    have e3 : i + (t : ZMod (6 * t)) + 1 - 1 = i + (t : ZMod (6 * t)) := by ring
    have e4 : i + (t : ZMod (6 * t)) - (t : ZMod (6 * t)) = i := by ring
    rw [e2] at A2
    rw [e3] at A3
    rw [e4] at A4
    tauto
  | true =>
    have B1 := hrim (i + 1) (by simp [pa1, hp])
    have B2 := hinn i hp
    have B3 := hrim (i + (t : ZMod (6 * t))) (by simp [pat, hp])
    have B4 := hinn (i + (t : ZMod (6 * t)) + 1) (by simp [pa1, pat, hp])
    have e1 : i + 1 - 1 = i := by ring
    have e4 : i + (t : ZMod (6 * t)) + 1 - (t : ZMod (6 * t)) = i + 1 := by ring
    rw [e1] at B1
    rw [e4] at B4
    tauto

/-- Core on naturals, the two D indices at offsets 0 and s with s ≤ 3t.
`mk k` is the mark of the index at offset k (0 = D); `sq` is the square lemma. -/
theorem S_core_le (t s : ℕ) (ht : 3 ≤ t) (hs1 : 1 ≤ s) (hs2 : s ≤ 3 * t)
    (mk : ℕ → ℕ) (per : ∀ k, mk (k + 6 * t) = mk k)
    (sq : ∀ k, mk k ≠ 0 → mk (k + 1) ≠ 0 → mk (k + t) ≠ 0 → mk (k + t + 1) ≠ 0 →
      mk (k + 1) = mk k ∧ mk (k + t) = mk k ∧ mk (k + t + 1) = mk k)
    (hD : ∀ k, k < 6 * t → (mk k = 0 ↔ k = 0 ∨ k = s)) :
    ∃ c k₀, ∀ k, k < 6 * t → mk k ≠ 0 → k ≠ k₀ → mk k = c := by
  -- the zero set on [0, 12t)
  have hD2 : ∀ k, k < 12 * t → (mk k = 0 ↔ k = 0 ∨ k = s ∨ k = 6 * t ∨ k = 6 * t + s) := by
    intro k hk
    rcases Nat.lt_or_ge k (6 * t) with h | h
    · have h3 := hD k h
      omega
    · have h1 := per (k - 6 * t)
      have e : mk (k - 6 * t + 6 * t) = mk k := congrArg mk (by omega)
      have h3 := hD (k - 6 * t) (by omega)
      omega
  have nz : ∀ k, k < 12 * t → k ≠ 0 → k ≠ s → k ≠ 6 * t → k ≠ 6 * t + s → mk k ≠ 0 := by
    intro k hk h0 h1 h2 h3
    have h := hD2 k hk
    omega
  have zz : ∀ k, k < 12 * t → mk k = 0 → k = 0 ∨ k = s ∨ k = 6 * t ∨ k = 6 * t + s := by
    intro k hk h0
    exact (hD2 k hk).mp h0
  -- rim step: mk (j+1) = mk j through the square above or the square below
  have step : ∀ j, 1 ≤ j → j + 1 < 6 * t → j ≠ s → j + 1 ≠ s →
      ¬(s = 2 * t ∧ (j = t ∨ j + 1 = t)) → ¬(s + 1 = 2 * t ∧ j + 1 = t) →
      ¬(s = 2 * t + 1 ∧ j = t) → mk (j + 1) = mk j := by
    intro j hj1 hj2 hjs hjs' hb1 hb2 hb3
    have n0 : mk j ≠ 0 := nz j (by omega) (by omega) (by omega) (by omega) (by omega)
    have n1 : mk (j + 1) ≠ 0 := nz (j + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
    have key : (mk (j + t) ≠ 0 ∧ mk (j + t + 1) ≠ 0) ∨
        ((j + t = s ∨ j + t = 6 * t ∨ j + t = 6 * t + s) ∨
          (j + t + 1 = s ∨ j + t + 1 = 6 * t ∨ j + t + 1 = 6 * t + s)) := by
      by_cases u1 : mk (j + t) = 0
      · have h := zz (j + t) (by omega) u1
        right; left; omega
      · by_cases u2 : mk (j + t + 1) = 0
        · have h := zz (j + t + 1) (by omega) u2
          right; right; omega
        · left; exact ⟨u1, u2⟩
    rcases key with hU | hz
    · exact (sq j n0 n1 hU.1 hU.2).1
    · have n4 : mk (j + 5 * t) ≠ 0 :=
        nz (j + 5 * t) (by omega) (by omega) (by omega) (by omega) (by omega)
      have n5 : mk (j + 5 * t + 1) ≠ 0 :=
        nz (j + 5 * t + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      have n6 : mk (j + 5 * t + t) ≠ 0 :=
        nz (j + 5 * t + t) (by omega) (by omega) (by omega) (by omega) (by omega)
      have n7 : mk (j + 5 * t + t + 1) ≠ 0 :=
        nz (j + 5 * t + t + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      have h := sq (j + 5 * t) n4 n5 n6 n7
      have p0 := per j
      have p1 := per (j + 1)
      have e0 : mk (j + 5 * t + t) = mk (j + 6 * t) := congrArg mk (by omega)
      have e1 : mk (j + 5 * t + t + 1) = mk (j + 1 + 6 * t) := congrArg mk (by omega)
      omega
  -- chaining rim steps
  have chain' : ∀ d a, (∀ j, a ≤ j → j < a + d → mk (j + 1) = mk j) → mk (a + d) = mk a := by
    intro d
    induction d with
    | zero => intro a _; rfl
    | succ d ih =>
      intro a h
      have h1 := ih a (fun j g1 g2 => h j g1 (by omega))
      have h2 := h (a + d) (by omega) (by omega)
      have e : mk (a + (d + 1)) = mk (a + d + 1) := congrArg mk (by omega)
      omega
  have chain : ∀ a b, a ≤ b → (∀ j, a ≤ j → j < b → mk (j + 1) = mk j) → mk b = mk a := by
    intro a b hab h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    exact chain' d a h
  rcases Nat.lt_or_ge s 3 with hs3 | hs3
  · -- s = 1 or s = 2: everything except offset 1 lies on the long rim segment
    refine ⟨mk (s + 1), 1, ?_⟩
    intro k hk hk0 hk1
    have a0 := hD k hk
    have hks : s + 1 ≤ k := by omega
    exact chain (s + 1) k hks (fun j g1 g2 =>
      step j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  · obtain ⟨r, rfl⟩ : ∃ r, s = r + 2 := ⟨s - 2, by omega⟩
    -- the long rim segment B = [r+3, 6t-1] is monochromatic
    have hB : ∀ k, r + 3 ≤ k → k < 6 * t → mk k = mk (r + 3) := fun k h1 h2 =>
      chain (r + 3) k h1 (fun j g1 g2 =>
        step j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    -- link offset 1 to B through the square at 5t+1
    have L1 : mk 1 = mk (5 * t + 1) := by
      have h := sq (5 * t + 1)
        (nz _ (by omega) (by omega) (by omega) (by omega) (by omega))
        (nz _ (by omega) (by omega) (by omega) (by omega) (by omega))
        (nz _ (by omega) (by omega) (by omega) (by omega) (by omega))
        (nz _ (by omega) (by omega) (by omega) (by omega) (by omega))
      have e : mk (5 * t + 1 + t) = mk (1 + 6 * t) := congrArg mk (by omega)
      have p := per 1
      omega
    -- link offset r+1 = s-1 to B through the square at r = s-2
    have L2 : mk (r + 1) = mk (r + t + 1) := by
      have h := sq r
        (nz _ (by omega) (by omega) (by omega) (by omega) (by omega))
        (nz _ (by omega) (by omega) (by omega) (by omega) (by omega))
        (nz _ (by omega) (by omega) (by omega) (by omega) (by omega))
        (nz _ (by omega) (by omega) (by omega) (by omega) (by omega))
      omega
    have B1 := hB (5 * t + 1) (by omega) (by omega)
    have B2 := hB (r + t + 1) (by omega) (by omega)
    refine ⟨mk (r + 3), t, ?_⟩
    intro k hk hk0 hkt
    have a0 := hD k hk
    rcases Nat.lt_or_ge k (r + 2) with hkA | hkB
    · have hk1 : 1 ≤ k := by omega
      have hsplit : (k < t ∨ r + 3 < 2 * t ∨ 2 * t + 1 < r + 2 ∨ (r + 2 = 2 * t + 1 ∧ k ≤ t)) ∨
          ((t < k ∧ r + 2 = 2 * t) ∨ (t ≤ k ∧ r + 3 = 2 * t) ∨ (t < k ∧ r + 2 = 2 * t + 1)) := by
        omega
      rcases hsplit with h | h
      · have c1 := chain 1 k hk1 (fun j g1 g2 =>
          step j g1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        omega
      · have c2 := chain k (r + 1) (by omega) (fun j g1 g2 =>
          step j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        omega
    · exact hB k (by omega) hk

/-- Core on naturals for any offset s: translate by s when s > 3t. -/
theorem S_core_nat (t s : ℕ) (ht : 3 ≤ t) (hs1 : 1 ≤ s) (hs2 : s < 6 * t)
    (mk : ℕ → ℕ) (per : ∀ k, mk (k + 6 * t) = mk k)
    (sq : ∀ k, mk k ≠ 0 → mk (k + 1) ≠ 0 → mk (k + t) ≠ 0 → mk (k + t + 1) ≠ 0 →
      mk (k + 1) = mk k ∧ mk (k + t) = mk k ∧ mk (k + t + 1) = mk k)
    (hD : ∀ k, k < 6 * t → (mk k = 0 ↔ k = 0 ∨ k = s)) :
    ∃ c k₀, ∀ k, k < 6 * t → mk k ≠ 0 → k ≠ k₀ → mk k = c := by
  rcases Nat.lt_or_ge (3 * t) s with hbig | hsmall
  · have per' : ∀ k, mk (k + 6 * t + s) = mk (k + s) := by
      intro k
      have p := per (k + s)
      have e : mk (k + 6 * t + s) = mk (k + s + 6 * t) := congrArg mk (by omega)
      omega
    have sq' : ∀ k, mk (k + s) ≠ 0 → mk (k + 1 + s) ≠ 0 → mk (k + t + s) ≠ 0 →
        mk (k + t + 1 + s) ≠ 0 →
        mk (k + 1 + s) = mk (k + s) ∧ mk (k + t + s) = mk (k + s) ∧
          mk (k + t + 1 + s) = mk (k + s) := by
      intro k h0 h1 h2 h3
      have e1 : mk (k + 1 + s) = mk (k + s + 1) := congrArg mk (by omega)
      have e2 : mk (k + t + s) = mk (k + s + t) := congrArg mk (by omega)
      have e3 : mk (k + t + 1 + s) = mk (k + s + t + 1) := congrArg mk (by omega)
      have h := sq (k + s) h0 (by omega) (by omega) (by omega)
      omega
    have hD' : ∀ k, k < 6 * t → (mk (k + s) = 0 ↔ k = 0 ∨ k = 6 * t - s) := by
      intro k hk
      rcases Nat.lt_or_ge (k + s) (6 * t) with g | g
      · have h := hD (k + s) g
        omega
      · have p := per (k + s - 6 * t)
        have e : mk (k + s - 6 * t + 6 * t) = mk (k + s) := congrArg mk (by omega)
        have h := hD (k + s - 6 * t) (by omega)
        omega
    obtain ⟨c, k₀, H⟩ := S_core_le t (6 * t - s) ht (by omega) (by omega)
      (fun k => mk (k + s)) per' sq' hD'
    have H' : ∀ k, k < 6 * t → mk (k + s) ≠ 0 → k ≠ k₀ → mk (k + s) = c := H
    rcases Nat.lt_or_ge (k₀ + s) (6 * t) with q | q
    · refine ⟨c, k₀ + s, ?_⟩
      intro k hk hk0 hkk
      rcases Nat.lt_or_ge k s with g | g
      · have e : mk (k + 6 * t - s + s) = mk (k + 6 * t) := congrArg mk (by omega)
        have p := per k
        have h := H' (k + 6 * t - s) (by omega) (by omega) (by omega)
        omega
      · have e : mk (k - s + s) = mk k := congrArg mk (by omega)
        have h := H' (k - s) (by omega) (by omega) (by omega)
        omega
    · refine ⟨c, k₀ + s - 6 * t, ?_⟩
      intro k hk hk0 hkk
      rcases Nat.lt_or_ge k s with g | g
      · have e : mk (k + 6 * t - s + s) = mk (k + 6 * t) := congrArg mk (by omega)
        have p := per k
        have h := H' (k + 6 * t - s) (by omega) (by omega) (by omega)
        omega
      · have e : mk (k - s + s) = mk k := congrArg mk (by omega)
        have h := H' (k - s) (by omega) (by omega) (by omega)
        omega
  · exact S_core_le t s ht hs1 hsmall mk per sq hD

/-- Mark of the index at offset k from d. -/
noncomputable def S_mk {n : ℕ} (eX eY : ZMod n → Prop) (d : ZMod n) (k : ℕ) : ℕ :=
  S_mkv (eX (d + (k : ZMod n))) (eY (d + (k : ZMod n)))

theorem support_core (t : ℕ) (ht : t % 6 = 3) [NeZero (6 * t)]
    (eX eY : ZMod (6 * t) → Prop) [DecidablePred eX] [DecidablePred eY]
    (hxy : ∀ i, ¬(eX i ∧ eY i))
    (hrim : ∀ i, par (6 * t) i = false → eX i → ¬ eY (i + 1) ∧ ¬ eY (i - 1))
    (hinn : ∀ i, par (6 * t) i = true → eX i →
      ¬ eY (i + (t : ZMod (6 * t))) ∧ ¬ eY (i - (t : ZMod (6 * t))))
    (hD : (Finset.univ.filter (fun i => ¬ eX i ∧ ¬ eY i)).card = 2) :
    (Finset.univ.filter eX).card ≤ 1 ∨ (Finset.univ.filter eY).card ≤ 1 := by
  obtain ⟨d₁, d₂, hne, hset⟩ := Finset.card_eq_two.mp hD
  have hDmem : ∀ i, (¬ eX i ∧ ¬ eY i) ↔ (i = d₁ ∨ i = d₂) := by
    intro i
    have h := Finset.ext_iff.mp hset i
    simpa using h
  obtain ⟨s, hs_def⟩ : ∃ s, s = (d₂ - d₁).val := ⟨_, rfl⟩
  have hs1 : 1 ≤ s := by
    rw [hs_def]
    rcases Nat.eq_zero_or_pos (d₂ - d₁).val with h | h
    · exact absurd (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h)).symm hne
    · exact h
  have hs2 : s < 6 * t := by
    rw [hs_def]; exact ZMod.val_lt _
  have per : ∀ k, S_mk eX eY d₁ (k + 6 * t) = S_mk eX eY d₁ k := by
    intro k
    simp only [S_mk, Nat.cast_add, ZMod.natCast_self, add_zero]
  have sq : ∀ k, S_mk eX eY d₁ k ≠ 0 → S_mk eX eY d₁ (k + 1) ≠ 0 →
      S_mk eX eY d₁ (k + t) ≠ 0 → S_mk eX eY d₁ (k + t + 1) ≠ 0 →
      S_mk eX eY d₁ (k + 1) = S_mk eX eY d₁ k ∧ S_mk eX eY d₁ (k + t) = S_mk eX eY d₁ k ∧
        S_mk eX eY d₁ (k + t + 1) = S_mk eX eY d₁ k := by
    intro k h0 h1 h2 h3
    have c1 : d₁ + ((k + 1 : ℕ) : ZMod (6 * t)) = d₁ + (k : ZMod (6 * t)) + 1 := by
      push_cast; ring
    have c2 : d₁ + ((k + t : ℕ) : ZMod (6 * t))
        = d₁ + (k : ZMod (6 * t)) + (t : ZMod (6 * t)) := by
      push_cast; ring
    have c3 : d₁ + ((k + t + 1 : ℕ) : ZMod (6 * t))
        = d₁ + (k : ZMod (6 * t)) + (t : ZMod (6 * t)) + 1 := by
      push_cast; ring
    simp only [S_mk] at h0 h1 h2 h3 ⊢
    rw [c1] at h1
    rw [c2] at h2
    rw [c3] at h3
    rw [c1, c2, c3]
    rw [S_mkv_ne_zero] at h0 h1 h2 h3
    have H := S_sq t ht eX eY hrim hinn (d₁ + (k : ZMod (6 * t))) h0 h1 h2 h3
    exact ⟨S_mkv_congr _ _ _ _ h1 h0 H.1, S_mkv_congr _ _ _ _ h2 h0 H.2.1,
      S_mkv_congr _ _ _ _ h3 h0 H.2.2⟩
  have hDk : ∀ k, k < 6 * t → (S_mk eX eY d₁ k = 0 ↔ k = 0 ∨ k = s) := by
    intro k hk
    have hval : ((k : ℕ) : ZMod (6 * t)).val = k := ZMod.val_natCast_of_lt hk
    have nzk : S_mk eX eY d₁ k ≠ 0 ↔
        eX (d₁ + (k : ZMod (6 * t))) ∨ eY (d₁ + (k : ZMod (6 * t))) := S_mkv_ne_zero _ _
    have hm := hDmem (d₁ + (k : ZMod (6 * t)))
    have e1 : d₁ + (k : ZMod (6 * t)) = d₁ ↔ k = 0 := by
      constructor
      · intro h
        have h' : (k : ZMod (6 * t)) = 0 := by linear_combination h
        have h'' := congrArg ZMod.val h'
        rw [hval, ZMod.val_zero] at h''
        exact h''
      · intro h
        rw [h]; simp
    have e2 : d₁ + (k : ZMod (6 * t)) = d₂ ↔ k = s := by
      constructor
      · intro h
        have h' : (k : ZMod (6 * t)) = d₂ - d₁ := by linear_combination h
        have h'' := congrArg ZMod.val h'
        rw [hval] at h''
        rw [hs_def]; exact h''
      · intro h
        rw [h, hs_def, ZMod.natCast_zmod_val]; ring
    tauto
  obtain ⟨c, k₀, H⟩ := S_core_nat t s (by omega) hs1 hs2 (S_mk eX eY d₁) per sq hDk
  have hrepr : ∀ i : ZMod (6 * t), d₁ + (((i - d₁).val : ℕ) : ZMod (6 * t)) = i := by
    intro i
    rw [ZMod.natCast_zmod_val]; ring
  by_cases hc : c = 1
  · right
    rw [Finset.card_le_one]
    have key : ∀ i, eY i → i = d₁ + (k₀ : ZMod (6 * t)) := by
      intro i hi
      by_contra hne'
      have hk := ZMod.val_lt (i - d₁)
      have hv : S_mk eX eY d₁ (i - d₁).val = 2 := by
        simp only [S_mk]
        rw [hrepr i]
        exact (S_mkv_eq_two _ _ (hxy i)).mpr hi
      have hk0 : (i - d₁).val ≠ k₀ := by
        intro h
        apply hne'
        rw [← h]
        exact (hrepr i).symm
      have h := H (i - d₁).val hk (by rw [hv]; decide) hk0
      rw [hv, hc] at h
      exact absurd h (by decide)
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    rw [key a ha.2, key b hb.2]
  · left
    rw [Finset.card_le_one]
    have key : ∀ i, eX i → i = d₁ + (k₀ : ZMod (6 * t)) := by
      intro i hi
      by_contra hne'
      have hk := ZMod.val_lt (i - d₁)
      have hv : S_mk eX eY d₁ (i - d₁).val = 1 := by
        simp only [S_mk]
        rw [hrepr i]
        exact (S_mkv_eq_one _ _).mpr hi
      have hk0 : (i - d₁).val ≠ k₀ := by
        intro h
        apply hne'
        rw [← h]
        exact (hrepr i).symm
      have h := H (i - d₁).val hk (by rw [hv]; decide) hk0
      rw [hv] at h
      exact hc h.symm
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    rw [key a ha.2, key b hb.2]

/-! ## Steps 0 and 1 (basic facts and the reduction to weight 6t + 2), and the main theorem -/

theorem G_two_cover (a b : Option (Fin 3)) (h : ∀ c : Fin 3, a = some c ∨ b = some c) : False := by
  rcases h 0 with h0 | h0 <;> rcases h 1 with h1 | h1 <;> rcases h 2 with h2 | h2 <;>
  first
    | exact absurd (Option.some.inj (h0.symm.trans h1)) (by decide)
    | exact absurd (Option.some.inj (h0.symm.trans h2)) (by decide)
    | exact absurd (Option.some.inj (h1.symm.trans h2)) (by decide)

theorem G_three_cover (a b c : Option (Fin 3))
    (h : ∀ col : Fin 3, a = some col ∨ b = some col ∨ c = some col) :
    a ≠ none ∧ b ≠ none ∧ c ≠ none := by
  refine ⟨?_, ?_, ?_⟩
  · intro ha
    refine G_two_cover b c (fun col => ?_)
    rcases h col with h1 | h1 | h1
    · rw [ha] at h1; exact absurd h1.symm (Option.some_ne_none col)
    · exact Or.inl h1
    · exact Or.inr h1
  · intro hb
    refine G_two_cover a c (fun col => ?_)
    rcases h col with h1 | h1 | h1
    · exact Or.inl h1
    · rw [hb] at h1; exact absurd h1.symm (Option.some_ne_none col)
    · exact Or.inr h1
  · intro hc
    refine G_two_cover a b (fun col => ?_)
    rcases h col with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1
    · rw [hc] at h1; exact absurd h1.symm (Option.some_ne_none col)

/-- An empty vertex has three coloured neighbours. -/
theorem G_nbr {n t : ℕ} {f : Vtx n → Option (Fin 3)} (hf : Valid n t f) (v : Vtx n)
    (hv : f v = none) :
    f (nb1 n t v) ≠ none ∧ f (nb2 n t v) ≠ none ∧ f (nb3 n v) ≠ none :=
  G_three_cover _ _ _ (hf v hv)

theorem G_nb1_false (n t : ℕ) (i : ZMod n) : nb1 n t (i, false) = (i + 1, false) := by
  rfl
theorem G_nb2_false (n t : ℕ) (i : ZMod n) : nb2 n t (i, false) = (i - 1, false) := by
  rfl
theorem G_nb1_true (n t : ℕ) (i : ZMod n) : nb1 n t (i, true) = (i + (t : ZMod n), true) := by
  rfl
theorem G_nb2_true (n t : ℕ) (i : ZMod n) : nb2 n t (i, true) = (i - (t : ZMod n), true) := by
  rfl

theorem G_xor_false (a b : Bool) (h : Bool.xor a b = false) : b = a := by
  revert h; cases a <;> cases b <;> decide
theorem G_xor_true (a b : Bool) (h : Bool.xor a b = true) : b = !a := by
  revert h; cases a <;> cases b <;> decide

theorem valid_of_isRDF (n t : ℕ) (f : Vtx n → Option (Fin 3)) (hf : IsRDF n t f) :
    Valid n t f := by
  unfold Valid
  rintro ⟨i, b⟩ hv c
  obtain ⟨⟨j, b'⟩, hadj, hw⟩ := hf (i, b) hv c
  unfold Adj at hadj
  dsimp only at hadj
  rcases hadj with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · subst h1; subst h2
    rcases h3 with h | h
    · subst h; left; rw [G_nb1_false]; exact hw
    · subst h; right; left; rw [G_nb2_false, add_sub_cancel_right]; exact hw
  · subst h2
    right; right
    have hb : b' = !b := by revert h1; cases b <;> cases b' <;> decide
    subst hb; exact hw
  · subst h1; subst h2
    rcases h3 with h | h
    · subst h; left; rw [G_nb1_true]; exact hw
    · subst h; right; left; rw [G_nb2_true, add_sub_cancel_right]; exact hw

/-- Injecting the empties of one side into the indices. -/
theorem G_card_le (n : ℕ) [NeZero n] (f : Vtx n → Option (Fin 3)) (g : ZMod n → Bool) (s : Bool)
    (hg : ∀ (i : ZMod n) (b : Bool), side n (i, b) = s → b = g i) :
    (Finset.univ.filter (fun v : Vtx n => f v = none ∧ side n v = s)).card
      ≤ (Finset.univ.filter (fun i : ZMod n => f (i, g i) = none)).card := by
  have hinj : Set.InjOn (fun v : Vtx n => v.1)
      ((Finset.univ.filter (fun v : Vtx n => f v = none ∧ side n v = s) : Finset (Vtx n)) :
        Set (Vtx n)) := by
    rintro ⟨i, b⟩ hv ⟨j, c⟩ hw h
    have hv' := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
    have hw' := (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2
    have hb : b = g i := hg i b hv'.2
    have hc : c = g j := hg j c hw'.2
    have hij : i = j := h
    subst hij
    rw [hb, hc]
  have hsub : (Finset.univ.filter (fun v : Vtx n => f v = none ∧ side n v = s)).image
      (fun v : Vtx n => v.1) ⊆ Finset.univ.filter (fun i : ZMod n => f (i, g i) = none) := by
    intro i hi
    obtain ⟨⟨j, b⟩, hv, hvi⟩ := Finset.mem_image.mp hi
    have hv' := (Finset.mem_filter.mp hv).2
    have hb : b = g j := hg j b hv'.2
    have hji : j = i := hvi
    subst hji
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    show f (j, g j) = none
    rw [← hb]; exact hv'.1
  calc (Finset.univ.filter (fun v : Vtx n => f v = none ∧ side n v = s)).card
      = ((Finset.univ.filter (fun v : Vtx n => f v = none ∧ side n v = s)).image
          (fun v : Vtx n => v.1)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ _ := Finset.card_le_card hsub

/-- Exactly two spokes have both endpoints coloured when the weight is 6t+2. -/
theorem G_hD (t : ℕ) [NeZero (6 * t)] (f : Vtx (6 * t) → Option (Fin 3))
    (hxy : ∀ i, ¬(f (i, par (6 * t) i) = none ∧ f (i, !par (6 * t) i) = none))
    (hw : (Finset.univ.filter (fun v => f v ≠ none)).card = 6 * t + 2) :
    (Finset.univ.filter (fun i : ZMod (6 * t) =>
      ¬ f (i, par (6 * t) i) = none ∧ ¬ f (i, !par (6 * t) i) = none)).card = 2 := by
  have key : ∀ i : ZMod (6 * t),
      (∑ b : Bool, (if f (i, b) ≠ none then (1 : ℕ) else 0)) =
        1 + (if ¬ f (i, par (6 * t) i) = none ∧ ¬ f (i, !par (6 * t) i) = none then 1 else 0) := by
    intro i
    rw [Fintype.sum_bool]
    have h := hxy i
    cases hp : par (6 * t) i <;> rw [hp] at h <;>
      by_cases h1 : f (i, true) = none <;> by_cases h2 : f (i, false) = none <;> simp_all
  have hsum : (∑ i : ZMod (6 * t), ∑ b : Bool, (if f (i, b) ≠ none then (1 : ℕ) else 0))
      = 6 * t + 2 := by
    rw [← hw, Finset.card_filter, Fintype.sum_prod_type]
  have hsum2 : (∑ i : ZMod (6 * t), ((1 : ℕ) +
      (if ¬ f (i, par (6 * t) i) = none ∧ ¬ f (i, !par (6 * t) i) = none then 1 else 0)))
      = 6 * t + 2 := by
    rw [← hsum]
    exact Finset.sum_congr rfl (fun i _ => (key i).symm)
  rw [Finset.sum_add_distrib] at hsum2
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, mul_one] at hsum2
  rw [Finset.card_filter]
  omega

theorem support (t : ℕ) (ht : t % 6 = 3) [NeZero (6 * t)] (f : Vtx (6 * t) → Option (Fin 3))
    (hf : Valid (6 * t) t f)
    (hw : (Finset.univ.filter (fun v => f v ≠ none)).card = 6 * t + 2) :
    ∃ b : Bool, (Finset.univ.filter (fun v => f v = none ∧ side (6 * t) v = b)).card ≤ 1 := by
  have hxy : ∀ i : ZMod (6 * t),
      ¬(f (i, par (6 * t) i) = none ∧ f (i, !par (6 * t) i) = none) := by
    rintro i ⟨h1, h2⟩
    exact (G_nbr hf (i, par (6 * t) i) h1).2.2 h2
  have hrim : ∀ i : ZMod (6 * t), par (6 * t) i = false → f (i, par (6 * t) i) = none →
      ¬ f (i + 1, !par (6 * t) (i + 1)) = none ∧ ¬ f (i - 1, !par (6 * t) (i - 1)) = none := by
    intro i hp h
    rw [hp] at h
    have hn := G_nbr hf (i, false) h
    have h1 := hn.1
    have h2 := hn.2.1
    rw [G_nb1_false] at h1
    rw [G_nb2_false] at h2
    have e1 : (!par (6 * t) (i + 1)) = false := by simp [par_add_one t ht, hp]
    have e2 : (!par (6 * t) (i - 1)) = false := by simp [par_sub_one t ht, hp]
    rw [e1, e2]
    exact ⟨h1, h2⟩
  have hinn : ∀ i : ZMod (6 * t), par (6 * t) i = true → f (i, par (6 * t) i) = none →
      ¬ f (i + (t : ZMod (6 * t)), !par (6 * t) (i + (t : ZMod (6 * t)))) = none ∧
      ¬ f (i - (t : ZMod (6 * t)), !par (6 * t) (i - (t : ZMod (6 * t)))) = none := by
    intro i hp h
    rw [hp] at h
    have hn := G_nbr hf (i, true) h
    have h1 := hn.1
    have h2 := hn.2.1
    rw [G_nb1_true] at h1
    rw [G_nb2_true] at h2
    have e1 : (!par (6 * t) (i + (t : ZMod (6 * t)))) = true := by simp [par_add_t t ht, hp]
    have e2 : (!par (6 * t) (i - (t : ZMod (6 * t)))) = true := by simp [par_sub_t t ht, hp]
    rw [e1, e2]
    exact ⟨h1, h2⟩
  have hD := G_hD t f hxy hw
  rcases support_core t ht (fun i => f (i, par (6 * t) i) = none)
      (fun i => f (i, !par (6 * t) i) = none) hxy hrim hinn hD with h | h
  · exact ⟨false, le_trans
      (G_card_le (6 * t) f (par (6 * t)) false (fun i b hb => G_xor_false _ _ hb)) h⟩
  · exact ⟨true, le_trans
      (G_card_le (6 * t) f (fun i => !par (6 * t) i) true (fun i b hb => G_xor_true _ _ hb)) h⟩

theorem G_upd_ne {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) (x : α) (h : x ≠ a) :
    Function.update f a b x = f x := by
  exact Function.update_of_ne h b f

theorem G_upd_self {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) :
    Function.update f a b a = b := by
  simp

theorem G_card_vtx (t : ℕ) [NeZero (6 * t)] : Fintype.card (Vtx (6 * t)) = 2 * (6 * t) := by
  show Fintype.card (ZMod (6 * t) × Bool) = 2 * (6 * t)
  rw [Fintype.card_prod, ZMod.card, Fintype.card_bool, Nat.mul_comm]

theorem G_pad_aux (t : ℕ) (ht : t % 6 = 3) [NeZero (6 * t)] :
    ∀ k : ℕ, ∀ f : Vtx (6 * t) → Option (Fin 3), Valid (6 * t) t f →
      (Finset.univ.filter (fun v => f v ≠ none)).card + k = 6 * t + 2 →
      ∃ g : Vtx (6 * t) → Option (Fin 3), Valid (6 * t) t g ∧
        (Finset.univ.filter (fun v => g v ≠ none)).card = 6 * t + 2 := by
  intro k
  induction k with
  | zero =>
    intro f hf h
    exact ⟨f, hf, by omega⟩
  | succ k ih =>
    intro f hf h
    have hex : ∃ v0, f v0 = none := by
      by_contra hne0
      have hne : ∀ v, f v ≠ none := fun v hv => hne0 ⟨v, hv⟩
      have hall : (Finset.univ.filter (fun v => f v ≠ none)) = Finset.univ := by
        apply Finset.filter_true_of_mem
        intro v _
        exact hne v
      rw [hall, Finset.card_univ, G_card_vtx t] at h
      omega
    obtain ⟨v0, hv0⟩ := hex
    apply ih (Function.update f v0 (some 0))
    · intro v hv c
      have hvne : v ≠ v0 := by
        intro e
        rw [e, G_upd_self] at hv
        exact absurd hv (Option.some_ne_none _)
      have hfv : f v = none := by
        rw [G_upd_ne f v0 (some 0) v hvne] at hv
        exact hv
      have key : ∀ w, f w = some c → Function.update f v0 (some 0) w = some c := by
        intro w hw
        have hwne : w ≠ v0 := by
          intro e
          rw [e, hv0] at hw
          exact absurd hw.symm (Option.some_ne_none c)
        rw [G_upd_ne f v0 (some 0) w hwne]
        exact hw
      rcases hf v hfv c with h1 | h1 | h1
      · exact Or.inl (key _ h1)
      · exact Or.inr (Or.inl (key _ h1))
      · exact Or.inr (Or.inr (key _ h1))
    · have hset : (Finset.univ.filter (fun v => Function.update f v0 (some 0) v ≠ none))
          = insert v0 (Finset.univ.filter (fun v => f v ≠ none)) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hv : v = v0
        · rw [hv, G_upd_self]
          simp
        · rw [G_upd_ne f v0 (some 0) v hv]
          simp [hv]
      have hnot : v0 ∉ Finset.univ.filter (fun v => f v ≠ none) := by
        simp [hv0]
      have hins : (insert v0 (Finset.univ.filter (fun v => f v ≠ none))).card
          = (Finset.univ.filter (fun v => f v ≠ none)).card + 1 := by
        exact Finset.card_insert_of_notMem hnot
      rw [hset, hins]
      omega

/-- Padding: a valid function of weight ≤ 6t+2 can be extended to one of weight exactly 6t+2. -/
theorem pad (t : ℕ) (ht : t % 6 = 3) [NeZero (6 * t)] (f : Vtx (6 * t) → Option (Fin 3))
    (hf : Valid (6 * t) t f)
    (hw : (Finset.univ.filter (fun v => f v ≠ none)).card ≤ 6 * t + 2) :
    ∃ g : Vtx (6 * t) → Option (Fin 3), Valid (6 * t) t g ∧
      (Finset.univ.filter (fun v => g v ≠ none)).card = 6 * t + 2 :=
  G_pad_aux t ht (6 * t + 2 - (Finset.univ.filter (fun v => f v ≠ none)).card) f hf (by omega)

theorem G_ncard (n : ℕ) [NeZero n] (f : Vtx n → Option (Fin 3)) :
    Set.ncard {v | f v ≠ none} = (Finset.univ.filter (fun v => f v ≠ none)).card := by
  have hset : {v | f v ≠ none}
      = ((Finset.univ.filter (fun v => f v ≠ none) : Finset (Vtx n)) : Set (Vtx n)) := by
    ext v
    simp
  rw [hset]
  exact Set.ncard_coe_finset _

/-- **Main theorem.** For t ≡ 3 (mod 6), every singleton rainbow 3-dominating function of P(6t,t)
has weight at least 6t+3. -/
theorem singleton_rainbow3_lower_bound (t : ℕ) (ht : t % 6 = 3) (f : Vtx (6 * t) → Option (Fin 3))
    (hf : IsRDF (6 * t) t f) : 6 * t + 3 ≤ Set.ncard {v | f v ≠ none} := by
  have : NeZero (6 * t) := ⟨by omega⟩
  rw [G_ncard (6 * t) f]
  by_contra hlt
  have hle : (Finset.univ.filter (fun v => f v ≠ none)).card ≤ 6 * t + 2 := by omega
  obtain ⟨g, hg, hgw⟩ := pad t ht f (valid_of_isRDF _ _ f hf) hle
  have hN6 : 6 ≤ 6 * t := by omega
  exact endgame (nb1 (6 * t) t) (nb2 (6 * t) t) (nb3 (6 * t)) (side (6 * t))
    (nb21 (6 * t) t) (nb12 (6 * t) t) (nb33 (6 * t))
    (nb1_ne_nb2 t ht) (nb1_ne_nb3 (6 * t) t) (nb2_ne_nb3 (6 * t) t)
    (side_nb1 t ht) (side_nb2 t ht) (side_nb3 (6 * t))
    (6 * t) (G_card_vtx t) (Dvd.intro (2 * t) (by ring)) hN6 (kernel t ht) g hg hgw (support t ht g hg hgw)

end RainbowPetersen
