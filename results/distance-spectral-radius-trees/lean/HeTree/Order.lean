import HeTree.Swap

/-! # The breadth-first order (He, Section 2.2) -/

open Finset Matrix

set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-! ### The breadth-first order (He, Section 2.2, last paragraph)

A purely combinatorial lemma: from the rooted-edge inequality `F1` and the swap implication `F2`
(He's (6)), a breadth-first listing of the vertices that is nondecreasing in `x`.  The listing is
the lexicographic order on (depth, key), where the key of a vertex records, along its root path,
the digits `rank(x) * n + label`. -/

namespace HeTree

open Finset

section Order

variable {n : ℕ}

theorem ord_card_lt {α : Type*} {s t : Finset α} (hsub : s ⊆ t) {a : α} (h1 : a ∈ t)
    (h2 : a ∉ s) : s.card < t.card :=
  Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr ⟨a, h1, h2⟩)

theorem ord_lex {m p q i j : ℕ} (hi : i < m) (hj : j < m) (h : p * m + i ≤ q * m + j) :
    p ≤ q := by
  by_contra hlt
  have h1 : (q + 1) * m ≤ p * m := Nat.mul_le_mul_right m (by omega)
  have h2 : (q + 1) * m = q * m + m := by ring
  omega

/-- the rank of `x a`: the number of vertices with strictly smaller coordinate -/
noncomputable def ordRk (x : Fin n → ℝ) (a : Fin n) : ℕ := (univ.filter fun b => x b < x a).card

theorem ordRk_lt {x : Fin n → ℝ} {a b : Fin n} (h : x a < x b) : ordRk x a < ordRk x b := by
  unfold ordRk
  refine ord_card_lt (a := a) ?_ ?_ ?_
  · intro c hc
    rw [Finset.mem_filter] at hc ⊢
    exact ⟨hc.1, lt_trans hc.2 h⟩
  · rw [Finset.mem_filter]; exact ⟨Finset.mem_univ a, h⟩
  · rw [Finset.mem_filter]; exact fun hc => lt_irrefl _ hc.2

theorem ordRk_lt_n (x : Fin n → ℝ) (a : Fin n) : ordRk x a < n := by
  unfold ordRk
  refine lt_of_lt_of_eq (ord_card_lt (t := Finset.univ) (a := a) (Finset.subset_univ _)
    (Finset.mem_univ a) ?_) (by simp)
  rw [Finset.mem_filter]; exact fun hc => lt_irrefl _ hc.2

/-- the digit of a vertex: rank of its coordinate, then its label -/
noncomputable def ordDig (x : Fin n → ℝ) (a : Fin n) : ℕ := ordRk x a * n + a.val

theorem ordDig_lt (x : Fin n → ℝ) (a : Fin n) : ordDig x a < n * n := by
  have h1 := ordRk_lt_n x a
  have h2 := a.isLt
  have h3 : (ordRk x a + 1) * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
  have h4 : (ordRk x a + 1) * n = ordRk x a * n + n := by ring
  unfold ordDig
  omega

theorem ordDig_inj {x : Fin n → ℝ} {a b : Fin n} (h : ordDig x a = ordDig x b) : a = b := by
  unfold ordDig at h
  have h1 : ordRk x a ≤ ordRk x b := ord_lex a.isLt b.isLt (le_of_eq h)
  have h2 : ordRk x b ≤ ordRk x a := ord_lex b.isLt a.isLt (le_of_eq h.symm)
  have h3 : ordRk x a = ordRk x b := le_antisymm h1 h2
  rw [h3] at h
  exact Fin.ext (by omega)

theorem ordDig_le {x : Fin n → ℝ} {a b : Fin n} (h : ordDig x a ≤ ordDig x b) : x a ≤ x b := by
  unfold ordDig at h
  have h1 : ordRk x a ≤ ordRk x b := ord_lex a.isLt b.isLt h
  by_contra hlt
  have h2 := ordRk_lt (not_le.mp hlt)
  omega

/-- the key of a vertex at depth `k`: the digits along its root path, base `n * n` -/
noncomputable def ordKeyN (x : Fin n → ℝ) (par : Fin n → Fin n) : ℕ → Fin n → ℕ
  | 0, _ => 0
  | k + 1, a => ordKeyN x par k (par a) * (n * n) + ordDig x a

theorem ordKeyN_zero (x : Fin n → ℝ) (par : Fin n → Fin n) (a : Fin n) :
    ordKeyN x par 0 a = 0 := rfl

theorem ordKeyN_succ (x : Fin n → ℝ) (par : Fin n → Fin n) (k : ℕ) (a : Fin n) :
    ordKeyN x par (k + 1) a = ordKeyN x par k (par a) * (n * n) + ordDig x a := rfl

theorem ord_key_inj {T : SimpleGraph (Fin n)} (hT : T.IsTree) (x : Fin n → ℝ) (r : Fin n)
    (par : Fin n → Fin n) :
    ∀ (k : ℕ) (a b : Fin n), T.dist r a = k → T.dist r b = k →
      ordKeyN x par k a = ordKeyN x par k b → a = b := by
  intro k a b ha hb hk
  cases k with
  | zero =>
    have h1 : r = a := (hT.connected.dist_eq_zero_iff).mp ha
    have h2 : r = b := (hT.connected.dist_eq_zero_iff).mp hb
    exact h1.symm.trans h2
  | succ k =>
    rw [ordKeyN_succ, ordKeyN_succ] at hk
    have hB1 := ordDig_lt x a
    have hB2 := ordDig_lt x b
    have h1 := ord_lex hB1 hB2 (le_of_eq hk)
    have h2 := ord_lex hB2 hB1 (le_of_eq hk.symm)
    have h3 := le_antisymm h1 h2
    rw [h3] at hk
    exact ordDig_inj (x := x) (by omega)

/-- a vertex no deeper than `b` and different from `b` is outside the branch at `b` -/
theorem ord_not_side {T : SimpleGraph (Fin n)} (hT : T.IsTree) {r v b u : Fin n}
    (hvb : T.Adj v b) (hd : T.dist r b = T.dist r v + 1) (hu : T.dist r u ≤ T.dist r b)
    (hne : u ≠ b) : u ∉ side T v b := by
  intro hmem
  have hr : r ∉ side T v b := by
    rw [mem_side]
    have e1 : T.dist b r = T.dist r b := SimpleGraph.dist_comm
    have e2 : T.dist v r = T.dist r v := SimpleGraph.dist_comm
    omega
  have h := dist_through hT hvb hr hmem
  have h0 : T.dist b u = 0 := by omega
  exact hne ((hT.connected.dist_eq_zero_iff).mp h0).symm

/-- every coordinate at a smaller depth is at most every coordinate at a larger depth -/
theorem ord_S1 {T : SimpleGraph (Fin n)} (hT : T.IsTree) (x : Fin n → ℝ) (r : Fin n)
    (par : Fin n → Fin n)
    (hpar : ∀ a, a ≠ r → T.Adj a (par a) ∧ T.dist r a = T.dist r (par a) + 1)
    (F1 : ∀ v z, T.Adj v z → T.dist r z = T.dist r v + 1 → x v ≤ x z)
    (F2 : ∀ u v p q, u ≠ v → T.Adj u p → T.dist r p = T.dist r u + 1 → T.Adj v q →
        T.dist r q = T.dist r v + 1 → u ∉ side T v q → v ∉ side T u p → x u ≤ x v → x p ≤ x q) :
    ∀ (k : ℕ) (a b : Fin n), T.dist r b = k → T.dist r a < k → x a ≤ x b := by
  intro k
  induction k with
  | zero =>
    intro a b _ h
    omega
  | succ k ih =>
    intro a b hb ha
    have hbr : b ≠ r := by
      intro h
      rw [h, SimpleGraph.dist_self] at hb
      omega
    obtain ⟨hbv, hdb⟩ := hpar b hbr
    have hv : T.dist r (par b) = k := by omega
    have hvb : x (par b) ≤ x b := F1 (par b) b hbv.symm hdb
    by_cases hlt : T.dist r a < k
    · exact le_trans (ih a (par b) hv hlt) hvb
    · have hak : T.dist r a = k := by omega
      by_cases hav : a = par b
      · rw [hav]; exact hvb
      · have har : a ≠ r := by
          intro h
          have h0 : T.dist r a = 0 := by rw [h]; exact SimpleGraph.dist_self
          have h1 : T.dist r (par b) = 0 := by omega
          exact hav (h.trans ((hT.connected.dist_eq_zero_iff).mp h1))
        obtain ⟨hau, hda⟩ := hpar a har
        have huv : par a ≠ par b := by
          intro h
          rw [h] at hda
          omega
        have hxuv : x (par a) ≤ x (par b) := ih (par a) (par b) hv (by omega)
        have hs1 : par a ∉ side T (par b) b :=
          ord_not_side hT hbv.symm hdb (by omega) (fun h => by rw [h] at hda; omega)
        have hs2 : par b ∉ side T (par a) a :=
          ord_not_side hT hau.symm hda (by omega) (fun h => hav h.symm)
        exact F2 (par a) (par b) a b huv hau.symm hda hbv.symm hdb hs1 hs2 hxuv

/-- within a depth, the key order is nondecreasing in `x` -/
theorem ord_S2 {T : SimpleGraph (Fin n)} (hT : T.IsTree) (x : Fin n → ℝ) (r : Fin n)
    (par : Fin n → Fin n)
    (hpar : ∀ a, a ≠ r → T.Adj a (par a) ∧ T.dist r a = T.dist r (par a) + 1)
    (F2 : ∀ u v p q, u ≠ v → T.Adj u p → T.dist r p = T.dist r u + 1 → T.Adj v q →
        T.dist r q = T.dist r v + 1 → u ∉ side T v q → v ∉ side T u p → x u ≤ x v → x p ≤ x q) :
    ∀ (k : ℕ) (a b : Fin n), T.dist r a = k → T.dist r b = k →
      ordKeyN x par k a ≤ ordKeyN x par k b → x a ≤ x b := by
  intro k
  induction k with
  | zero =>
    intro a b ha hb _
    have h1 : r = a := (hT.connected.dist_eq_zero_iff).mp ha
    have h2 : r = b := (hT.connected.dist_eq_zero_iff).mp hb
    have h3 : a = b := h1.symm.trans h2
    exact le_of_eq (by rw [h3])
  | succ k ih =>
    intro a b ha hb hk
    have har : a ≠ r := by
      intro h
      rw [h, SimpleGraph.dist_self] at ha
      omega
    have hbr : b ≠ r := by
      intro h
      rw [h, SimpleGraph.dist_self] at hb
      omega
    obtain ⟨hau, hda⟩ := hpar a har
    obtain ⟨hbv, hdb⟩ := hpar b hbr
    rw [ordKeyN_succ, ordKeyN_succ] at hk
    have hB1 := ordDig_lt x a
    have hB2 := ordDig_lt x b
    by_cases huv : par a = par b
    · rw [huv] at hk
      exact ordDig_le (by omega)
    · have hK := ord_lex hB1 hB2 hk
      have hxuv : x (par a) ≤ x (par b) := ih (par a) (par b) (by omega) (by omega) hK
      have hs1 : par a ∉ side T (par b) b :=
        ord_not_side hT hbv.symm hdb (by omega) (fun h => by rw [h] at hda; omega)
      have hs2 : par b ∉ side T (par a) a :=
        ord_not_side hT hau.symm hda (by omega) (fun h => by rw [h] at hdb; omega)
      exact F2 (par a) (par b) a b huv hau.symm hda hbv.symm hdb hs1 hs2 hxuv

/-- the breadth-first strict order: by depth, then by key -/
def ordLt (T : SimpleGraph (Fin n)) (x : Fin n → ℝ) (r : Fin n) (par : Fin n → Fin n)
    (a b : Fin n) : Prop :=
  T.dist r a < T.dist r b ∨
    (T.dist r a = T.dist r b ∧ ordKeyN x par (T.dist r a) a < ordKeyN x par (T.dist r b) b)

theorem ordLt_irrefl {T : SimpleGraph (Fin n)} {x : Fin n → ℝ} {r : Fin n}
    {par : Fin n → Fin n} {a : Fin n} : ¬ ordLt T x r par a a := by
  unfold ordLt
  omega

theorem ordLt_trans {T : SimpleGraph (Fin n)} {x : Fin n → ℝ} {r : Fin n}
    {par : Fin n → Fin n} {a b c : Fin n} (h1 : ordLt T x r par a b)
    (h2 : ordLt T x r par b c) : ordLt T x r par a c := by
  unfold ordLt at h1 h2 ⊢
  omega

theorem ordLt_total {T : SimpleGraph (Fin n)} (hT : T.IsTree) (x : Fin n → ℝ) (r : Fin n)
    (par : Fin n → Fin n) {a b : Fin n} (hne : a ≠ b) :
    ordLt T x r par a b ∨ ordLt T x r par b a := by
  unfold ordLt
  by_contra hcon
  have hd : T.dist r a = T.dist r b := by omega
  have hk : ordKeyN x par (T.dist r a) a = ordKeyN x par (T.dist r b) b := by omega
  rw [← hd] at hk
  exact hne (ord_key_inj hT x r par _ a b rfl hd.symm hk)

open Classical in
/-- the position of a vertex in the breadth-first listing -/
noncomputable def ordPos (T : SimpleGraph (Fin n)) (x : Fin n → ℝ) (r : Fin n)
    (par : Fin n → Fin n) (a : Fin n) : ℕ :=
  (univ.filter fun b => ordLt T x r par b a).card

theorem ordPos_lt_of_lt {T : SimpleGraph (Fin n)} {x : Fin n → ℝ} {r : Fin n}
    {par : Fin n → Fin n} {a b : Fin n} (h : ordLt T x r par a b) :
    ordPos T x r par a < ordPos T x r par b := by
  unfold ordPos
  refine ord_card_lt (a := a) ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact ordLt_trans hc h
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact h
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ordLt_irrefl

theorem ordPos_lt_n (T : SimpleGraph (Fin n)) (x : Fin n → ℝ) (r : Fin n)
    (par : Fin n → Fin n) (a : Fin n) : ordPos T x r par a < n := by
  unfold ordPos
  refine lt_of_lt_of_eq (ord_card_lt (t := Finset.univ) (a := a) (Finset.subset_univ _)
    (Finset.mem_univ a) ?_) (by simp)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ordLt_irrefl

theorem ordLt_of_pos_lt {T : SimpleGraph (Fin n)} (hT : T.IsTree) {x : Fin n → ℝ} {r : Fin n}
    {par : Fin n → Fin n} {a b : Fin n} (h : ordPos T x r par a < ordPos T x r par b) :
    ordLt T x r par a b := by
  by_contra hcon
  by_cases hab : a = b
  · rw [hab] at h
    exact lt_irrefl _ h
  · rcases ordLt_total hT x r par hab with h1 | h1
    · exact hcon h1
    · have h2 := ordPos_lt_of_lt h1
      omega

/-- **Breadth-first order** (He, Section 2.2): from the rooted-edge inequality and the swap
implication (6), a listing `pos` of the vertices that starts at the root, is sorted by depth,
keeps the children of earlier parents before the children of later parents, and is nondecreasing
in `x`. -/
theorem bfs_order {n : ℕ} (T : SimpleGraph (Fin n)) (hT : T.IsTree) (x : Fin n → ℝ) (r : Fin n)
    (par : Fin n → Fin n) (hpar : ∀ a, a ≠ r → T.Adj a (par a) ∧ T.dist r a = T.dist r (par a) + 1)
    (F1 : ∀ v z, T.Adj v z → T.dist r z = T.dist r v + 1 → x v ≤ x z)
    (F2 : ∀ u v p q, u ≠ v → T.Adj u p → T.dist r p = T.dist r u + 1 → T.Adj v q →
        T.dist r q = T.dist r v + 1 → u ∉ side T v q → v ∉ side T u p → x u ≤ x v → x p ≤ x q) :
    ∃ pos : Fin n → ℕ, Function.Injective pos ∧ (∀ a, pos a < n) ∧ pos r = 0 ∧
      (∀ a b, T.dist r a < T.dist r b → pos a < pos b) ∧
      (∀ a b, a ≠ r → b ≠ r → pos a < pos b → pos (par a) ≤ pos (par b)) ∧
      (∀ a b, pos a ≤ pos b → x a ≤ x b) := by
  have hinj : Function.Injective (ordPos T x r par) := by
    intro a b hab
    by_contra hne
    rcases ordLt_total hT x r par hne with h | h
    · have h2 := ordPos_lt_of_lt h
      omega
    · have h2 := ordPos_lt_of_lt h
      omega
  refine ⟨ordPos T x r par, hinj, ordPos_lt_n T x r par, ?_, ?_, ?_, ?_⟩
  · -- the root comes first
    unfold ordPos
    simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro b _ hb
    unfold ordLt at hb
    rw [SimpleGraph.dist_self] at hb
    rcases hb with h | ⟨h1, h2⟩
    · omega
    · rw [h1] at h2
      rw [ordKeyN_zero, ordKeyN_zero] at h2
      omega
  · -- sorted by depth
    intro a b h
    have h1 : ordLt T x r par a b := by
      unfold ordLt
      exact Or.inl h
    exact ordPos_lt_of_lt h1
  · -- children of earlier parents come first
    intro a b har hbr hlt
    have h := ordLt_of_pos_lt hT hlt
    by_contra hcon
    have h2 := ordLt_of_pos_lt hT (not_le.mp hcon)
    obtain ⟨_, hda⟩ := hpar a har
    obtain ⟨_, hdb⟩ := hpar b hbr
    unfold ordLt at h h2
    rcases h with h | ⟨h1, h3⟩
    · omega
    · rw [hda, hdb, ordKeyN_succ, ordKeyN_succ] at h3
      have hK := ord_lex (ordDig_lt x a) (ordDig_lt x b) (le_of_lt h3)
      omega
  · -- nondecreasing in x
    intro a b hle
    by_cases hab : a = b
    · exact le_of_eq (by rw [hab])
    · have hlt : ordPos T x r par a < ordPos T x r par b :=
        lt_of_le_of_ne hle (fun h => hab (hinj h))
      have h := ordLt_of_pos_lt hT hlt
      unfold ordLt at h
      rcases h with h | ⟨h1, h2⟩
      · exact ord_S1 hT x r par hpar F1 F2 _ a b rfl h
      · rw [← h1] at h2
        exact ord_S2 hT x r par hpar F2 _ a b rfl h1.symm (le_of_lt h2)

end Order

end HeTree
