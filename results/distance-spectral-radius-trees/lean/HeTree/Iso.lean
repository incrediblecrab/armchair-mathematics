import HeTree.CompleteTree

/-! # From a breadth-first order to the complete Δ-ary tree (He, proof of Theorem 1) -/

open Finset Matrix

set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-! ### From a breadth-first order to the complete Δ-ary tree (He, Theorem 1, last step of the proof) -/

namespace HeTree


/-- An injective `pos : Fin n → ℕ` with values below `n` lists the vertices: exactly `k` of them
have position below `k`, for `k ≤ n`. -/
theorem count_lt {n : ℕ} (pos : Fin n → ℕ) (hinj : Function.Injective pos) (hlt : ∀ a, pos a < n)
    {k : ℕ} (hk : k ≤ n) : (univ.filter fun b : Fin n => pos b < k).card = k := by
  have hsurj : ∀ j, j < n → ∃ b, pos b = j := by
    intro j hj
    have hφ : Function.Injective (fun a : Fin n => (⟨pos a, hlt a⟩ : Fin n)) := by
      intro a b hab
      exact hinj (congrArg Fin.val hab)
    obtain ⟨b, hb⟩ := (Finite.injective_iff_surjective.mp hφ) ⟨j, hj⟩
    exact ⟨b, congrArg Fin.val hb⟩
  have himg : (univ.filter fun b : Fin n => pos b < k).image pos = Finset.range k := by
    ext j
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact hb
    · intro hj
      obtain ⟨b, hb⟩ := hsurj j (by omega)
      exact ⟨b, by omega, hb⟩
  rw [← Finset.card_image_of_injective _ hinj, himg, Finset.card_range]

/-- The counting step: in a breadth-first list in which every vertex listed before a parent is
saturated (`Δ` child slots at the root, `Δ - 1` elsewhere), the parent of the vertex in position
`j ≥ 1` sits in position `(j - 2) / (Δ - 1)`. -/
theorem parent_formula {n Δ : ℕ} (hΔ : 2 ≤ Δ) (r : Fin n) (par : Fin n → Fin n)
    (pos : Fin n → ℕ) (hinj : Function.Injective pos) (hlt : ∀ a, pos a < n) (h0 : pos r = 0)
    (hpp : ∀ a, a ≠ r → pos (par a) < pos a)
    (hmono : ∀ a b, a ≠ r → b ≠ r → pos a < pos b → pos (par a) ≤ pos (par b))
    (c : Fin n → ℕ)
    (hcdef : ∀ w, c w = (univ.filter fun b : Fin n => b ≠ r ∧ par b = w).card)
    (hc : ∀ w, c w + (if w = r then 0 else 1) ≤ Δ)
    (hsat : ∀ w a, a ≠ r → pos w < pos (par a) → c w + (if w = r then 0 else 1) = Δ)
    (a : Fin n) (ha : a ≠ r) : pos (par a) = (pos a - 2) / (Δ - 1) := by
  -- the number of non-root vertices whose parent is listed before position `k`
  have hN : ∀ k : ℕ, (univ.filter fun b : Fin n => b ≠ r ∧ pos (par b) < k).card
      = ∑ w ∈ univ.filter (fun w : Fin n => pos w < k), c w := by
    intro k
    have hfib := Finset.card_eq_sum_card_fiberwise (f := par)
      (s := univ.filter fun b : Fin n => b ≠ r ∧ pos (par b) < k)
      (t := univ.filter fun w : Fin n => pos w < k)
      (fun b hb => by
        simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, mem_filter, mem_univ,
          true_and] at hb ⊢
        exact hb.2)
    rw [hfib]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [hcdef w]
    refine congrArg Finset.card ?_
    ext b
    simp only [mem_filter, mem_univ, true_and] at hw ⊢
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, by rw [h2]; exact hw⟩, h2⟩
  have hS : ∀ k : ℕ, k ≤ n → (univ.filter fun w : Fin n => pos w < k).card = k :=
    fun k hk => count_lt pos hinj hlt hk
  have hposr : ∀ b, pos b = 0 → b = r := fun b h => hinj (h.trans h0.symm)
  have hi := hpp a ha
  have han := hlt a
  -- lower bound: the root and all vertices with an earlier parent come before `a`
  have hlow : (univ.filter fun b : Fin n => b ≠ r ∧ pos (par b) < pos (par a)).card + 1
      ≤ pos a := by
    have hsub : insert r (univ.filter fun b : Fin n => b ≠ r ∧ pos (par b) < pos (par a))
        ⊆ univ.filter fun b : Fin n => pos b < pos a := by
      intro b hb
      simp only [mem_insert, mem_filter, mem_univ, true_and] at hb ⊢
      rcases hb with hbr | ⟨hbr, hb2⟩
      · rw [hbr]; omega
      · by_contra hcon
        have hle : pos a ≤ pos b := by omega
        rcases Nat.eq_or_lt_of_le hle with heq | hlt'
        · have e : pos (par a) = pos (par b) := by rw [hinj heq]
          omega
        · have h1 := hmono a b ha hbr hlt'
          omega
    have hnot : r ∉ univ.filter fun b : Fin n => b ≠ r ∧ pos (par b) < pos (par a) := by
      simp
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot, hS (pos a) (by omega)] at hcard
    exact hcard
  -- upper bound: everything up to `a` is the root or has parent at most the parent of `a`
  have hupp : pos a
      ≤ (univ.filter fun b : Fin n => b ≠ r ∧ pos (par b) < pos (par a) + 1).card := by
    have hsub : (univ.filter fun b : Fin n => pos b < pos a + 1)
        ⊆ insert r (univ.filter fun b : Fin n => b ≠ r ∧ pos (par b) < pos (par a) + 1) := by
      intro b hb
      simp only [mem_insert, mem_filter, mem_univ, true_and] at hb ⊢
      by_cases hbr : b = r
      · exact Or.inl hbr
      · refine Or.inr ⟨hbr, ?_⟩
        have hle : pos b ≤ pos a := by omega
        rcases Nat.eq_or_lt_of_le hle with heq | hlt'
        · have e : pos (par b) = pos (par a) := by rw [hinj heq]
          omega
        · have h1 := hmono b a hbr ha hlt'
          omega
    have hnot : r ∉ univ.filter fun b : Fin n => b ≠ r ∧ pos (par b) < pos (par a) + 1 := by
      simp
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot, hS (pos a + 1) (by omega)] at hcard
    omega
  -- the initial segment up to the parent of `a`
  have hins : (univ.filter fun w : Fin n => pos w < pos (par a) + 1)
      = insert (par a) (univ.filter fun w : Fin n => pos w < pos (par a)) := by
    ext w
    simp only [mem_insert, mem_filter, mem_univ, true_and]
    constructor
    · intro h
      have hle : pos w ≤ pos (par a) := by omega
      rcases Nat.eq_or_lt_of_le hle with heq | hlt'
      · exact Or.inl (hinj heq)
      · exact Or.inr hlt'
    · rintro (h | h)
      · rw [h]; omega
      · omega
  have hpnot : par a ∉ univ.filter fun w : Fin n => pos w < pos (par a) := by simp
  have hNi := hN (pos (par a))
  have hNi1 := hN (pos (par a) + 1)
  rw [hins, Finset.sum_insert hpnot] at hNi1
  have hsat' : ∀ w ∈ univ.filter (fun w : Fin n => pos w < pos (par a)),
      c w + (if w = r then 0 else 1) = Δ := by
    intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw
    exact hsat w a ha hw
  have hsum : ∑ w ∈ univ.filter (fun w : Fin n => pos w < pos (par a)),
      (c w + (if w = r then 0 else 1)) = pos (par a) * Δ := by
    rw [Finset.sum_congr rfl hsat', Finset.sum_const, hS (pos (par a)) (by omega), smul_eq_mul]
  have hind : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      ∑ w ∈ univ.filter (fun w : Fin n => pos w < k), (if w = r then 0 else 1) + 1 = k := by
    intro k hk1 hkn
    have h1 : ∀ w : Fin n, (if w = r then 0 else 1) + (if w = r then 1 else 0) = 1 := by
      intro w
      by_cases h : w = r <;> simp [h]
    have h2 : ∑ w ∈ univ.filter (fun w : Fin n => pos w < k),
        ((if w = r then 0 else 1) + (if w = r then 1 else 0)) = k := by
      rw [Finset.sum_congr rfl (fun w _ => h1 w), Finset.sum_const, hS k hkn, smul_eq_mul,
        mul_one]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at h2
    have hr : r ∈ univ.filter (fun w : Fin n => pos w < k) := by
      simp only [mem_filter, mem_univ, true_and]
      omega
    rw [if_pos hr] at h2
    exact h2
  have hcp := hc (par a)
  obtain ⟨D, hD⟩ : ∃ D, Δ = D + 1 := ⟨Δ - 1, by omega⟩
  have hD' : Δ - 1 = D := by omega
  rw [hD']
  rcases Nat.eq_zero_or_pos (pos (par a)) with hi0 | hipos
  · -- the parent is the root
    have hpr : par a = r := hposr _ hi0
    rw [if_pos hpr] at hcp
    have hempty : (univ.filter fun w : Fin n => pos w < pos (par a)) = ∅ := by
      ext w
      simp [hi0]
    rw [hempty, Finset.sum_empty] at hNi1
    rw [hi0]
    exact (Nat.div_eq_of_lt (by omega)).symm
  · -- the parent is not the root
    have hpr : par a ≠ r := by
      intro h
      rw [h, h0] at hipos
      omega
    rw [if_neg hpr] at hcp
    have hI := hind (pos (par a)) hipos (by omega)
    rw [Finset.sum_add_distrib] at hsum
    have hmul : pos (par a) * Δ = pos (par a) * D + pos (par a) := by
      rw [hD]; ring
    have hmul' : (pos (par a) + 1) * D = pos (par a) * D + D := by ring
    refine (Nat.div_eq_of_lt_le ?_ ?_).symm
    · omega
    · omega

/-- **He, Theorem 1, final step.**  A tree with degrees at most `Δ`, a breadth-first listing
`pos` of its vertices from the root `r` that is nondecreasing in `x`, and the consequence `F3` of
the branch move (no vertex of degree below `Δ` can be listed before a vertex with a child) is
isomorphic to the complete `Δ`-ary tree. -/
theorem iso_of_order {n Δ : ℕ} (hn : 3 ≤ n) (hΔ : 2 ≤ Δ) (hΔn : Δ ≤ n - 1)
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree) (hdeg : ∀ v, T.degree v ≤ Δ)
    (x : Fin n → ℝ) (r : Fin n)
    (par : Fin n → Fin n) (hpar : ∀ a, a ≠ r → T.Adj a (par a) ∧ T.dist r a = T.dist r (par a) + 1)
    (pos : Fin n → ℕ) (hinj : Function.Injective pos) (hlt : ∀ a, pos a < n) (h0 : pos r = 0)
    (hdepth : ∀ a b, T.dist r a < T.dist r b → pos a < pos b)
    (hmono : ∀ a b, a ≠ r → b ≠ r → pos a < pos b → pos (par a) ≤ pos (par b))
    (hx : ∀ a b, pos a ≤ pos b → x a ≤ x b)
    (F3 : ∀ u v z, T.Adj v z → T.dist r z = T.dist r v + 1 → u ∉ side T v z → u ≠ v →
        T.degree u < Δ → x v < x u) :
    Nonempty (T ≃g completeTree n Δ) := by
  have hcomm : ∀ a b : Fin n, T.dist a b = T.dist b a := fun a b => SimpleGraph.dist_comm
  have hpp : ∀ a, a ≠ r → pos (par a) < pos a := by
    intro a ha
    have h2 := (hpar a ha).2
    exact hdepth _ _ (by omega)
  have hposr : ∀ b, pos b = 0 → b = r := fun b h => hinj (h.trans h0.symm)
  -- a neighbour one step farther from the root is a child
  have hchild : ∀ w b, T.Adj w b → T.dist r b = T.dist r w + 1 → b ≠ r ∧ par b = w := by
    intro w b hwb hd
    have hbr : b ≠ r := by
      intro h
      rw [h, SimpleGraph.dist_self] at hd
      omega
    refine ⟨hbr, ?_⟩
    obtain ⟨h1, h2⟩ := hpar b hbr
    have h3 := hcomm (par b) r
    have h4 := hcomm b r
    have h5 := hcomm w r
    have e1 : T.dist (par b) r + 1 = T.dist b r := by omega
    have e2 : T.dist w r + 1 = T.dist b r := by omega
    exact closer_unique hT h1 hwb.symm e1 e2
  -- degree = number of children, plus one for the parent away from the root
  obtain ⟨c, hcdef⟩ : ∃ c : Fin n → ℕ,
      ∀ w, c w = (univ.filter fun b : Fin n => b ≠ r ∧ par b = w).card := ⟨_, fun _ => rfl⟩
  have hdegc : ∀ w, T.degree w = c w + (if w = r then 0 else 1) := by
    intro w
    rw [hcdef w, ← SimpleGraph.card_neighborFinset_eq_degree]
    by_cases hw : w = r
    · rw [if_pos hw, add_zero]
      refine congrArg Finset.card ?_
      ext b
      simp only [SimpleGraph.mem_neighborFinset, mem_filter, mem_univ, true_and]
      constructor
      · intro hwb
        have h1 := adj_dist hT hwb r
        have h2 : T.dist w r = 0 := by rw [hw]; exact SimpleGraph.dist_self
        have h3 := hcomm r b
        have h4 := hcomm r w
        exact hchild w b hwb (by omega)
      · rintro ⟨hbr, hpb⟩
        have h1 := (hpar b hbr).1
        rw [hpb] at h1
        exact h1.symm
    · rw [if_neg hw]
      have hset : T.neighborFinset w
          = insert (par w) (univ.filter fun b : Fin n => b ≠ r ∧ par b = w) := by
        ext b
        simp only [SimpleGraph.mem_neighborFinset, mem_insert, mem_filter, mem_univ, true_and]
        constructor
        · intro hwb
          obtain ⟨hw1, hw2⟩ := hpar w hw
          have h3 := hcomm r b
          have h4 := hcomm r w
          have h5 := hcomm r (par w)
          rcases adj_dist hT hwb r with h | h
          · left
            have e1 : T.dist b r + 1 = T.dist w r := by omega
            have e2 : T.dist (par w) r + 1 = T.dist w r := by omega
            exact closer_unique hT hwb hw1 e1 e2
          · right
            exact hchild w b hwb (by omega)
        · rintro (h | ⟨hbr, hpb⟩)
          · rw [h]; exact (hpar w hw).1
          · have h1 := (hpar b hbr).1
            rw [hpb] at h1
            exact h1.symm
      have hnot : par w ∉ univ.filter fun b : Fin n => b ≠ r ∧ par b = w := by
        simp only [mem_filter, mem_univ, true_and, not_and]
        intro hpr hpp'
        have h1 := (hpar w hw).2
        have h2 := (hpar (par w) hpr).2
        rw [hpp'] at h2
        omega
      rw [hset, Finset.card_insert_of_notMem hnot]
  -- He's use of the branch move: every vertex listed before a parent has degree `Δ`
  have hsat0 : ∀ w z, z ≠ r → pos w < pos (par z) → T.degree w = Δ := by
    intro w z hz hwv
    by_contra hne
    have hlt' : T.degree w < Δ := lt_of_le_of_ne (hdeg w) hne
    obtain ⟨h1, h2⟩ := hpar z hz
    have hwne : w ≠ par z := by
      intro h
      rw [h] at hwv
      omega
    have hrside : r ∉ side T (par z) z := by
      rw [mem_side]
      have h3 := hcomm z r
      have h4 := hcomm (par z) r
      omega
    have hside : w ∉ side T (par z) z := by
      intro hin
      have h5 := dist_through hT h1.symm hrside hin
      have h6 := hdepth (par z) w (by omega)
      omega
    have h7 := F3 w (par z) z h1.symm h2 hside hwne hlt'
    have h8 := hx w (par z) (le_of_lt hwv)
    linarith
  have hc : ∀ w, c w + (if w = r then 0 else 1) ≤ Δ := fun w => by
    rw [← hdegc w]; exact hdeg w
  have hsat : ∀ w a, a ≠ r → pos w < pos (par a) → c w + (if w = r then 0 else 1) = Δ :=
    fun w a ha h => by rw [← hdegc w]; exact hsat0 w a ha h
  have hform : ∀ a, a ≠ r → pos (par a) = (pos a - 2) / (Δ - 1) :=
    parent_formula hΔ r par pos hinj hlt h0 hpp hmono c hcdef hc hsat
  -- the listing is the isomorphism
  have hφinj : Function.Injective (fun a : Fin n => (⟨pos a, hlt a⟩ : Fin n)) := by
    intro a b hab
    exact hinj (congrArg Fin.val hab)
  have hφbij := Finite.injective_iff_bijective.mp hφinj
  refine ⟨{ toEquiv := Equiv.ofBijective _ hφbij, map_rel_iff' := ?_ }⟩
  intro a b
  show ((pos a ≠ 0 ∧ pos b = (pos a - 2) / (Δ - 1)) ∨ (pos b ≠ 0 ∧ pos a = (pos b - 2) / (Δ - 1)))
    ↔ T.Adj a b
  constructor
  · rintro (⟨ha0, hb⟩ | ⟨hb0, ha⟩)
    · have har : a ≠ r := fun h => ha0 (by rw [h]; exact h0)
      have hb' : b = par a := hinj (by rw [hb, hform a har])
      rw [hb']
      exact (hpar a har).1
    · have hbr : b ≠ r := fun h => hb0 (by rw [h]; exact h0)
      have ha' : a = par b := hinj (by rw [ha, hform b hbr])
      rw [ha']
      exact (hpar b hbr).1.symm
  · intro hab
    have h3 := hcomm r a
    have h4 := hcomm r b
    rcases adj_dist hT hab r with h | h
    · have har : a ≠ r := by
        intro h'
        rw [h', SimpleGraph.dist_self] at h
        omega
      obtain ⟨h1, h2⟩ := hpar a har
      have h5 := hcomm r (par a)
      have e1 : T.dist b r + 1 = T.dist a r := by omega
      have e2 : T.dist (par a) r + 1 = T.dist a r := by omega
      have hb' : b = par a := closer_unique hT hab h1 e1 e2
      left
      exact ⟨fun h0' => har (hposr a h0'), by rw [hb']; exact hform a har⟩
    · have hbr : b ≠ r := by
        intro h'
        rw [h', SimpleGraph.dist_self] at h
        omega
      obtain ⟨h1, h2⟩ := hpar b hbr
      have h5 := hcomm r (par b)
      have e1 : T.dist a r + 1 = T.dist b r := by omega
      have e2 : T.dist (par b) r + 1 = T.dist b r := by omega
      have ha' : a = par b := closer_unique hT hab.symm h1 e1 e2
      right
      exact ⟨fun h0' => hbr (hposr b h0'), by rw [ha']; exact hform b hbr⟩

end HeTree
