```lean
namespace ParentPatternCuts

open _root_.Problem.Problem.PooledGlue (Glues glues_iff_global weights_of_no_glue)
open _root_.Problem.Problem (signedNeighbor good_of_blowup_dual)

private theorem skew_row_min {V : Type} (M : Matrix V V ℤ)
    (hM : ∀ i j, M i j = -M j i) (s : Finset V) (hs : s.Nonempty)
    (x : V → ℤ) (hx : ∀ i, 0 ≤ x i) :
    ∃ i ∈ s, (∑ j ∈ s, M i j * x j) ≤ 0 := by
  classical
  by_contra! bad
  have skew_sum : (∑ i ∈ s, x i * (∑ j ∈ s, M i j * x j)) =
      -(∑ i ∈ s, x i * (∑ j ∈ s, M i j * x j)) := by
    calc
      _ = ∑ j ∈ s, ∑ i ∈ s, x i * (M i j * x j) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_comm
      _ = ∑ j ∈ s, ∑ i ∈ s, -(x j * (M j i * x i)) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        rw [hM i j]
        ring
      _ = _ := by simp only [Finset.mul_sum, Finset.sum_neg_distrib]
  by_cases hp : ∃ i ∈ s, 0 < x i
  · obtain ⟨i, hi, hxi⟩ := hp
    have hpos : 0 < ∑ k ∈ s, x k * (∑ j ∈ s, M k j * x j) :=
      Finset.sum_pos' (fun k hk => mul_nonneg (hx k) (bad k hk).le)
        ⟨i, hi, mul_pos hxi (bad i hi)⟩
    omega
  · obtain ⟨i, hi⟩ := hs
    have hz (j : V) (hj : j ∈ s) : x j = 0 :=
      le_antisymm (le_of_not_gt fun h => hp ⟨j, hj, h⟩) (hx j)
    have he : (∑ j ∈ s, M i j * x j) = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hz j hj, mul_zero]
    exact (not_lt_of_ge he.le) (bad i hi)

private theorem skew_glues_bounded (n : ℕ) :
    ∀ (V : Type) [Fintype V] [Nonempty V], Fintype.card V ≤ n →
      ∀ M : Matrix V V ℤ, (∀ i j, M i j = -M j i) → Glues M := by
  induction n with
  | zero =>
    intro V _ _ hn
    exact (not_lt_of_ge hn (Fintype.card_pos : 0 < Fintype.card V)).elim
  | succ n ih =>
    intro V _ _ hn M hM
    classical
    have rows (i : V) : ∃ y : V → ℤ, (∀ k, 0 ≤ y k) ∧ (∃ k, 0 < y k) ∧
        ∀ j, j ≠ i → (∑ k, y k * M k j) ≤ 0 := by
      by_cases h : ∃ k : V, k ≠ i
      · obtain ⟨k, hk⟩ := h
        let W := {t : V // t ≠ i}
        letI : Nonempty W := ⟨⟨k, hk⟩⟩
        have hns : ¬ Function.Surjective (fun t : W => t.val) := by
          intro hsur
          obtain ⟨t, ht⟩ := hsur i
          exact t.property ht
        have hsmall : Fintype.card W < Fintype.card V :=
          Fintype.card_lt_of_injective_not_surjective _ Subtype.val_injective hns
        let N : Matrix W W ℤ := fun a b => M a.val b.val
        obtain ⟨w, hw, ⟨a, ha⟩, hd⟩ :=
          ih W (by omega) N (fun u v => hM u.val v.val)
        let y (v : V) := ∑ t : W, if t.val = v then w t else 0
        have nn (t : W) (v : V) : 0 ≤ (if t.val = v then w t else 0) := by
          split
          · exact hw t
          · exact le_rfl
        refine ⟨y, fun v => Finset.sum_nonneg (fun t _ => nn t v), ?_, ?_⟩
        · refine ⟨a.val, ha.trans_le ?_⟩
          have hb := Finset.single_le_sum (s := Finset.univ)
            (f := fun t : W => if t.val = a.val then w t else 0)
            (fun t _ => nn t a.val) (Finset.mem_univ a)
          simpa [y] using hb
        · intro j hj
          calc
            (∑ k, y k * M k j) =
                ∑ t : W, ∑ k : V, (if t.val = k then w t else 0) * M k j := by
                  simp only [y, Finset.sum_mul]
                  exact Finset.sum_comm
            _ = ∑ t : W, w t * M t.val j := by simp [ite_mul]
            _ ≤ 0 := hd (⟨j, hj⟩ : W)
      · exact ⟨fun _ => 1, fun _ => zero_le_one, ⟨i, zero_lt_one⟩,
          fun j hj => (h ⟨j, hj⟩).elim⟩
    choose y hy hp ho using rows
    let Y : Matrix V V ℤ := fun i j => y i j
    have hoff : ∀ i j, j ≠ i → (Y * M) i j ≤ 0 := ho
    by_contra hng
    have hn' : ¬ Glues (Y * M) :=
      fun h => hng ((glues_iff_global Y M hy hp hoff).mp h)
    obtain ⟨x, d, hd, hx, he⟩ := weights_of_no_glue Y M hy hp hoff hn'
    obtain ⟨i, _, hi⟩ :=
      skew_row_min M hM Finset.univ Finset.univ_nonempty x (fun j => (hx j).le)
    change M.mulVec x i ≤ 0 at hi
    rw [he i] at hi
    exact hd.not_ge hi

theorem rectangle_weights {V : Type} [Fintype V] [Nonempty V]
    (r : V → V → Prop) (hr : IsOriented r) :
    ∃ y : V → ℤ, (∀ i, 0 ≤ y i) ∧ (∃ i, 0 < y i) ∧
      ∀ S U C : Finset V, U.Nonempty →
        (∀ a ∈ S, ∀ u ∈ U, r a u) →
        (∀ u ∈ U, ∀ a, r u a → a ∉ U → a ∈ C) →
        S.sum y ≤ C.sum y := by
  classical
  let M : Matrix V V ℤ := fun a b =>
    (if r a b then 1 else 0) - (if r b a then 1 else 0)
  have hM (i j : V) : M i j = -M j i := by dsimp only [M]; ring
  obtain ⟨y, hy, hp, hd⟩ := skew_glues_bounded (Fintype.card V) V le_rfl M hM
  refine ⟨y, hy, hp, ?_⟩
  intro S U C hU dom exits
  obtain ⟨k, hk, hmin⟩ := skew_row_min M hM U hU y hy
  have term (a : V) : (if a ∈ S then y a else 0) ≤
      y a * M a k + (if a ∈ U then M k a * y a else 0) +
        (if a ∈ C then y a else 0) := by
    by_cases hu : a ∈ U
    · have hs : a ∉ S := fun ha => hr.loopless a (dom a ha a hu)
      rw [if_neg hs, if_pos hu, hM a k]
      split_ifs <;> nlinarith only [hy a]
    · by_cases hs : a ∈ S
      · have hak := dom a hs k hk
        by_cases hc : a ∈ C <;>
          simp [hu, hs, hc, M, hak, hr.asymmetric hak] <;> linarith only [hy a]
      · by_cases hka : r k a
        · have hc := exits k hk a hka hu
          simp [hu, hs, hc, M, hka, hr.asymmetric hka]
        · by_cases hak : r a k <;> by_cases hc : a ∈ C <;>
            simp [hu, hs, hc, M, hka, hak] <;> linarith only [hy a]
  have mask (D : Finset V) (f : V → ℤ) :
      (∑ a : V, if a ∈ D then f a else 0) = D.sum f := by
    have hD : Finset.univ.filter (fun a => a ∈ D) = D := by ext a; simp
    simp only [← Finset.sum_filter, hD]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun a _ => term a)
  simp only [Finset.sum_add_distrib, mask] at hsum
  have hcol : (∑ a : V, y a * M a k) ≤ 0 := hd k
  linarith only [hsum, hmin, hcol]

theorem quasiTransitive_parent_pattern_certificate {V : Type} [Fintype V] [Nonempty V]
    (r : V → V → Prop) (hr : IsOriented r)
    (hpath : ∀ {s u t}, r s u → r u t → r s t ∨ r t s) :
    ∃ y : V → ℤ, (∀ t, 0 ≤ y t) ∧ (∃ t, 0 < y t) ∧
      ∀ (j : V) (S C : Finset V), (∀ s ∈ S, r s j) →
        (∀ t, t ∉ S → (∃ s ∈ S, r t s) → t ∈ C) →
        S.sum y ≤ C.sum y := by
  classical
  obtain ⟨y, hy, hp, cut⟩ := rectangle_weights r hr
  refine ⟨y, hy, hp, ?_⟩
  intro j S C hj hC
  let U := Finset.univ.filter (fun u => ∀ s ∈ S, r s u)
  have memU (u : V) : u ∈ U ↔ ∀ s ∈ S, r s u := by simp [U]
  apply cut S U C ⟨j, (memU j).mpr hj⟩ (fun s hs u hu => (memU u).mp hu s hs)
  intro u hu t hut htu
  have htS : t ∉ S := fun ht => hr.asymmetric ((memU u).mp hu t ht) hut
  apply hC t htS
  by_contra hn
  apply htu
  apply (memU t).mpr
  intro s hs
  exact (hpath ((memU u).mp hu s hs) hut).resolve_right (fun h => hn ⟨s, hs, h⟩)

private theorem sum_levels {I : Type} [Fintype I] (y : I → ℤ)
    (f : I → ℕ) (n : ℕ) (hf : ∀ i, f i ≤ n) :
    (∑ i, y i * (f i : ℤ)) =
      ∑ k ∈ Finset.range n, (Finset.univ.filter (fun i => k < f i)).sum y := by
  classical
  have layers (i : I) :
      (∑ k ∈ Finset.range n, if k < f i then (1 : ℤ) else 0) = f i := by
    have he : (Finset.range n).filter (fun k => k < f i) = Finset.range (f i) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨And.right, fun h => ⟨h.trans_le (hf i), h⟩⟩
    simp only [← Finset.sum_filter, he, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
  calc
    _ = ∑ i, y i * (∑ k ∈ Finset.range n, if k < f i then (1 : ℤ) else 0) := by
      simp only [layers]
    _ = ∑ k ∈ Finset.range n, ∑ i, y i * (if k < f i then (1 : ℤ) else 0) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_comm
    _ = _ := by simp only [mul_ite, mul_one, mul_zero, Finset.sum_filter]

private theorem capacity_bound {I : Type} [Fintype I]
    (r : I → I → Prop) (y : I → ℤ) (j : I)
    (cut : ∀ S C : Finset I, (∀ s ∈ S, r s j) →
        (∀ t, t ∉ S → (∃ s ∈ S, r t s) → t ∈ C) → S.sum y ≤ C.sum y)
    (a t : I → ℕ) (ha : ∀ i, 0 < a i → r i j)
    (direct : ∀ i, a i ≤ t i) (step : ∀ i k, r i k → a k ≤ t i) :
    2 * (∑ i, y i * (a i : ℤ)) ≤ ∑ i, y i * (t i : ℤ) := by
  classical
  let n := ∑ i, t i
  have ht (i : I) : t i ≤ n :=
    Finset.single_le_sum (fun k _ => Nat.zero_le (t k)) (Finset.mem_univ i)
  rw [sum_levels y a n (fun i => (direct i).trans (ht i)), sum_levels y t n ht,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  let S := Finset.univ.filter (fun i => k < a i)
  let U := Finset.univ.filter (fun i => k < t i)
  have hs (i : I) : i ∈ S ↔ k < a i := by simp [S]
  have hu (i : I) : i ∈ U ↔ k < t i := by simp [U]
  have sub : S ⊆ U := fun i hi => (hu i).mpr (((hs i).mp hi).trans_le (direct i))
  have hc : S.sum y ≤ (U \ S).sum y := by
    apply cut
    · intro s h
      exact ha s ((Nat.zero_le k).trans_lt ((hs s).mp h))
    · intro i hi h
      obtain ⟨s, hS, his⟩ := h
      exact Finset.mem_sdiff.mpr ⟨(hu i).mpr (((hs s).mp hS).trans_le (step i s his)), hi⟩
  have he : (U \ S).sum y + S.sum y = U.sum y := Finset.sum_sdiff sub
  change 2 * S.sum y ≤ U.sum y
  omega

/-- For each target `b`, the parents of `b` in fiber `k` can be matched to
distinct vertices in fiber `i` reaching `b` in one or two steps. The matching
can depend on `b`, and a transported path need not pass through fiber `k`. -/
theorem good_of_transport_quasiTransitive_fibers {I F W : Type}
    [Fintype I] [Nonempty I] [Fintype F] [Nonempty F] [Fintype W]
    (r : I → I → Prop) (hr : IsOriented r)
    (hpath : ∀ {s u t}, r s u → r u t → r s t ∨ r t s)
    (R : I × F → I × F → Prop)
    (project : ∀ {a b}, R a b → r a.1 b.1)
    (transport : ∀ i k, r i k → ∀ b : I × F, ∃ e : Equiv.Perm F,
      ∀ g, R (k,g) b → R (i,e g) b ∨ ∃ u, R (i,e g) u ∧ R u b)
    (p : W → I × F) (hp : Function.Surjective p) :
    ∃ v, (firstNeighbors (fun a b => R (p a) (p b)) v).card ≤
         (secondNeighbors (fun a b => R (p a) (p b)) v).card := by
  classical
  have hR : IsOriented R :=
    ⟨fun a h => hr.loopless a.1 (project h),
      fun {_ _} h h' => hr.asymmetric (project h) (project h')⟩
  obtain ⟨y, hy, ⟨i₀, hi₀⟩, cut⟩ := quasiTransitive_parent_pattern_certificate r hr hpath
  apply good_of_blowup_dual hR hp (fun a => y a.1) (fun a => hy a.1)
    ⟨(i₀, Classical.choice ‹Nonempty F›), hi₀⟩
  intro b
  let A (i : I) := Finset.univ.filter (fun g : F => R (i,g) b)
  let T (i : I) := Finset.univ.filter
    (fun g : F => R (i,g) b ∨ ∃ u, R (i,g) u ∧ R u b)
  have ha (i : I) (h : 0 < (A i).card) : r i b.1 := by
    obtain ⟨g, hg⟩ := Finset.card_pos.mp h
    exact project (show R (i,g) b from (Finset.mem_filter.mp hg).2)
  have direct (i : I) : (A i).card ≤ (T i).card := by
    apply Finset.card_le_card
    intro g hg
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (Finset.mem_filter.mp hg).2⟩
  have step (i k : I) (hik : r i k) : (A k).card ≤ (T i).card := by
    obtain ⟨e, he⟩ := transport i k hik b
    have sub : (A k).map e.toEmbedding ⊆ T i := by
      intro g hg
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hg
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he z (Finset.mem_filter.mp hz).2⟩
    simpa using Finset.card_le_card sub
  have bound := capacity_bound r y b.1 (cut b.1)
    (fun i => (A i).card) (fun i => (T i).card) ha direct step
  have count (s : Finset F) : (∑ g : F, if g ∈ s then (1 : ℤ) else 0) = s.card := by
    have hs : Finset.univ.filter (fun g => g ∈ s) = s := by ext g; simp
    simp only [← Finset.sum_filter, hs, Finset.sum_const, nsmul_eq_mul, mul_one]
  have total (i : I) :
      (∑ g : F, signedNeighbor R (i,g) b) =
        2 * ((A i).card : ℤ) - ((T i).card : ℤ) := by
    have term (g : F) : signedNeighbor R (i,g) b =
        2 * (if g ∈ A i then (1 : ℤ) else 0) - (if g ∈ T i then 1 else 0) := by
      by_cases h : R (i,g) b
      · simp [signedNeighbor, firstNeighbors, secondNeighbors, A, T, h] <;> norm_num
      · by_cases h₂ : ∃ u, R (i,g) u ∧ R u b
        · have hn : b ≠ (i,g) := by
            rintro rfl
            obtain ⟨u, hu, hb⟩ := h₂
            exact hR.asymmetric hu hb
          simp [signedNeighbor, firstNeighbors, secondNeighbors, A, T, h, h₂, hn]
        · have hn : ¬ ∃ (a : I) (z : F), R (i,g) (a,z) ∧ R (a,z) b := by
            rintro ⟨a, z, h₁, hzb⟩
            exact h₂ ⟨(a,z), h₁, hzb⟩
          simp [signedNeighbor, firstNeighbors, secondNeighbors, A, T, h, h₂, hn]
    simp_rw [term]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, count]
  rw [Fintype.sum_prod_type]
  change (∑ i : I, ∑ g : F, y i * signedNeighbor R (i,g) b) ≤ 0
  calc
    _ = ∑ i : I, y i * (2 * ((A i).card : ℤ) - ((T i).card : ℤ)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.mul_sum, total]
    _ = 2 * (∑ i, y i * ((A i).card : ℤ)) - ∑ i, y i * ((T i).card : ℤ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    _ ≤ 0 := sub_nonpos.mpr bound

theorem good_of_matched_quasiTransitive_fibers {I F W : Type}
    [Fintype I] [Nonempty I] [Fintype F] [Nonempty F] [Fintype W]
    (r : I → I → Prop) (hr : IsOriented r)
    (hpath : ∀ {s u t}, r s u → r u t → r s t ∨ r t s)
    (R : I × F → I × F → Prop)
    (project : ∀ {a b}, R a b → r a.1 b.1)
    (matching : ∀ i k, r i k → ∃ e : Equiv.Perm F, ∀ g, R (i,g) (k,e g))
    (p : W → I × F) (hp : Function.Surjective p) :
    ∃ v, (firstNeighbors (fun a b => R (p a) (p b)) v).card ≤
         (secondNeighbors (fun a b => R (p a) (p b)) v).card := by
  refine good_of_transport_quasiTransitive_fibers r hr hpath R @project ?_ p hp
  intro i k hik b
  obtain ⟨e, he⟩ := matching i k hik
  refine ⟨e.symm, fun g hg => Or.inr ⟨(k,g), ?_, hg⟩⟩
  simpa using he (e.symm g)

end ParentPatternCuts
```
