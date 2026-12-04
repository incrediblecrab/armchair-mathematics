```lean
namespace BookEntropy

theorem cube_entropy {A : Type} (F : Finset A) (w : A → ℝ) (h : A → ℕ)
    (hw : ∀ i ∈ F, 0 ≤ w i)
    (hS : 0 < ∑ i ∈ F, w i)
    (hM : 0 < ∑ i ∈ F, w i * (2:ℝ)^(h i)) :
    let S := ∑ i ∈ F, w i
    let M := ∑ i ∈ F, w i * (2:ℝ)^(h i)
    M * Real.log (M / S) ≤
      Real.log 2 * ∑ i ∈ F, (w i * (2:ℝ)^(h i)) * (h i : ℝ) := by
  let S := ∑ i ∈ F, w i
  let v (i : A) := (2:ℝ)^(h i)
  let M := ∑ i ∈ F, w i * v i
  change M * Real.log (M / S) ≤ Real.log 2 * ∑ i ∈ F, w i * v i * (h i : ℝ)
  have hsp : 0 < S := hS
  have hmp : 0 < M := hM
  have hp (i : A) : 0 < v i := by dsimp [v]; positivity
  have hlog (i : A) : Real.log (v i) = (h i : ℝ) * Real.log 2 :=
    Real.log_pow _ _
  have aux (i : A) (hi : i ∈ F) :
      w i * v i * Real.log (M / S) - Real.log 2 * (w i * v i * (h i : ℝ)) ≤
        w i * (M / S) - w i * v i := by
    have hh := Real.log_le_sub_one_of_pos (div_pos (div_pos hmp hsp) (hp i))
    rw [Real.log_div (div_pos hmp hsp).ne' (hp i).ne', hlog] at hh
    have hm := mul_le_mul_of_nonneg_left hh (mul_nonneg (hw i hi) (hp i).le)
    calc
      _ = (w i * v i) * (Real.log (M / S) - (h i : ℝ) * Real.log 2) := by ring
      _ ≤ _ := hm
      _ = _ := by field_simp [(hp i).ne', hsp.ne'] <;> ring
  have hs := Finset.sum_le_sum aux
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, ← Finset.sum_mul] at hs
  change M * Real.log (M / S) - Real.log 2 * (∑ i ∈ F, w i * v i * (h i : ℝ)) ≤
    S * (M / S) - M at hs
  have he : S * (M / S) = M := by field_simp
  linarith

theorem entropy_gap (S M K q : ℝ) (hS : 0 < S) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hq : 1 < q) (hs : q^2 * S ≤ 1) (he : M * Real.log (M/S) ≤ K) :
    M ≤ max (1/q) (K / Real.log q) := by
  by_cases hm : M ≤ 1/q
  · exact hm.trans (le_max_left _ _)
  · apply le_trans _ (le_max_right _ _)
    apply (le_div_iff₀ (Real.log_pos hq)).mpr
    have hqp : 0 < q := by linarith
    have hsq : q * S ≤ 1/q := by
      apply (le_div_iff₀ hqp).mpr
      nlinarith only [hs]
    have hratio : q ≤ M/S := (le_div_iff₀ hS).mpr (hsq.trans (le_of_not_ge hm))
    exact (mul_le_mul_of_nonneg_left (Real.log_le_log hqp hratio) hM).trans he

theorem subset_size_sum {V : Type} (W : Finset V) :
    (∑ K ∈ W.powerset, 2 * K.card) = 2^W.card * W.card := by
  classical
  induction W using Finset.induction_on with
  | empty => simp
  | @insert x W hx ih =>
    have hn (K : Finset V) (hk : K ∈ W.powerset) : x ∉ K :=
      fun h => hx (Finset.mem_powerset.mp hk h)
    have hd : Disjoint W.powerset (W.powerset.image (insert x)) := by
      apply Finset.disjoint_left.mpr
      intro K hk hi
      obtain ⟨J,_,rfl⟩ := Finset.mem_image.mp hi
      exact hn _ hk (Finset.mem_insert_self _ _)
    have he : (insert x W).powerset = W.powerset ∪ W.powerset.image (insert x) := by
      ext K
      constructor
      · intro hk
        have hsub := Finset.mem_powerset.mp hk
        by_cases h : x ∈ K
        · apply Finset.mem_union_right
          refine Finset.mem_image.mpr ⟨K.erase x, Finset.mem_powerset.mpr ?_, Finset.insert_erase h⟩
          intro y hy
          obtain ⟨hne,hyK⟩ := Finset.mem_erase.mp hy
          exact (Finset.mem_insert.mp (hsub hyK)).resolve_left hne
        · exact Finset.mem_union_left _ (Finset.mem_powerset.mpr (fun y hy =>
            (Finset.mem_insert.mp (hsub hy)).resolve_left (fun e => h (e ▸ hy))))
      · intro hk
        apply Finset.mem_powerset.mpr
        rcases Finset.mem_union.mp hk with h | h
        · exact (Finset.mem_powerset.mp h).trans (Finset.subset_insert _ _)
        · obtain ⟨J,hj,rfl⟩ := Finset.mem_image.mp h
          exact Finset.insert_subset_insert _ (Finset.mem_powerset.mp hj)
    have inj : Set.InjOn (insert x) (↑W.powerset : Set (Finset V)) := by
      intro A hA B hB hab
      simpa [hn A hA, hn B hB] using congrArg (fun J : Finset V => J.erase x) hab
    rw [he, Finset.sum_union hd, Finset.sum_image inj, ih, Finset.card_insert_of_notMem hx]
    have hs : (∑ K ∈ W.powerset, 2 * (insert x K).card) =
        ∑ K ∈ W.powerset, (2*K.card + 2) := by
      apply Finset.sum_congr rfl
      intro K hk
      rw [Finset.card_insert_of_notMem (hn K hk)]
      ring
    rw [hs, Finset.sum_add_distrib, ih, pow_succ]
    simp <;> ring

theorem endpoint_signature {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V) (u v : V) (hv : v ∉ I) :
    let C := Finset.univ.filter (fun y => G.Adj u y ∧ G.Adj v y)
    (∀ y ∈ I \ insert u (insert v C), ¬ G.Adj u y) ↔
      I.filter (G.Adj u) ⊆ I.filter (G.Adj v) := by
  classical
  dsimp only
  constructor
  · intro h y hy
    obtain ⟨hi,hu⟩ := Finset.mem_filter.mp hy
    refine Finset.mem_filter.mpr ⟨hi, ?_⟩
    by_contra hn
    have hyu : y ≠ u := hu.ne.symm
    have hyv : y ≠ v := fun e => hv (e ▸ hi)
    exact h y (Finset.mem_sdiff.mpr ⟨hi, by simp [hyu, hyv, hn]⟩) hu
  · intro h y hy hu
    obtain ⟨hi,hn⟩ := Finset.mem_sdiff.mp hy
    have h' := (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨hi,hu⟩))).2
    exact hn (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, h'⟩)))

end BookEntropy
```
