```lean
section TwoPartition
variable {I K A : Type} [CommSemiring A] [DecidableEq I] [DecidableEq K]

theorem two_split_product (T U : Finset K) (hu : U ⊆ T) (a b : K → A) :
    (∏ j ∈ U, a j) * (∏ j ∈ T \ U, b j) =
      ∏ j ∈ T, if j ∈ U then a j else b j := by
  classical
  have he : T.filter (· ∈ U) = U := Finset.ext fun j =>
    Finset.mem_filter.trans ⟨And.right, fun h => ⟨hu h, h⟩⟩
  have hc : T.filter (· ∉ U) = T \ U := by ext; simp
  let f (j : K) := if j ∈ U then a j else b j
  calc
    _ = (∏ j ∈ T with j ∈ U, f j) * ∏ j ∈ T with j ∉ U, f j := by
      rw [he, hc]
      congr 1
      · exact Finset.prod_congr rfl fun j hj => by simp [f, hj]
      · exact Finset.prod_congr rfl fun j hj => by simp [f, (Finset.mem_sdiff.mp hj).2]
    _ = _ := Finset.prod_filter_mul_prod_filter_not T (· ∈ U) f

theorem two_expand_product (T U : Finset K) (hu : U ⊆ T) (a b : K → A) :
    (∏ j ∈ T, if j ∈ U then a j + b j else b j) =
      ∑ t ∈ U.powerset, ∏ j ∈ T, if j ∈ t then a j else b j := by
  classical
  rw [← two_split_product T U hu (fun j => a j + b j) b, Finset.prod_add, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t ht
  have htU := Finset.mem_powerset.mp ht
  rw [two_split_product U t htU, two_split_product T U hu]
  apply Finset.prod_congr rfl
  intro j _
  by_cases hj : j ∈ U
  · simp [hj]
  · simp [hj, show j ∉ t from fun h => hj (htU h)]

theorem two_fiber_product [Fintype K] (S : Finset I) (k : I → K) (w : I → A) :
    (∏ j ∈ S.image k, ∏ i ∈ S with k i = j, w i) = ∏ i ∈ S, w i := by
  classical
  calc
    _ = ∏ j : K, ∏ i ∈ S with k i = j, w i := by
      apply Finset.prod_subset (Finset.subset_univ _)
      intro j _ hj
      have h : (S.filter fun i => k i = j) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        obtain ⟨hi, rfl⟩ := Finset.mem_filter.mp hi
        exact hj (Finset.mem_image_of_mem k hi)
      simp [h]
    _ = _ := Finset.prod_fiberwise S k w

def twoFactor (S : Finset I) (k : I → K) (U : Finset K) (on off : I → A) (j : K) : A :=
  if j ∈ U then (∏ i ∈ S with k i = j, on i) + ∏ i ∈ S with k i = j, off i
  else ∏ i ∈ S with k i = j, off i

theorem two_partition_sum [Fintype K] (S : Finset I) (k : I → K) (U : Finset K)
    (hu : U ⊆ S.image k) (G : Finset (Finset I))
    (plan : ∀ s, s ∈ G ↔ ∃ t ⊆ U, s = S.filter fun i => k i ∈ t)
    (on off : I → A) :
    (∑ s ∈ G, ∏ i ∈ S, if i ∈ s then on i else off i) =
      ∏ j ∈ S.image k, twoFactor S k U on off j := by
  classical
  let build (t : Finset K) := S.filter fun i => k i ∈ t
  have recover (t : Finset K) (ht : t ⊆ U) : (build t).image k = t := by
    ext j
    constructor
    · intro hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      exact (Finset.mem_filter.mp hi).2
    · intro hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hu (ht hj))
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hj⟩, rfl⟩
  have inv (s : Finset I) (hs : s ∈ G) : s.image k ⊆ U ∧ build (s.image k) = s := by
    obtain ⟨t, ht, rfl⟩ := (plan s).mp hs
    change (build t).image k ⊆ U ∧ build ((build t).image k) = build t
    rw [recover t ht]
    exact ⟨ht, rfl⟩
  unfold twoFactor
  rw [two_expand_product _ _ hu]
  apply Finset.sum_bij' (fun s _ => s.image k) (fun t _ => build t)
  · exact fun s hs => Finset.mem_powerset.mpr (inv s hs).1
  · exact fun t ht => (plan _).mpr ⟨t, Finset.mem_powerset.mp ht, rfl⟩
  · exact fun s hs => (inv s hs).2
  · exact fun t ht => recover t (Finset.mem_powerset.mp ht)
  · intro s hs
    let t := s.image k
    have mem (i : I) (hi : i ∈ S) : i ∈ s ↔ k i ∈ t := by
      calc
        i ∈ s ↔ i ∈ build t := by rw [(inv s hs).2]
        _ ↔ _ := by simp [build, hi]
    calc
      _ = ∏ i ∈ S, if k i ∈ t then on i else off i :=
        Finset.prod_congr rfl fun i hi => by simp only [mem i hi]
      _ = ∏ j ∈ S.image k, ∏ i ∈ S with k i = j, (if k i ∈ t then on i else off i) :=
        (two_fiber_product S k _).symm
      _ = _ := by
        apply Finset.prod_congr rfl
        intro j _
        by_cases hj : j ∈ t
        · rw [if_pos (show j ∈ s.image k from hj)]
          exact Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2, hj]
        · rw [if_neg (show j ∉ s.image k from hj)]
          exact Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2, hj]

end TwoPartition
```
