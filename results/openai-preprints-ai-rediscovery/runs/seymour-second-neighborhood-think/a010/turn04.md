```lean
namespace ReturnCredit

noncomputable def charge {I : Type} (q : I → I → Prop) (d : I → I → ℕ)
    (i j : I) : ℕ := by
  classical
  exact if q i j then 0 else if ∃ k, q i k ∧ q k j then 2 * d i j else d i j

private theorem strict_level {I : Type} [Fintype I] (d t x : I → ℕ)
    (h : (∑ j, t j * x j) < 2 * ∑ j, d j * x j) :
    ∃ n : ℕ, (∑ j, if n < t j then x j else 0) <
      2 * ∑ j, if n < d j then x j else 0 := by
  classical
  let B := ∑ j, (d j + t j)
  have bound (j : I) : d j + t j ≤ B :=
    Finset.single_le_sum (f := fun k => d k + t k)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have layers (f : I → ℕ) (hf : ∀ j, f j ≤ B) :
      (∑ n ∈ Finset.range B, ∑ j, if n < f j then x j else 0) =
        ∑ j, f j * x j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    have he : (Finset.range B).filter (fun n => n < f j) = Finset.range (f j) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_range]
      have := hf j
      omega
    simp [← Finset.sum_filter, he]
  by_contra! hn
  have hh := Finset.sum_le_sum (s := Finset.range B) (fun n _ => hn n)
  rw [← Finset.mul_sum, layers d (fun j => by have := bound j; omega),
    layers t (fun j => by have := bound j; omega)] at hh
  exact h.not_ge hh

/-- A strict layer table can descend even when its positive support has digons.
Deleting `i → j` costs one copy of its mass if no two-step bypass survives,
and at most two otherwise. The return mass in layer `i` pays these costs.

In particular, for a matching of digons with no two-step bypasses, discard
the direction from the heavier endpoint to the lighter one (either on a tie):
`step i j i` gives `d i j ≤ t i i`, so the single charge fits the budget. -/
theorem descend_after_orienting {I : Type} [Fintype I]
    (d t : I → I → ℕ) (x : I → ℕ)
    (diag : ∀ i, d i i = 0)
    (direct : ∀ i j, d i j ≤ t i j)
    (step : ∀ i k j, 0 < d k j → d i k ≤ t i j)
    (strict : ∀ i, (∑ j, t i j * x j) < 2 * ∑ j, d i j * x j)
    (q : I → I → Prop) (hq : IsOriented q)
    (budget : ∀ i, (∑ j, charge q d i j * x j) ≤ t i i * x i) :
    ∃ s : I → I → Prop, IsOriented s ∧
      (∀ i j, s i j → q i j ∧ 0 < d i j) ∧
      ∀ i, (secondNeighbors s i).sum x < (firstNeighbors s i).sum x := by
  classical
  let D (i j : I) := if q i j then d i j else 0
  let T (i j : I) := if q i j ∨ ∃ k, q i k ∧ q k j then t i j else 0
  have masked (i : I) : (∑ j, T i j * x j) < 2 * ∑ j, D i j * x j := by
    have entry (j : I) :
        T i j + 2 * d i j + (if j = i then t i i else 0) ≤
          t i j + 2 * D i j + charge q d i j := by
      by_cases hji : j = i
      · subst j
        have hn : ¬ ∃ k, q i k ∧ q k i := by
          rintro ⟨k, hik, hki⟩
          exact hq.asymmetric hik hki
        simp [T, D, charge, hq.loopless i, hn, diag i]
      · by_cases h : q i j
        · simp [T, D, charge, h, hji]
        · by_cases alt : ∃ k, q i k ∧ q k j
          · simp [T, D, charge, h, hji, alt]
          · have hd := direct i j
            simp [T, D, charge, h, hji, alt] <;> omega
    have scale (f : I → ℕ) :
        (∑ j, 2 * f j * x j) = 2 * ∑ j, f j * x j := by
      simp only [Finset.mul_sum, mul_assoc]
    have point : (∑ j : I, (if j = i then t i i else 0) * x j) = t i i * x i := by
      simp [ite_mul]
    have hh := Finset.sum_le_sum (s := (Finset.univ : Finset I))
      (fun j _ => Nat.mul_le_mul_right (x j) (entry j))
    simp only [add_mul, Finset.sum_add_distrib] at hh
    rw [scale (d i), scale (D i), point] at hh
    have hs := strict i
    have hb := budget i
    omega
  choose n hn using fun i => strict_level (D i) (T i) x (masked i)
  let s (i j : I) : Prop := n i < D i j
  have sel (i j : I) (h : s i j) : q i j ∧ n i < d i j := by
    change n i < D i j at h
    by_cases he : q i j
    · exact ⟨he, by simpa [D, he] using h⟩
    · simp [D, he] at h
  refine ⟨s, ⟨fun i h => hq.loopless i (sel i i h).1,
    fun {i j} h g => hq.asymmetric (sel i j h).1 (sel j i g).1⟩,
    fun i j h => ⟨(sel i j h).1, (Nat.zero_le _).trans_lt (sel i j h).2⟩, ?_⟩
  intro i
  have hf : (firstNeighbors s i).sum x =
      ∑ j, if n i < D i j then x j else 0 := by
    simp only [firstNeighbors, s, Finset.sum_filter]
  have sub : firstNeighbors s i ∪ secondNeighbors s i ⊆
      Finset.univ.filter (fun j => n i < T i j) := by
    intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.mp hj with h | h
    · have he : s i j := by simpa [firstNeighbors] using h
      obtain ⟨hqij, hdij⟩ := sel i j he
      simpa [T, hqij] using hdij.trans_le (direct i j)
    · simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at h
      obtain ⟨_, _, k, hik, hkj⟩ := h
      obtain ⟨hqik, hdik⟩ := sel i k hik
      obtain ⟨hqkj, hdkj⟩ := sel k j hkj
      have alt : ∃ k, q i k ∧ q k j := ⟨k, hqik, hqkj⟩
      simpa [T, alt] using hdik.trans_le (step i k j ((Nat.zero_le _).trans_lt hdkj))
  have dis : Disjoint (firstNeighbors s i) (secondNeighbors s i) := by
    apply Finset.disjoint_left.mpr
    intro j hj hk
    simp only [firstNeighbors, secondNeighbors, Finset.mem_filter, Finset.mem_univ,
      true_and] at hj hk
    exact hk.2.1 hj
  have hlt : (firstNeighbors s i ∪ secondNeighbors s i).sum x <
      2 * (firstNeighbors s i).sum x := calc
    _ ≤ (Finset.univ.filter (fun j => n i < T i j)).sum x :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
    _ = ∑ j, if n i < T i j then x j else 0 := by simp only [Finset.sum_filter]
    _ < 2 * (∑ j, if n i < D i j then x j else 0) := hn i
    _ = _ := congrArg (fun z : ℕ => 2 * z) hf.symm
  rw [Finset.sum_union dis, two_mul] at hlt
  exact Nat.lt_of_add_lt_add_left hlt

end ReturnCredit
```
