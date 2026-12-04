```lean
private def pairSixBit (x : Cube (Fin 6)) : Bool :=
  let b := x 5
  let j := ∑ i : Fin 5, if x i.castSucc != b then 2^i.val else 0
  let t := (0x03775f7e : ℕ).testBit j
  if b then t else !t

private def pairIntSign (b : Bool) : ℤ := if b then -1 else 1

private def pairSixWalsh (s : Finset (Fin 6)) : ℤ :=
  ∑ x : Cube (Fin 6), pairIntSign (pairSixBit x) *
    ∏ i ∈ s, pairIntSign (x i)

private def pairSixWeight (x : Cube (Fin 6)) : ℕ :=
  (Finset.univ.filter fun i => x i = true).card

-- The list contains one copy of the weight of each selected input,
-- in increasing order. The returned integer is an unnormalized cost.
private def pairRankNum {α : Type*} [Fintype α] (m : ℕ)
    (w : α → ℕ) (sel : α → Bool) : ℤ :=
  let r := (List.range (m+1)).flatMap fun k =>
    List.replicate ((Finset.univ.filter fun x => sel x = true ∧ w x = k).card) (k : ℤ)
  (List.zipWith (fun a b => ((m : ℤ)-a-b)^2) r r.reverse).sum

private def pairSixParent : ℤ :=
  ∑ v : Bool, pairRankNum 6 pairSixWeight (fun x => pairSixBit x == v)

private def pairSixChild (i : Fin 6) (b : Bool) : ℤ :=
  ∑ v : Bool, pairRankNum 5 (fun x => pairSixWeight x - b.toNat)
    (fun x => (x i == b) && (pairSixBit x == v))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem pairSixExact :
    (∀ s : Finset (Fin 6), 3 < s.card → pairSixWalsh s = 0) ∧
    (∃ s : Finset (Fin 6), s.card = 3 ∧ pairSixWalsh s ≠ 0) ∧
    (∀ i : Fin 6, pairSixWalsh {i} = 16) ∧
    pairSixParent = 184 ∧ ∀ i b, pairSixChild i b = 60 := by
  decide

private theorem pairSixCoeff (s : Finset (Fin 6)) :
    fourierCoeff (fun x => sign (pairSixBit x)) s =
      (64 : ℝ)⁻¹ * (pairSixWalsh s : ℝ) := by
  rw [coeffAvg (inferInstance : Fintype (Cube (Fin 6)))]
  have hs (b : Bool) : (pairIntSign b : ℝ) = sign b := by
    cases b <;> norm_num [pairIntSign, sign]
  have hc : Fintype.card (Cube (Fin 6)) = 64 := by simp [Cube]
  simp only [average, hc, Nat.cast_ofNat, character, pairSixWalsh,
    Int.cast_sum, Int.cast_mul, Int.cast_prod, hs]

theorem pair_six_extremizer :
    let f := fun x => sign (pairSixBit x)
    IsBoolean f ∧ fourierDegree f = 3 ∧ singletonSum f = 3/2 ∧
      (pairSixParent : ℝ)/64 = 23/8 ∧
      ∀ i b, (pairSixChild i b : ℝ)/32 = 15/8 := by
  classical
  dsimp only
  obtain ⟨hz, ⟨s, hs, hn⟩, hsingle, hp, hc⟩ := pairSixExact
  refine ⟨?_, le_antisymm ?_ ?_, ?_, ?_, ?_⟩
  · intro x
    cases h : pairSixBit x <;> simp [h, sign]
  · apply Finset.sup_le
    intro t ht
    by_contra! h
    exact (Finset.mem_filter.mp ht).2 (by simp [pairSixCoeff, hz t h])
  · rw [← hs]
    apply Finset.le_sup (f := Finset.card)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [pairSixCoeff]
      exact mul_ne_zero (by norm_num) (by exact_mod_cast hn)⟩
  · norm_num [singletonSum, pairSixCoeff, hsingle]
  · rw [hp]
    norm_num
  · intro i b
    rw [hc]
    norm_num
```
