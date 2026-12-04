```lean
private abbrev twRest {ι : Type*} (i : ι) := {j : ι // j ≠ i}

private def twEmb {ι : Type*} (i : ι) : twRest i ↪ ι :=
  ⟨Subtype.val, Subtype.val_injective⟩

private def twParts {ι : Type*} [DecidableEq ι] (i : ι) :
    Cube ι ≃ Bool × Cube (twRest i) where
  toFun x := (x i, fun j => x j)
  invFun p j := if h : j = i then p.1 else p.2 ⟨j,h⟩
  left_inv x := by
    funext j
    by_cases h : j = i <;> simp [h]
  right_inv := by
    rintro ⟨b,y⟩
    apply Prod.ext
    · simp
    · funext j
      simp [j.property]

private def twSlice {ι : Type*} [DecidableEq ι] (f : Cube ι → ℝ) (i : ι)
    (b : Bool) (x : Cube (twRest i)) : ℝ := f ((twParts i).symm (b,x))

private theorem tw_split_avg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (f : Cube ι → ℝ) :
    2 * average f = average (twSlice f i false) + average (twSlice f i true) := by
  have hc : Fintype.card (Cube ι) = 2 * Fintype.card (Cube (twRest i)) := by
    simpa only [Fintype.card_prod, Fintype.card_bool] using Fintype.card_congr (twParts i)
  have he := (twParts i).symm.sum_comp f
  rw [Fintype.sum_prod_type, Fintype.sum_bool] at he
  unfold average twSlice
  rw [← he, hc, Nat.cast_mul, Nat.cast_ofNat]
  ring_nf

private theorem tw_slice_char {ι : Type*} [DecidableEq ι] (i : ι) (s : Finset (twRest i))
    (b : Bool) (x : Cube (twRest i)) :
    character (s.map (twEmb i)) ((twParts i).symm (b,x)) = character s x := by
  have he (j : twRest i) : (twParts i).symm (b,x) (twEmb i j) = x j := dif_neg j.property
  simp only [character, Finset.prod_map, he]

private theorem tw_slice_coeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (i : ι) (s : Finset (twRest i)) (b : Bool) :
    fourierCoeff (twSlice f i b) s =
      fourierCoeff f (s.map (twEmb i)) + sign b * fourierCoeff f (insert i (s.map (twEmb i))) := by
  let S := s.map (twEmb i)
  have hi : i ∉ S := by
    intro h
    obtain ⟨j,_,hj⟩ := Finset.mem_map.mp h
    exact j.property hj
  have E (a : Bool) : twSlice (fun x => f x * character S x) i a =
      fun x => twSlice f i a x * character s x := by
    funext x
    change f ((twParts i).symm (a,x)) * character (s.map (twEmb i)) ((twParts i).symm (a,x)) = _
    rw [tw_slice_char] <;> rfl
  have avg_eq : 2 * fourierCoeff f S =
      fourierCoeff (twSlice f i false) s + fourierCoeff (twSlice f i true) s := by
    have H := tw_split_avg i (fun x => f x * character S x)
    rw [E false, E true] at H
    simpa only [coeffAvg (inferInstance : Fintype (Cube ι)),
      coeffAvg (inferInstance : Fintype (Cube (twRest i)))] using H
  have H := tw_split_avg i (fun x => f x * character (insert i S) x)
  have he (a : Bool) : twSlice (fun x => f x * character (insert i S) x) i a =
      fun x => sign a * (twSlice f i a x * character s x) := by
    funext x
    change f ((twParts i).symm (a,x)) * character (insert i S) ((twParts i).symm (a,x)) =
      sign a * (f ((twParts i).symm (a,x)) * character s x)
    have ha : (twParts i).symm (a,x) i = a := dif_pos rfl
    rw [ch_ins hi, ha, show character S ((twParts i).symm (a,x)) = _ from tw_slice_char i s a x]
    ring
  rw [he false, he true, cut_avg_scale, cut_avg_scale] at H
  have diff_eq : 2 * fourierCoeff f (insert i S) =
      fourierCoeff (twSlice f i false) s - fourierCoeff (twSlice f i true) s := by
    simpa only [coeffAvg (inferInstance : Fintype (Cube ι)),
      coeffAvg (inferInstance : Fintype (Cube (twRest i))),
      sign, Bool.false_eq_true, ite_false, ite_true, one_mul, neg_one_mul, sub_eq_add_neg] using H
  change _ = fourierCoeff f S + sign b * fourierCoeff f (insert i S)
  cases b <;> norm_num [sign] <;> linarith only [avg_eq,diff_eq]

theorem weighted_drop_nonpositive_singleton {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (hf : IsBoolean f) (i : ι) (u : ι → ℝ)
    (hz : u i * fourierCoeff f {i} ≤ 0)
    (hcap : ∀ s : Finset ι, fourierCoeff f s ≠ 0 → ∑ j ∈ s, (u j)^2 ≤ 1) :
    ∃ g : Cube {j : ι // j ≠ i} → ℝ, IsBoolean g ∧
      (∀ s : Finset {j : ι // j ≠ i}, fourierCoeff g s ≠ 0 → ∑ j ∈ s, (u j)^2 ≤ 1) ∧
      (∑ j : ι, u j * fourierCoeff f {j}) ≤
        ∑ j : {j : ι // j ≠ i}, u j * fourierCoeff g {j} := by
  classical
  let I := Finset.univ.erase i
  have hmap : (Finset.univ : Finset (twRest i)).map (twEmb i) = I := by
    ext j
    constructor
    · intro hj
      obtain ⟨l,_,rfl⟩ := Finset.mem_map.mp hj
      exact Finset.mem_erase.mpr ⟨l.property,Finset.mem_univ _⟩
    · intro hj
      exact Finset.mem_map.mpr ⟨⟨j,(Finset.mem_erase.mp hj).1⟩,Finset.mem_univ _,rfl⟩
  have hsum (v : ι → ℝ) : ∑ j : twRest i, v j = ∑ j ∈ I, v j := by
    rw [← hmap, Finset.sum_map] <;> rfl
  let V (a : Bool) := ∑ j : twRest i, u j * fourierCoeff (twSlice f i a) {j}
  have hav : 2 * (∑ j : ι, u j * fourierCoeff f {j}) ≤ V false + V true := by
    have HE : V false + V true = ∑ j : twRest i, 2 * (u j * fourierCoeff f {j.val}) := by
      unfold V
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      simp [tw_slice_coeff,twEmb,sign] <;> ring
    rw [HE, ← Finset.mul_sum, hsum (fun j => u j * fourierCoeff f {j})]
    have h : (∑ j ∈ I, u j * fourierCoeff f {j}) + u i * fourierCoeff f {i} =
        ∑ j : ι, u j * fourierCoeff f {j} :=
      Finset.sum_erase_add Finset.univ (fun j => u j * fourierCoeff f {j}) (Finset.mem_univ i)
    linarith only [h,hz]
  obtain ⟨a,ha⟩ : ∃ a : Bool, (∑ j : ι, u j * fourierCoeff f {j}) ≤ V a := by
    rcases le_total (V false) (V true) with h | h
    · exact ⟨true, by linarith only [h,hav]⟩
    · exact ⟨false, by linarith only [h,hav]⟩
  refine ⟨twSlice f i a, fun x => hf _, ?_, ha⟩
  intro s hs
  rw [tw_slice_coeff] at hs
  let S := s.map (twEmb i)
  have he : (∑ j ∈ S, (u j)^2) = ∑ j ∈ s, (u j)^2 := by simp [S,twEmb]
  rw [← he]
  by_cases hn : fourierCoeff f S = 0
  · have hh : fourierCoeff f (insert i S) ≠ 0 := by
      intro hh
      apply hs
      change fourierCoeff f S + _ * fourierCoeff f (insert i S) = 0
      simp only [hn,hh,mul_zero,add_zero]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert i S)
      (fun j _ _ => sq_nonneg (u j))).trans (hcap _ hh)
  · exact hcap S hn
```
