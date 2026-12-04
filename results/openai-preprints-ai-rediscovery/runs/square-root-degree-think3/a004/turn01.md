```lean
namespace FourHeavyFold

private theorem inversion {ι : Type*} [Fintype ι] (g : Cube ι → ℝ) (x : Cube ι) :
    (∑ s, fourierCoeff g s * character s x) = g x := by
  classical
  have kernel (y : Cube ι) : (∑ s : Finset ι, character s y * character s x) =
      if y = x then (2 : ℝ) ^ Fintype.card ι else 0 := by
    calc
      _ = ∏ i, (1 + sign (y i) * sign (x i)) := by
        rw [Finset.prod_one_add]
        simp [character, Finset.prod_mul_distrib]
      _ = _ := by
        split_ifs with h
        · subst y
          have bit (i : ι) : 1 + sign (x i) * sign (x i) = 2 := by
            cases hx : x i <;> norm_num [sign, hx]
          simp [bit]
        · obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
            by_contra! he
            exact h (funext he)
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          cases hy : y i <;> cases hx : x i <;> simp_all [sign]
  have hc : (Fintype.card (Cube ι) : ℝ) = 2 ^ Fintype.card ι := by
    simp [Cube, Fintype.card_pi]
  calc
    _ = (Fintype.card (Cube ι) : ℝ)⁻¹ *
        ∑ s : Finset ι, ∑ y : Cube ι, g y * (character s y * character s x) := by
      simp only [fourierCoeff, average, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    _ = ((2 : ℝ) ^ Fintype.card ι)⁻¹ * (g x * 2 ^ Fintype.card ι) := by
      rw [Finset.sum_comm, hc]
      simp only [← Finset.mul_sum, kernel]
      simp [mul_ite]
    _ = _ := by field_simp

private theorem offDegree {ι : Type*} [Fintype ι] {g : Cube ι → ℝ}
    {d : ℕ} (hd : fourierDegree g ≤ d) {s : Finset ι} (hs : d < s.card) :
    fourierCoeff g s = 0 := by
  classical
  by_contra hn
  have h : s.card ≤ fourierDegree g := by
    unfold fourierDegree
    apply Finset.le_sup
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
  omega

private theorem affine_gap {ι : Type*} [Fintype ι] (g : Cube ι → ℝ)
    (hd : fourierDegree g ≤ 1) :
    g (fun _ => false) - g (fun _ => true) = 2 * singletonSum g := by
  classical
  calc
    _ = ∑ s : Finset ι, (fourierCoeff g s * character s (fun _ => false) -
        fourierCoeff g s * character s (fun _ => true)) := by
      rw [Finset.sum_sub_distrib, inversion, inversion]
    _ = ∑ s : Finset ι, ∑ i : ι, if s = {i} then 2 * fourierCoeff g {i} else 0 := by
      apply Finset.sum_congr rfl
      intro s _
      by_cases h : s.card = 1
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
        simp [character, sign] <;> ring
      · have hn (i : ι) : s ≠ {i} := by
          rintro rfl
          simp at h
        by_cases he : s = ∅
        · subst s
          simp [character]
        · have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
          have hz := offDegree hd (s := s) (by omega)
          simp [hz, hn]
    _ = _ := by
      rw [Finset.sum_comm]
      simp [singletonSum, Finset.mul_sum]

private abbrev H := Fin 4

private def zchar (s u : Finset H) : ℤ :=
  ∏ i ∈ s, if i ∈ u then (-1 : ℤ) else 1

private theorem char_point (s u : Finset H) :
    character s (QuarticSV.point u) = (zchar s u : ℝ) := by
  unfold character zchar
  rw [Int.cast_prod]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : i ∈ u <;> simp [QuarticSV.point, sign, h]

private def topRow {R : Type*} [Ring R] (v : Finset H → R) : R :=
  v Finset.univ -
    (v {0,1} + v {0,2} + v {0,3} + v {1,2} + v {1,3} + v {2,3}) +
    2 * (v {0} + v {1} + v {2} + v {3}) - 3 * v ∅

private def boxRow {R : Type*} [Ring R] (i j : H) (v : Finset H → R) : R :=
  v {i,j} - v {i} - v {j} + v ∅

private theorem row_certificate :
    (∀ s : Finset H, s.card ≤ 2 → topRow (zchar s) = 0) ∧
    (∀ (s : Finset H) (i j : H), s.card ≤ 2 → i ≠ j →
      boxRow i j (zchar s) = if s = {i,j} then 4 else 0) := by
  decide +kernel

private theorem rows_of_expansion (v : Finset H → ℤ) (a : Finset H → ℝ)
    (he : ∀ u, (v u : ℝ) = ∑ s, a s * (zchar s u : ℝ))
    (hz : ∀ s : Finset H, 2 < s.card → a s = 0) :
    topRow v = 0 ∧ ∀ i j : H, i ≠ j → ((boxRow i j v : ℤ) : ℝ) = 4 * a {i,j} := by
  classical
  constructor
  · have eq : ((topRow v : ℤ) : ℝ) =
        ∑ s, a s * ((topRow (zchar s) : ℤ) : ℝ) := by
      unfold topRow
      push_cast
      simp only [he, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro s _
      ring
    have zero : (∑ s, a s * ((topRow (zchar s) : ℤ) : ℝ)) = 0 := by
      apply Finset.sum_eq_zero
      intro s _
      by_cases h : s.card ≤ 2
      · simp [row_certificate.1 s h]
      · simp [hz s (by omega)]
    exact_mod_cast (eq.trans zero)
  · intro i j hij
    calc
      _ = ∑ s, a s * ((boxRow i j (zchar s) : ℤ) : ℝ) := by
        unfold boxRow
        push_cast
        simp only [he, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro s _
        ring
      _ = _ := by
        rw [Finset.sum_eq_single ({i,j} : Finset H)]
        · rw [row_certificate.2 _ i j (by simp [hij]) hij]
          simp <;> ring
        · intro s _ hne
          by_cases h : s.card ≤ 2
          · simp [row_certificate.2 s i j h hij, hne]
          · simp [hz s (by omega)]
        · simp

-- Six strictly negative integer second differences would force v {0} = 1/2.
private theorem four_corner_obstruction (v : Finset H → ℤ)
    (bounds : ∀ u, -1 ≤ v u ∧ v u ≤ 1) (hc : topRow v = 0)
    (hn : ∀ i j : H, i ≠ j → boxRow i j v < 0) : False := by
  have edge (i j : H) (hij : i ≠ j) : boxRow i j v ≤ -1 := by
    have h := hn i j hij
    omega
  have e01 := edge 0 1 (by decide)
  have e02 := edge 0 2 (by decide)
  have e03 := edge 0 3 (by decide)
  have e12 := edge 1 2 (by decide)
  have e13 := edge 1 3 (by decide)
  have e23 := edge 2 3 (by decide)
  unfold topRow at hc
  unfold boxRow at e01 e02 e03 e12 e13 e23
  have half : 2 * v {0} = 1 := by
    linarith only [hc, e01, e02, e03, e12, e13, e23,
      (bounds ∅).1, (bounds Finset.univ).1, (bounds {0,1}).2, (bounds {0,2}).2,
      (bounds {0,3}).2, (bounds {1,2}).2, (bounds {1,3}).2, (bounds {2,3}).2]
  omega

/-- In a gate with four heavy inputs, assume the heavy slices are quadratic and
each heavy-pair coefficient is affine in the light inputs. Some heavy pair has
nonnegative total heavy-heavy-light coefficient, regardless of the light arity.
Identifying that pair with equal signs therefore loses no weighted singleton
gain when the heavy weights are equal and the light weights are equal. -/
theorem exists_nonlosing_pair {κ : Type*} [Fintype κ]
    (f : Cube κ → Cube (Fin 4) → ℝ) (hf : ∀ y, IsBoolean (f y))
    (hquad : ∀ y, fourierDegree (f y) ≤ 2)
    (haff : ∀ p : Finset (Fin 4), p.card = 2 →
      fourierDegree (fun y => fourierCoeff (f y) p) ≤ 1) :
    ∃ p : Finset (Fin 4), p.card = 2 ∧ 0 ≤ singletonSum (fun y => fourierCoeff (f y) p) := by
  classical
  by_contra! bad
  let lo : Cube κ := fun _ => false
  let hi : Cube κ := fun _ => true
  let bit (z : ℝ) : ℤ := if z = 1 then 1 else 0
  have bit_eq (z : ℝ) (h : z = -1 ∨ z = 1) : ((bit z : ℤ) : ℝ) = (z+1)/2 := by
    rcases h with rfl | rfl <;> norm_num [bit]
  let v (u : Finset H) : ℤ :=
    bit (f lo (QuarticSV.point u)) - bit (f hi (QuarticSV.point u))
  let a (s : Finset H) := (fourierCoeff (f lo) s - fourierCoeff (f hi) s) / 2
  have bounds (u : Finset H) : -1 ≤ v u ∧ v u ≤ 1 := by
    dsimp only [v, bit]
    split_ifs <;> omega
  have repr (u : Finset H) : (v u : ℝ) = ∑ s, a s * (zchar s u : ℝ) := by
    dsimp only [v]
    rw [Int.cast_sub, bit_eq _ (hf lo _), bit_eq _ (hf hi _)]
    have ep := inversion (f lo) (QuarticSV.point u)
    have em := inversion (f hi) (QuarticSV.point u)
    simp only [char_point] at ep em
    calc
      _ = (f lo (QuarticSV.point u) - f hi (QuarticSV.point u)) * (2 : ℝ)⁻¹ := by ring
      _ = _ := by
        rw [← ep, ← em, ← Finset.sum_sub_distrib, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro s _
        dsimp only [a]
        ring
  obtain ⟨hc, hb⟩ := rows_of_expansion v a repr (by
    intro s hs
    simp [a, offDegree (hquad lo) hs, offDegree (hquad hi) hs])
  apply four_corner_obstruction v bounds hc
  intro i j hij
  have hp : ({i,j} : Finset H).card = 2 := by simp [hij]
  have gap := affine_gap (fun y => fourierCoeff (f y) {i,j}) (haff _ hp)
  change fourierCoeff (f lo) {i,j} - fourierCoeff (f hi) {i,j} =
    2 * singletonSum (fun y => fourierCoeff (f y) {i,j}) at gap
  have neg : ((boxRow i j v : ℤ) : ℝ) < 0 := by
    rw [hb i j hij]
    dsimp only [a]
    linarith only [gap, bad _ hp]
  exact_mod_cast neg

end FourHeavyFold
```
