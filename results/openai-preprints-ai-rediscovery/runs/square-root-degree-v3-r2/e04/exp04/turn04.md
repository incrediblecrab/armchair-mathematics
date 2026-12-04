```lean
namespace EightWeight

def zchar {ι : Type*} (s : Finset ι) (x : Cube ι) : ℤ :=
  ∏ i ∈ s, TileResynthesis.sgn (x i)

def layer {ι : Type*} (G : Finset ι) (p : ℕ) (x : Cube ι) : ℤ :=
  ∑ s ∈ G.powersetCard p, zchar s x

abbrev Profile := ℕ × ℕ × ℕ

def row {ι : Type*} (A B C : Finset ι) (p : Profile) (x : Cube ι) : ℤ :=
  layer A p.1 x * layer B p.2.1 x * layer C p.2.2 x

def cost (p : Profile) := p.1 + 4*p.2.1 + 9*p.2.2

def linear {ι : Type*} [Fintype ι] (w : ι → ℕ) (x : Cube ι) : ℤ :=
  ∑ i, (w i : ℤ) * zchar {i} x

def residual {ι : Type*} [Fintype ι] (w : ι → ℕ) (A B C : Finset ι)
    (Q : Finset (Profile × ℤ)) (m : ℤ) (x : Cube ι) : ℤ :=
  m * linear w x - ∑ q ∈ Q, q.2 * row A B C q.1 x

noncomputable def pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (g : Cube ι → ℤ) : ℝ :=
  average fun x => f x * (g x : ℝ)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem pair_sum {β : Type*} (f : Cube ι → ℝ) (U : Finset β)
    (g : β → Cube ι → ℤ) :
    pair f (fun x => ∑ s ∈ U, g s x) = ∑ s ∈ U, pair f (g s) := by
  unfold pair
  simp only [Int.cast_sum, Finset.mul_sum]
  exact cut_avg_sum U _

theorem pair_scale (f : Cube ι → ℝ) (a : ℤ) (g : Cube ι → ℤ) :
    pair f (fun x => a * g x) = (a : ℝ) * pair f g := by
  unfold pair
  simp only [Int.cast_mul, mul_left_comm (f _) (a : ℝ)]
  exact cut_avg_scale _ _

theorem pair_sub (f : Cube ι → ℝ) (g h : Cube ι → ℤ) :
    pair f (fun x => g x - h x) = pair f g - pair f h := by
  simp only [pair, average, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]

theorem pair_char (f : Cube ι → ℝ) (s : Finset ι) :
    pair f (zchar s) = fourierCoeff f s := by
  have hz (b : Bool) : (TileResynthesis.sgn b : ℝ) = sign b := by
    cases b <;> norm_num [TileResynthesis.sgn, sign]
  rw [coeffAvg (inferInstance : Fintype (Cube ι))]
  simp only [pair, zchar, Int.cast_prod, hz, character]

theorem pair_row_zero (w : ι → ℕ) (A B C : Finset ι)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (ha : ∀ i ∈ A, w i = 1) (hb : ∀ i ∈ B, w i = 2) (hc : ∀ i ∈ C, w i = 3)
    (f : Cube ι → ℝ) (D : ℕ)
    (hcap : ∀ s : Finset ι, D < ∑ i ∈ s, w i ^ 2 → fourierCoeff f s = 0)
    (p : Profile) (hp : D < cost p) : pair f (row A B C p) = 0 := by
  have expand : row A B C p = fun x =>
      ∑ s ∈ A.powersetCard p.1, ∑ t ∈ B.powersetCard p.2.1,
        ∑ u ∈ C.powersetCard p.2.2, zchar s x * zchar t x * zchar u x := by
    funext x
    simp only [row, layer, Finset.sum_mul, Finset.mul_sum]
  rw [expand, pair_sum]
  apply Finset.sum_eq_zero
  intro s hs
  rw [pair_sum]
  apply Finset.sum_eq_zero
  intro t ht
  rw [pair_sum]
  apply Finset.sum_eq_zero
  intro u hu
  obtain ⟨hsA, hsc⟩ := Finset.mem_powersetCard.mp hs
  obtain ⟨htB, htc⟩ := Finset.mem_powersetCard.mp ht
  obtain ⟨huC, huc⟩ := Finset.mem_powersetCard.mp hu
  have hst : Disjoint s t := hab.mono hsA htB
  have hstu : Disjoint (s ∪ t) u :=
    Finset.disjoint_union_left.mpr ⟨hac.mono hsA huC, hbc.mono htB huC⟩
  have zU {v y : Finset ι} (h : Disjoint v y) (x : Cube ι) :
      zchar v x * zchar y x = zchar (v ∪ y) x := by
    simp only [zchar, Finset.prod_union h]
  simp_rw [zU hst, zU hstu]
  rw [pair_char]
  apply hcap
  have hsum (V : Finset ι) (m : ℕ) (hm : ∀ i ∈ V, w i = m) :
      (∑ i ∈ V, w i ^ 2) = V.card * m^2 := by
    calc
      _ = ∑ _i ∈ V, m^2 := Finset.sum_congr rfl fun i hi => by rw [hm i hi]
      _ = _ := by simp
  rw [Finset.sum_union hstu, Finset.sum_union hst,
    hsum s 1 (fun i hi => ha i (hsA hi)), hsum t 2 (fun i hi => hb i (htB hi)),
    hsum u 3 (fun i hi => hc i (huC hi)), hsc, htc, huc]
  simpa [cost, Nat.mul_comm] using hp

theorem certificate (w : ι → ℕ) (A B C : Finset ι)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (ha : ∀ i ∈ A, w i = 1) (hb : ∀ i ∈ B, w i = 2) (hc : ∀ i ∈ C, w i = 3)
    (D : ℕ) (Q : Finset (Profile × ℤ)) (m : ℤ) (hm : 0 < m)
    (hq : ∀ q ∈ Q, D < cost q.1)
    (hnum : (∑ x, |residual w A B C Q m x|)^2 ≤
      ((Fintype.card (Cube ι) : ℤ)*m)^2 * (D : ℤ))
    (f : Cube ι → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (hcap : ∀ s : Finset ι, D < ∑ i ∈ s, w i ^ 2 → fourierCoeff f s = 0) :
    (∑ i, (w i : ℝ) * fourierCoeff f {i}) ≤ Real.sqrt D := by
  let R := residual w A B C Q m
  let N := Fintype.card (Cube ι)
  let G := ∑ x, |R x|
  have hN : 0 < (N : ℝ) := by dsimp [N]; positivity
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hlin : pair f (linear w) = ∑ i, (w i : ℝ) * fourierCoeff f {i} := by
    unfold linear
    rw [pair_sum]
    simp only [pair_scale, pair_char, Int.cast_natCast]
  have hid : pair f R = (m : ℝ) * ∑ i, (w i : ℝ) * fourierCoeff f {i} := by
    dsimp only [R, residual]
    rw [pair_sub, pair_scale, hlin, pair_sum]
    have hz : (∑ q ∈ Q, pair f (fun x => q.2 * row A B C q.1 x)) = 0 := by
      apply Finset.sum_eq_zero
      intro q hq'
      rw [pair_scale, pair_row_zero w A B C hab hac hbc ha hb hc f D hcap q.1 (hq q hq'),
        mul_zero]
    rw [hz, sub_zero]
  have hu : pair f R ≤ (N : ℝ)⁻¹ * (G : ℝ) := by
    unfold pair average
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hN.le)
    simp only [G, Int.cast_sum, Int.cast_abs]
    apply Finset.sum_le_sum
    intro x _
    calc
      f x * (R x : ℝ) ≤ |f x * (R x : ℝ)| := le_abs_self _
      _ ≤ |(R x : ℝ)| := by
        rw [abs_mul]
        simpa using mul_le_mul_of_nonneg_right (hf x) (abs_nonneg (R x : ℝ))
  have hs : (G : ℝ)^2 ≤ ((N : ℝ)*(m : ℝ))^2*(D : ℝ) := by
    change G^2 ≤ ((N : ℤ)*m)^2 * (D : ℤ) at hnum
    exact_mod_cast hnum
  have hg : (G : ℝ) ≤ (N : ℝ)*(m : ℝ)*Real.sqrt D := by
    by_contra! h
    have hh := mul_self_lt_mul_self (show 0 ≤ (N : ℝ)*(m : ℝ)*Real.sqrt D by positivity) h
    have he : ((N : ℝ)*(m : ℝ)*Real.sqrt D)^2 = ((N : ℝ)*(m : ℝ))^2*(D : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    nlinarith only [hs, hh, he]
  apply (mul_le_mul_iff_of_pos_left hm').mp
  calc
    _ = pair f R := hid.symm
    _ ≤ _ := hu
    _ ≤ (N : ℝ)⁻¹ * ((N : ℝ)*(m : ℝ)*Real.sqrt D) :=
      mul_le_mul_of_nonneg_left hg (inv_nonneg.mpr hN.le)
    _ = _ := by field_simp

end EightWeight
```
