```lean
section

set_option maxHeartbeats 4000000

private theorem spectralEnergyEnvelope {B : Type*}
    (ε : ℝ) (he : 0 ≤ ε) (he' : ε ≤ 1 / 32)
    (t : B → ℝ) (ht : ∀ b, 0 ≤ t b) (l : List B) :
    ∀ M : ℝ, 0 ≤ M →
      l.Pairwise (fun a b => t b ≤ ε * t a) →
      (∀ a ∈ l, t a ≤ M) → (l.map t).sum ≤ (16 / 15 : ℝ) * M := by
  induction l with
  | nil =>
    intro M hM _ _
    simp only [List.map_nil, List.sum_nil]
    positivity
  | cons b l ih =>
    intro M _ hp hb
    obtain ⟨hs, hp'⟩ := List.pairwise_cons.mp hp
    have H := ih (ε * t b) (mul_nonneg he (ht b)) hp' hs
    simp only [List.map_cons, List.sum_cons]
    linarith only [H, hb b (by simp), ht b,
      mul_le_mul_of_nonneg_right he' (ht b)]

private theorem spectralEnergyStats {B E : Type*} [NormedAddCommGroup E]
    (t : B → ℝ) (ht : ∀ b, 0 ≤ t b)
    (v : B → E) (hv : ∀ b, ‖v b‖ ≤ 3 * t b) (l : List B) :
    0 ≤ (l.map t).sum ∧
    ‖(l.map v).sum‖ ≤ 3 * (l.map t).sum ∧
    (l.map (fun b => t b ^ 2)).sum ≤ (l.map t).sum ^ 2 ∧
    0 ≤ (l.map (fun b => ‖v b‖ ^ 2)).sum ∧
    (l.map (fun b => ‖v b‖ ^ 2)).sum ≤ 9 * (l.map (fun b => t b ^ 2)).sum := by
  induction l with
  | nil => simp
  | cons b l ih =>
    obtain ⟨hs, hn, hq, hp, hu⟩ := ih
    simp only [List.map_cons, List.sum_cons]
    refine ⟨add_nonneg (ht b) hs, (norm_add_le ..).trans ?_, ?_,
      add_nonneg (sq_nonneg _) hp, ?_⟩
    · linarith only [hn, hv b]
    · nlinarith only [hq, mul_nonneg (ht b) hs]
    · nlinarith only [hu, pow_le_pow_left₀ (norm_nonneg (v b)) (hv b) 2]

private theorem spectralEnergyCross {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u w : E) :
    |‖u + w‖ ^ 2 - ‖u‖ ^ 2 - ‖w‖ ^ 2| ≤ 2 * ‖u‖ * ‖w‖ := by
  have eqn : ‖u + w‖ ^ 2 - ‖u‖ ^ 2 - ‖w‖ ^ 2 = 2 * inner ℝ u w := by
    simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
      real_inner_comm w u]
    ring
  rw [eqn]
  have hn := real_inner_le_norm (-u) w
  rw [inner_neg_left, norm_neg] at hn
  exact abs_le.mpr ⟨by linarith only [hn], by linarith only [real_inner_le_norm u w]⟩

private theorem spectralEnergyRow {B E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    (ε : ℝ) (he : 0 ≤ ε) (he' : ε ≤ 1 / 32)
    (t : B → ℝ) (ht : ∀ b, 0 ≤ t b)
    (v : B → E) (hv : ∀ b, ‖v b‖ ≤ 3 * t b) (l : List B) :
    l.Pairwise (fun a b => t b ≤ ε * t a) →
      |‖(l.map v).sum‖ ^ 2 - (l.map (fun b => ‖v b‖ ^ 2)).sum| ≤
        20 * ε * (l.map (fun b => t b ^ 2)).sum := by
  induction l with
  | nil => simp
  | cons b l ih =>
    intro hp
    obtain ⟨hs, hp'⟩ := List.pairwise_cons.mp hp
    have A := spectralEnergyEnvelope ε he he' t ht l
      (ε * t b) (mul_nonneg he (ht b)) hp' hs
    have N : ‖(l.map v).sum‖ ≤ (16 / 5 : ℝ) * (ε * t b) := by
      linarith only [A, (spectralEnergyStats t ht v hv l).2.1]
    have K := mul_le_mul (hv b) N (norm_nonneg (l.map v).sum)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (ht b))
    have err :
        |‖v b + (l.map v).sum‖ ^ 2 - ‖v b‖ ^ 2 - ‖(l.map v).sum‖ ^ 2| ≤
          20 * ε * t b ^ 2 :=
      (spectralEnergyCross (v b) (l.map v).sum).trans (by
        nlinarith only [K, mul_nonneg he (sq_nonneg (t b))])
    simp only [List.map_cons, List.sum_cons]
    rw [show ‖v b + (l.map v).sum‖ ^ 2 -
            (‖v b‖ ^ 2 + (l.map (fun a => ‖v a‖ ^ 2)).sum) =
          (‖v b + (l.map v).sum‖ ^ 2 - ‖v b‖ ^ 2 - ‖(l.map v).sum‖ ^ 2) +
            (‖(l.map v).sum‖ ^ 2 - (l.map (fun a => ‖v a‖ ^ 2)).sum) by ring]
    exact (abs_add_le ..).trans (by linarith only [err, ih hp'])

private theorem spectralEnergyColumn {B E : Type*} [NormedAddCommGroup E]
    (ε : ℝ) (he : 0 ≤ ε) (he' : ε ≤ 1 / 32)
    (t : B → ℝ) (ht : ∀ b, 0 ≤ t b)
    (v : B → E) (hv : ∀ b, ‖v b‖ ≤ 3 * t b)
    (b : B) (l : List B) (main : |‖v b‖ - t b| ≤ 2 * ε * t b)
    (hp : (b :: l).Pairwise (fun a z => t z ≤ ε * t a)) :
    |(‖v b‖ ^ 2 + (l.map (fun z => ‖v z‖ ^ 2)).sum) - t b ^ 2| ≤
        6 * ε * t b ^ 2 ∧
      t b ^ 2 + (l.map (fun z => t z ^ 2)).sum ≤ (33 / 32 : ℝ) * t b ^ 2 := by
  obtain ⟨hs, hp'⟩ := List.pairwise_cons.mp hp
  obtain ⟨hsum, _, hsq, hnon, hnorm⟩ := spectralEnergyStats t ht v hv l
  have A := spectralEnergyEnvelope ε he he' t ht l
    (ε * t b) (mul_nonneg he (ht b)) hp' hs
  have small : (l.map (fun a => t a ^ 2)).sum ≤ ε / 16 * t b ^ 2 := by
    have H := pow_le_pow_left₀ hsum A 2
    have K := mul_le_mul_of_nonneg_right he' (mul_nonneg he (sq_nonneg (t b)))
    nlinarith only [hsq, H, K, mul_nonneg he (sq_nonneg (t b))]
  have S : ‖v b‖ + t b ≤ (5 / 2 : ℝ) * t b := by
    linarith only [(abs_le.mp main).2, ht b, mul_le_mul_of_nonneg_right he' (ht b)]
  have mainSq : |‖v b‖ ^ 2 - t b ^ 2| ≤ 5 * ε * t b ^ 2 := by
    rw [show ‖v b‖ ^ 2 - t b ^ 2 = (‖v b‖ - t b) * (‖v b‖ + t b) by ring,
      abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg (v b)) (ht b))]
    calc
      _ ≤ (2 * ε * t b) * ((5 / 2 : ℝ) * t b) :=
        mul_le_mul main S (add_nonneg (norm_nonneg (v b)) (ht b))
          (mul_nonneg (mul_nonneg (by norm_num) he) (ht b))
      _ = _ := by ring
  constructor
  · exact abs_le.mpr ⟨by
      linarith only [(abs_le.mp mainSq).1, hnon, mul_nonneg he (sq_nonneg (t b))], by
      linarith only [(abs_le.mp mainSq).2, hnorm, small, mul_nonneg he (sq_nonneg (t b))]⟩
  · linarith only [small, mul_le_mul_of_nonneg_right he' (sq_nonneg (t b)), sq_nonneg (t b)]

private theorem spectralEnergySumBound {J : Type*} [Fintype J]
    (s g m : J → ℝ) (d : ℝ) (H : ∀ j, |s j - g j| ≤ d * m j) :
    |(∑ j, s j) - ∑ j, g j| ≤ d * ∑ j, m j := by
  apply abs_le.mpr
  constructor
  · simpa only [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib] using
      (Finset.sum_le_sum (s := Finset.univ) fun j _ => (abs_le.mp (H j)).1)
  · simpa only [← Finset.mul_sum, Finset.sum_sub_distrib] using
      (Finset.sum_le_sum (s := Finset.univ) fun j _ => (abs_le.mp (H j)).2)

/-- Regrouping displacements into lacunary output rows changes total squared
energy by at most `27 * ε` times the input head energy. -/
theorem spectral_band_energy_reuse
    {B I C E : Type*} [Fintype I] [Fintype C]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ε : ℝ) (he : 0 ≤ ε) (he' : ε ≤ 1 / 32)
    (t : B → ℝ) (ht : ∀ b, 0 ≤ t b)
    (v : B → E) (hv : ∀ b, ‖v b‖ ≤ 3 * t b)
    (head : I → B) (tail : I → List B) (row : C → List B)
    (hmain : ∀ i, |‖v (head i)‖ - t (head i)| ≤ 2 * ε * t (head i))
    (hcol : ∀ i, ((head i) :: tail i).Pairwise (fun a b => t b ≤ ε * t a))
    (hrow : ∀ c, (row c).Pairwise (fun a b => t b ≤ ε * t a))
    (hregroup : ∀ g : B → ℝ, (∑ c, ((row c).map g).sum) =
      ∑ i, (g (head i) + ((tail i).map g).sum)) :
    |(∑ c, ‖((row c).map v).sum‖ ^ 2) - ∑ i, t (head i) ^ 2| ≤
      27 * ε * ∑ i, t (head i) ^ 2 := by
  classical
  let u (b : B) := ‖v b‖ ^ 2
  let q (b : B) := t b ^ 2
  let Y : ℝ := ∑ c, ‖((row c).map v).sum‖ ^ 2
  let V : ℝ := ∑ c, ((row c).map u).sum
  let R : ℝ := ∑ c, ((row c).map q).sum
  let T : ℝ := ∑ i, q (head i)
  have col := fun i : I =>
    spectralEnergyColumn ε he he' t ht v hv (head i) (tail i) (hmain i) (hcol i)
  have F : |Y - V| ≤ 20 * ε * R :=
    spectralEnergySumBound (fun c => ‖((row c).map v).sum‖ ^ 2)
      (fun c => ((row c).map u).sum) (fun c => ((row c).map q).sum) (20 * ε)
      (fun c => spectralEnergyRow ε he he' t ht v hv (row c) (hrow c))
  have M : |V - T| ≤ 6 * ε * T := by
    change |(∑ c, ((row c).map u).sum) - T| ≤ 6 * ε * T
    rw [hregroup u]
    exact spectralEnergySumBound (fun i => u (head i) + ((tail i).map u).sum)
      (fun i => q (head i)) (fun i => q (head i)) (6 * ε) (fun i => (col i).1)
  have Q : R ≤ (33 / 32 : ℝ) * T := by
    change (∑ c, ((row c).map q).sum) ≤ (33 / 32 : ℝ) * (∑ i, q (head i))
    rw [hregroup q, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (col i).2
  have U := mul_le_mul_of_nonneg_left Q (mul_nonneg (by norm_num : (0 : ℝ) ≤ 20) he)
  have hT : 0 ≤ T := Finset.sum_nonneg (s := Finset.univ) (fun i _ => sq_nonneg (t (head i)))
  change |Y - T| ≤ 27 * ε * T
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp F).1, (abs_le.mp M).1, U, mul_nonneg he hT],
    by linarith only [(abs_le.mp F).2, (abs_le.mp M).2, U, mul_nonneg he hT]⟩

end
```
