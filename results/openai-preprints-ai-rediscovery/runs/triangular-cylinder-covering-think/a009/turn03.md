```lean
namespace WallBrightness

abbrev V := Fin 3 → ℝ

def dot (a x : V) : ℝ := a 0*x 0 + a 1*x 1 + a 2*x 2

def cross (a b : V) : V :=
  ![a 1*b 2-a 2*b 1, a 2*b 0-a 0*b 2, a 0*b 1-a 1*b 0]

def price {ι : Type*} [Fintype ι] (n : ι → V) (x : V) : ℝ :=
  ∑ i, |dot (n i) x|

private theorem dot_add' (a x y : V) :
    dot a (x+y) = dot a x + dot a y := by simp [dot] <;> ring

private theorem dot_smul_left' (t : ℝ) (a x : V) :
    dot (t • a) x = t * dot a x := by simp [dot, smul_eq_mul] <;> ring

private theorem dot_smul_right' (t : ℝ) (a x : V) :
    dot a (t • x) = t * dot a x := by simp [dot, smul_eq_mul] <;> ring

private theorem dot_sum' {ι : Type*} [Fintype ι] (a : ι → V) (x : V) :
    dot (∑ i, a i) x = ∑ i, dot (a i) x := by
  simp [dot, Finset.sum_apply, Finset.sum_mul, Finset.sum_add_distrib]

private theorem tangent (g : V) : ∃ v : V, v ≠ 0 ∧ dot g v = 0 := by
  by_cases h : g 0 = 0
  · refine ⟨![1,0,0], ?_, by simp [dot,h]⟩
    intro he
    have H := congrFun he 0
    norm_num at H
  · refine ⟨![-g 1,g 0,0], ?_, by simp [dot] <;> ring⟩
    intro he
    exact h (by simpa using congrFun he 1)

private theorem blocking_wall {ι : Type*} [Fintype ι] (n : ι → V)
    (sep : ∀ v : V, v ≠ 0 → ∃ i, dot (n i) v ≠ 0)
    (p v : V) (hp : ∀ i, 0 ≤ dot (n i) p)
    (hv : v ≠ 0) (hgv : dot (∑ i, n i) v = 0) :
    ∃ q : V, (∀ i, 0 ≤ dot (n i) q) ∧ dot p p ≤ dot q q ∧
      (∀ a : V, dot a v = 0 → dot a q = dot a p) ∧
      ∃ i, dot (n i) v ≠ 0 ∧ dot (n i) q = 0 := by
  classical
  obtain ⟨e, he, hep⟩ : ∃ e : ℝ, e ≠ 0 ∧ 0 ≤ e * dot p v := by
    by_cases h : 0 ≤ dot p v
    · exact ⟨1, one_ne_zero, by simpa using h⟩
    · exact ⟨-1, by norm_num, by simpa using (neg_nonneg.mpr (le_of_not_ge h))⟩
  let w := e • v
  have hw : w ≠ 0 := smul_ne_zero he hv
  have hgw : dot (∑ i, n i) w = 0 := by simp [w, dot_smul_right', hgv]
  have hpw : 0 ≤ dot p w := by simpa [w, dot_smul_right'] using hep
  have hit : ∃ i, dot (n i) w < 0 := by
    by_contra! H
    obtain ⟨j,hj⟩ := sep w hw
    have hle : dot (n j) w ≤ ∑ i, dot (n i) w :=
      Finset.single_le_sum (fun i _ => H i) (Finset.mem_univ j)
    rw [← dot_sum', hgw] at hle
    exact hj (le_antisymm hle (H j))
  let S := Finset.univ.filter (fun i : ι => dot (n i) w < 0)
  let time (i : ι) := dot (n i) p / -dot (n i) w
  obtain ⟨j,hj⟩ := hit
  have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
  obtain ⟨i,hiS,hmin⟩ := Finset.exists_min_image S time ⟨j,hjS⟩
  have hi : dot (n i) w < 0 := (Finset.mem_filter.mp hiS).2
  have ht : 0 ≤ time i := div_nonneg (hp i) (neg_pos.mpr hi).le
  let q := p + time i • w
  have eval' (a : V) : dot a q = dot a p + time i * dot a w := by
    rw [show q = p + time i • w from rfl, dot_add', dot_smul_right']
  refine ⟨q, ?_, ?_, ?_, i, ?_, ?_⟩
  · intro l
    rw [eval']
    by_cases hl : dot (n l) w < 0
    · have hS : l ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩
      have H : time i * -dot (n l) w ≤ dot (n l) p :=
        (le_div_iff₀ (neg_pos.mpr hl)).mp (hmin l hS)
      linarith only [H]
    · exact add_nonneg (hp l) (mul_nonneg ht (le_of_not_gt hl))
  · have hn : 0 ≤ dot w w := by
      unfold dot
      nlinarith only [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
    have HQ : dot q q = dot p p + 2*time i*dot p w + (time i)^2*dot w w := by
      simp [dot,q,smul_eq_mul] <;> ring
    rw [HQ]
    nlinarith only [mul_nonneg ht hpw, mul_nonneg (sq_nonneg (time i)) hn]
  · intro a ha
    simp [eval',w,dot_smul_right',ha]
  · intro H
    exact hi.ne (by simp [w,dot_smul_right',H])
  · have H : time i * -dot (n i) w = dot (n i) p :=
      div_mul_cancel₀ _ (neg_pos.mpr hi).ne'
    rw [eval']
    linarith only [H]

theorem finite_cross_price_test {ι : Type*} [Fintype ι] (n : ι → V)
    (sep : ∀ v : V, v ≠ 0 → ∃ i, dot (n i) v ≠ 0)
    (k : ℝ) (hk : 0 ≤ k) :
    (∀ x : V, k * dot x x ≤ (price n x)^2) ↔
      ∀ i j, k * dot (cross (n i) (n j)) (cross (n i) (n j)) ≤
        (price n (cross (n i) (n j)))^2 := by
  classical
  constructor
  · exact fun H i j => H _
  intro test x
  by_cases hx : x = 0
  · subst x
    simpa [dot] using sq_nonneg (price n (0 : V))
  have scale (u : V) (hu : k * dot u u ≤ (price n u)^2) (t : ℝ) :
      k * dot (t • u) (t • u) ≤ (price n (t • u))^2 := by
    have he : price n (t • u) = |t| * price n u := by
      simp only [price, dot_smul_right', abs_mul, Finset.mul_sum]
    rw [dot_smul_left', dot_smul_right', he, mul_pow, sq_abs]
    nlinarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg t)]
  let s (i : ι) : ℝ := if dot (n i) x < 0 then -1 else 1
  let m (i : ι) := s i • n i
  let G := ∑ i, m i
  have hs (i : ι) : |s i| = 1 := by by_cases h : dot (n i) x < 0 <;> simp [s,h]
  have hm (i : ι) (u : V) : |dot (m i) u| = |dot (n i) u| := by
    simp [m,dot_smul_left',abs_mul,hs]
  have hsep (v : V) (hv : v ≠ 0) : ∃ i, dot (m i) v ≠ 0 := by
    obtain ⟨i,hi⟩ := sep v hv
    refine ⟨i, fun H => hi (abs_eq_zero.mp ?_)⟩
    rw [← hm, H, abs_zero]
  have hstart (i : ι) : 0 ≤ dot (m i) x := by
    change 0 ≤ dot (s i • n i) x
    rw [dot_smul_left']
    by_cases h : dot (n i) x < 0
    · simpa only [s, if_pos h, neg_one_mul, neg_nonneg] using h.le
    · simpa only [s, if_neg h, one_mul] using (le_of_not_gt h)
  have heq (u : V) (hu : ∀ i, 0 ≤ dot (m i) u) : price n u = dot G u := by
    rw [show G = ∑ i, m i from rfl, dot_sum']
    exact Finset.sum_congr rfl fun i _ => (hm i u).symm.trans (abs_of_nonneg (hu i))
  have hGx : 0 < dot G x := by
    rw [← heq x hstart]
    obtain ⟨i,hi⟩ := sep x hx
    exact (abs_pos.mpr hi).trans_le
      (Finset.single_le_sum (f := fun j => |dot (n j) x|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ i))
  obtain ⟨v,hv,hGv⟩ := tangent G
  obtain ⟨p,hp,hxp,keep,i,hi,Ei⟩ := blocking_wall m hsep x v hstart hv hGv
  let w := cross G (m i)
  have hw : w ≠ 0 := by
    intro H
    have H₁ : dot w (cross x v) =
        dot G x * dot (m i) v - dot G v * dot (m i) x := by
      simp [dot,w,cross] <;> ring
    rw [H, hGv, zero_mul, sub_zero] at H₁
    exact (mul_ne_zero hGx.ne' hi) (H₁.symm.trans (by simp [dot]))
  have hGw : dot G w = 0 := by simp [dot,w,cross] <;> ring
  have hiw : dot (m i) w = 0 := by simp [dot,w,cross] <;> ring
  obtain ⟨y,hy,hpy,keep',j,hj,Ej⟩ := blocking_wall m hsep p w hp hw hGw
  have Ei' := (keep' (m i) hiw).trans Ei
  let ray := cross (m i) (m j)
  have hdet : dot G ray ≠ 0 := by
    have H : dot G ray = dot (m j) w := by simp [dot,ray,cross,w] <;> ring
    rwa [H]
  have rep : y = (dot G y / dot G ray) • ray := by
    funext r
    have H : dot G ray * y r = dot G y * ray r +
        dot (m i) y * cross (m j) G r + dot (m j) y * cross G (m i) r := by
      fin_cases r <;> simp [dot,ray,cross] <;> ring
    rw [Ei', Ej, zero_mul, zero_mul, add_zero, add_zero] at H
    change y r = (dot G y / dot G ray) * ray r
    field_simp [hdet]
    nlinarith only [H]
  have rayEq : ray = (s i*s j) • cross (n i) (n j) := by
    funext r
    fin_cases r <;> simp [ray,cross,m,smul_eq_mul] <;> ring
  have hr : k * dot ray ray ≤ (price n ray)^2 := by
    rw [rayEq]
    exact scale _ (test i j) _
  have hy' : k * dot y y ≤ (price n y)^2 := by
    rw [rep]
    exact scale _ hr _
  rw [heq y hy, keep' G hGw, keep G hGv, ← heq x hstart] at hy'
  exact (mul_le_mul_of_nonneg_left (hxp.trans hpy) hk).trans hy'

abbrev coords (x : Space) : V := fun r => x r

private theorem front_panel_sum {ι : Type*} [Fintype ι]
    (K : Set Space) (F : ι → Set Space) (n : ι → V) (u : Space)
    (hsub : ∀ i, F i ⊆ K) (hcompact : ∀ i, IsCompact (F i))
    (hstrict : ∀ i j, i ≠ j → ∀ x ∈ F i, ∀ y ∈ F j,
      dot (n i) (coords y) < dot (n i) (coords x))
    (hfin : Measure.euclideanHausdorffMeasure 2 (projection u '' K) ≠ ⊤)
    (hlocal : ∀ i, 0 < dot (n i) (coords u) →
      dot (n i) (coords u) ≤ area (projection u '' F i)) :
    (∑ i, max (dot (n i) (coords u)) 0) ≤ shadowArea K u := by
  classical
  let E (i : ι) := if 0 < dot (n i) (coords u) then projection u '' F i else ∅
  let μ : Measure Space := Measure.euclideanHausdorffMeasure 2
  have hcont : Continuous (projection u) := by unfold projection; fun_prop
  have hm (i : ι) : MeasurableSet (E i) := by
    by_cases hi : 0 < dot (n i) (coords u)
    · simpa only [E, if_pos hi] using ((hcompact i).image hcont).measurableSet
    · simp [E, hi]
  have hE (i : ι) : E i ⊆ projection u '' K := by
    by_cases hi : 0 < dot (n i) (coords u)
    · simpa only [E, if_pos hi] using (Set.image_mono (f := projection u) (hsub i))
    · simp [E, hi]
  have hd : Pairwise (fun i j => Disjoint (E i) (E j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro p hpi hpj
    have get (l : ι) (hl : p ∈ E l) :
        0 < dot (n l) (coords u) ∧ p ∈ projection u '' F l := by
      by_cases h : 0 < dot (n l) (coords u)
      · exact ⟨h, by simpa only [E, if_pos h] using hl⟩
      · simp [E, h] at hl
    obtain ⟨hi, x, hx, ex⟩ := get i hpi
    obtain ⟨hj, y, hy, ey⟩ := get j hpj
    let r := inner ℝ u x - inner ℝ u y
    have exy : x = y + r • u := by
      have H : x - (inner ℝ u x) • u = y - (inner ℝ u y) • u := ex.trans ey.symm
      calc
        x = (x - (inner ℝ u x) • u) + (inner ℝ u x) • u := (sub_add_cancel _ _).symm
        _ = y + r • u := by rw [H]; dsimp only [r]; rw [sub_smul]; abel
    have Hxy : coords x = coords y + r • coords u := congrArg coords exy
    have eval' (a : V) : dot a (coords x) = dot a (coords y) + r * dot a (coords u) := by
      rw [Hxy, dot_add', dot_smul_right']
    rcases le_total r 0 with hr | hr
    · linarith only [hstrict i j hij x hx y hy, eval' (n i),
        mul_nonpos_of_nonpos_of_nonneg hr hi.le]
    · linarith only [hstrict j i hij.symm y hy x hx, eval' (n j), mul_nonneg hr hj.le]
  have hle : (∑ i, μ (E i)) ≤ μ (projection u '' K) := by
    calc
      _ = μ (⋃ i, E i) := by rw [measure_iUnion hd hm, tsum_fintype]
      _ ≤ _ := measure_mono (Set.iUnion_subset hE)
  have hreal := ENNReal.toReal_mono hfin hle
  have hEi (i : ι) : μ (E i) ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono (hE i))
  rw [ENNReal.toReal_sum (fun i _ => hEi i)] at hreal
  calc
    _ ≤ ∑ i, (μ (E i)).toReal := by
      apply Finset.sum_le_sum
      intro i _
      by_cases h : 0 < dot (n i) (coords u)
      · simpa only [max_eq_left h.le, E, if_pos h, μ, area] using hlocal i h
      · simp [max_eq_right (le_of_not_gt h), E, h]
    _ ≤ _ := hreal

/-- Mutually strictly exposed panels suffice: no reconstruction of all faces or
proof of a brightness equality for the whole candidate body is required. -/
theorem notP_of_cross_checked_panels {ι : Type*} [Fintype ι]
    (K : Set Space) (hK : IsConvexBody K) {m : ℕ} (c : Fin m → Cylinder)
    (hc : Covers K c) (F : ι → Set Space) (n : ι → V)
    (hsub : ∀ i, F i ⊆ K) (hcompact : ∀ i, IsCompact (F i))
    (hstrict : ∀ i j, i ≠ j → ∀ x ∈ F i, ∀ y ∈ F j,
      dot (n i) (coords y) < dot (n i) (coords x))
    (hfin : ∀ u : Space, ‖u‖ = 1 →
      Measure.euclideanHausdorffMeasure 2 (projection u '' K) ≠ ⊤)
    (hpanel : ∀ u : Space, ‖u‖ = 1 → ∀ i, 0 < dot (n i) (coords u) →
      dot (n i) (coords u) ≤ area (projection u '' F i))
    (sep : ∀ v : V, v ≠ 0 → ∃ i, dot (n i) v ≠ 0)
    (A : ℝ) (hcost : 4 * totalArea c < A)
    (hcross : ∀ i j, A^2 * dot (cross (n i) (n j)) (cross (n i) (n j)) ≤
      (price n (cross (n i) (n j)))^2) : ¬ P := by
  classical
  have allv := (finite_cross_price_test n sep (A^2) (sq_nonneg A)).mpr hcross
  have normid (u : Space) : dot (coords u) (coords u) = ‖u‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    change _ = ∑ t : Fin 3, inner ℝ (u t) (u t)
    simp [dot, coords, Fin.sum_univ_succ, Real.inner_apply] <;> ring
  have lower (u : Space) (hu : ‖u‖ = 1) : A/2 ≤ shadowArea K u := by
    have hv := allv (coords u)
    rw [normid, hu, one_pow, mul_one] at hv
    have hn : 0 ≤ price n (coords u) := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hA : A ≤ price n (coords u) := by
      by_contra! ht
      have H := mul_pos (sub_pos.mpr ht) (show 0 < A + price n (coords u) by linarith)
      nlinarith only [hv, H]
    have front (w : Space) (hw : ‖w‖ = 1) :=
      front_panel_sum K F n w hsub hcompact hstrict (hfin w hw) (hpanel w hw)
    have H₁ := front u hu
    have H₂ := front (-u) (by simpa using hu)
    have hproj : projection (-u) = projection u := by
      funext z
      simp [projection, inner_neg_left]
    have hsame : shadowArea K (-u) = shadowArea K u := by
      unfold shadowArea
      rw [hproj]
    rw [hsame] at H₂
    have H := add_le_add H₁ H₂
    rw [← Finset.sum_add_distrib] at H
    have he : (∑ i, (max (dot (n i) (coords u)) 0 +
        max (dot (n i) (coords (-u))) 0)) = price n (coords u) := by
      apply Finset.sum_congr rfl
      intro i _
      have hneg : dot (n i) (coords (-u)) = -dot (n i) (coords u) := by
        change n i 0 * -(u 0) + n i 1 * -(u 1) + n i 2 * -(u 2) =
          -(n i 0 * u 0 + n i 1 * u 1 + n i 2 * u 2)
        ring
      rw [hneg]
      rcases le_total 0 (dot (n i) (coords u)) with hp | hp
      · rw [abs_of_nonneg hp, max_eq_left hp, max_eq_right (neg_nonpos.mpr hp), add_zero]
      · rw [abs_of_nonpos hp, max_eq_right hp, max_eq_left (neg_nonneg.mpr hp), zero_add]
    rw [he] at H
    linarith only [hA, H]
  obtain ⟨z, hz⟩ := hK.2.2
  obtain ⟨j, _⟩ := hc z (interior_subset hz)
  have hmin : A/2 ≤ minShadowArea K := by
    apply le_csInf
    · exact ⟨shadowArea K (c j).axis, (c j).axis, (c j).unit_axis, rfl⟩
    · rintro b ⟨u, hu, rfl⟩
      exact lower u hu
  intro H
  linarith only [H K hK m c hc, hcost, hmin]

end WallBrightness
```
