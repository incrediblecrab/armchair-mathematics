```lean
namespace SupportMixDual

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private abbrev Frame (ι : Type*) :=
  (Finset ι → ℝ) × (ι → ℝ) × (ι → ℝ)

private def marginal (p : Finset ι → ℝ) (i : ι) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s : Finset ι => i ∈ s), p s

private theorem marginal_nonneg {p : Finset ι → ℝ} (hp : ∀ s, 0 ≤ p s) (i : ι) :
    0 ≤ marginal p i :=
  Finset.sum_nonneg fun s _ => hp s

private def region (f : Cube ι → ℝ) : Set (Frame ι) :=
  {x | (∀ s, 0 ≤ x.1 s) ∧
    (∑ s, x.1 s) = 1 ∧
    (∀ s, fourierCoeff f s = 0 → x.1 s = 0) ∧
    (∀ i, 0 ≤ x.2.2 i) ∧
    (∑ i, x.2.2 i) ≤ 1 ∧
    (∀ i, (x.2.1 i)^2 ≤ marginal x.1 i * x.2.2 i)}

private theorem compact_region (f : Cube ι → ℝ) : IsCompact (region f) := by
  classical
  have hc : IsClosed (region f) := by
    have c0 : Continuous (fun _ : Frame ι => (0 : ℝ)) := continuous_const
    have c1 : Continuous (fun _ : Frame ι => (1 : ℝ)) := continuous_const
    have cp (s : Finset ι) : Continuous (fun x : Frame ι => x.1 s) := by fun_prop
    have ce (i : ι) : Continuous (fun x : Frame ι => x.2.2 i) := by fun_prop
    have cs (s : Finset ι) :
        IsClosed {x : Frame ι | fourierCoeff f s = 0 → x.1 s = 0} := by
      by_cases h : fourierCoeff f s = 0
      · simpa [h] using isClosed_eq (cp s) c0
      · simp [h]
    have cb (i : ι) :
        IsClosed {x : Frame ι | (x.2.1 i)^2 ≤ marginal x.1 i * x.2.2 i} :=
      isClosed_le
        (show Continuous (fun x : Frame ι => (x.2.1 i)^2) by fun_prop)
        (show Continuous (fun x : Frame ι => marginal x.1 i * x.2.2 i) by
          unfold marginal
          fun_prop)
    simp only [region, Set.setOf_and]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_
      (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))))
    · rw [Set.setOf_forall]
      exact isClosed_iInter (fun s : Finset ι => isClosed_le c0 (cp s))
    · exact isClosed_eq
        (show Continuous (fun x : Frame ι => ∑ s, x.1 s) by fun_prop) c1
    · rw [Set.setOf_forall]
      exact isClosed_iInter cs
    · rw [Set.setOf_forall]
      exact isClosed_iInter (fun i : ι => isClosed_le c0 (ce i))
    · exact isClosed_le
        (show Continuous (fun x : Frame ι => ∑ i, x.2.2 i) by fun_prop) c1
    · rw [Set.setOf_forall]
      exact isClosed_iInter cb
  let lo : Frame ι := (fun _ => 0, fun _ => -1, fun _ => 0)
  let hi : Frame ι := (fun _ => 1, fun _ => 1, fun _ => 1)
  apply (show IsCompact (Set.Icc lo hi) from isCompact_Icc).of_isClosed_subset hc
  intro x hx
  obtain ⟨hp, hm, _, he, hE, hy⟩ := hx
  have pu (s : Finset ι) : x.1 s ≤ 1 :=
    (Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ s)).trans hm.le
  have eu (i : ι) : x.2.2 i ≤ 1 :=
    (Finset.single_le_sum (fun j _ => he j) (Finset.mem_univ i)).trans hE
  have qu (i : ι) : marginal x.1 i ≤ 1 := by
    unfold marginal
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ => hp j)).trans hm.le
  have yu (i : ι) : (x.2.1 i)^2 ≤ 1 :=
    (hy i).trans (by simpa using mul_le_mul (qu i) (eu i) (he i) zero_le_one)
  exact ⟨⟨hp, fun i => by
              change -1 ≤ x.2.1 i
              nlinarith only [yu i, sq_nonneg (x.2.1 i + 1)], he⟩,
         ⟨pu, fun i => by
              change x.2.1 i ≤ 1
              nlinarith only [yu i, sq_nonneg (x.2.1 i - 1)], eu⟩⟩

private theorem cone_add {q e y Q E Y a b : ℝ}
    (hq : 0 ≤ q) (he : 0 ≤ e) (hQ : 0 ≤ Q) (hE : 0 ≤ E)
    (hy : y^2 ≤ q*e) (hY : Y^2 ≤ Q*E) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a*y + b*Y)^2 ≤ (a*q + b*Q)*(a*e + b*E) := by
  have hp : (y*Y)^2 ≤ (q*E)*(Q*e) := calc
    _ = y^2*Y^2 := mul_pow _ _ _
    _ ≤ (q*e)*(Q*E) := mul_le_mul hy hY (sq_nonneg _) (mul_nonneg hq he)
    _ = _ := by ring
  have cross : 2*(y*Y) ≤ q*E + Q*e := by
    by_contra! h
    have pos : 0 < 2*(y*Y) + (q*E + Q*e) := by
      linarith only [h, mul_nonneg hq hE, mul_nonneg hQ he]
    nlinarith only [mul_pos (sub_pos.mpr h) pos, hp, sq_nonneg (q*E - Q*e)]
  nlinarith only [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hy),
    mul_nonneg (sq_nonneg b) (sub_nonneg.mpr hY),
    mul_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr cross)]

private def blend (a b : ℝ) (x v : Frame ι) : Frame ι :=
  (fun s => a*x.1 s + b*v.1 s,
   fun i => a*x.2.1 i + b*v.2.1 i,
   fun i => a*x.2.2 i + b*v.2.2 i)

private theorem blend_mem {f : Cube ι → ℝ} {x v : Frame ι}
    (hx : x ∈ region f) (hv : v ∈ region f)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
    blend a b x v ∈ region f := by
  obtain ⟨px, mx, sx, ex, Ex, yx⟩ := hx
  obtain ⟨pv, mv, sv, ev, Ev, yv⟩ := hv
  refine ⟨fun s => add_nonneg (mul_nonneg ha (px s)) (mul_nonneg hb (pv s)),
    ?_, ?_, fun i => add_nonneg (mul_nonneg ha (ex i)) (mul_nonneg hb (ev i)), ?_, ?_⟩
  · change (∑ s, (a*x.1 s + b*v.1 s)) = 1
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, mx, mv, mul_one] using hab
  · intro s hs
    simp [blend, sx s hs, sv s hs]
  · change (∑ i, (a*x.2.2 i + b*v.2.2 i)) ≤ 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    nlinarith only [hab, mul_nonneg ha (sub_nonneg.mpr Ex),
      mul_nonneg hb (sub_nonneg.mpr Ev)]
  · intro i
    have H := cone_add (marginal_nonneg px i) (ex i) (marginal_nonneg pv i)
      (ev i) (yx i) (yv i) ha hb
    simpa only [blend, marginal, Finset.sum_add_distrib, ← Finset.mul_sum] using H

private def atom (s : Finset ι) (z : ι → ℝ) : Frame ι :=
  (fun u => if u = s then 1 else 0, z, fun i => (z i)^2)

private theorem atom_mem {f : Cube ι → ℝ} {s : Finset ι} {z : ι → ℝ}
    (hs : fourierCoeff f s ≠ 0) (hout : ∀ i, i ∉ s → z i = 0)
    (hen : (∑ i, (z i)^2) ≤ 1) : atom s z ∈ region f := by
  classical
  refine ⟨?_, ?_, ?_, fun i => sq_nonneg (z i), hen, ?_⟩
  · intro u
    change 0 ≤ (if u = s then (1 : ℝ) else 0)
    split <;> norm_num
  · simp [atom]
  · intro u hu
    exact if_neg (by rintro rfl; exact hs hu)
  · intro i
    by_cases hi : i ∈ s
    · simp [atom, marginal, hi]
    · simp [atom, marginal, hi, hout i hi]

private def err (a : ι → ℝ) (x : Frame ι) : ℝ :=
  ∑ i, (a i - x.2.1 i)^2

private theorem nearest_normal {f : Cube ι → ℝ} (a : ι → ℝ) {x v : Frame ι}
    (hx : x ∈ region f) (hm : ∀ w ∈ region f, err a x ≤ err a w)
    (hv : v ∈ region f) :
    (∑ i, (a i - x.2.1 i)*(v.2.1 i - x.2.1 i)) ≤ 0 := by
  by_contra! bad
  let G := ∑ i, (a i - x.2.1 i)*(v.2.1 i - x.2.1 i)
  let H := ∑ i, (v.2.1 i - x.2.1 i)^2
  have hg : 0 < G := bad
  have hh : 0 ≤ H := Finset.sum_nonneg fun i _ => sq_nonneg _
  have den : 0 < 1+H := by linarith
  let t := min 1 (G/(1+H))
  have ht : 0 < t := lt_min (by norm_num) (div_pos hg den)
  have ht₁ : t ≤ 1 := min_le_left _ _
  have step : t*(1+H) ≤ G := (le_div_iff₀ den).mp (min_le_right _ _)
  have hmin := hm _ (blend_mem hx hv (sub_nonneg.mpr ht₁) ht.le
    (show (1-t)+t = 1 by ring))
  have expand : err a (blend (1-t) t x v) = err a x - (2*t)*G + t^2*H := by
    dsimp only [err, blend, G, H]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [expand] at hmin
  have pos : 0 < 2*G-t*H := by nlinarith only [step, ht, hg]
  nlinarith only [hmin, mul_pos ht pos]

/-- Mask-wise weighted bounds characterize the existence of a single
support mixture that certifies all weight vectors simultaneously. -/
theorem supportMix_iff_mask_test (f : Cube ι → ℝ) :
    Nonempty (FourierSupportMix f) ↔
      ∀ r : ι → ℝ, ∃ s : Finset ι, fourierCoeff f s ≠ 0 ∧
        (∑ i, fourierCoeff f {i} * r i)^2 ≤ ∑ i ∈ s, (r i)^2 := by
  classical
  constructor
  · rintro ⟨C⟩ r
    let S := Finset.univ.filter (fun s : Finset ι => fourierCoeff f s ≠ 0)
    have hn : S.Nonempty := by
      by_contra h
      have hz (s : Finset ι) : C.p s = 0 := by
        by_contra hs
        exact h ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, C.supported s hs⟩⟩
      have hm := C.mass
      simp [hz] at hm
    obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image S
      (fun u => ∑ i ∈ u, (r i)^2) hn
    exact ⟨s, (Finset.mem_filter.mp hs).2, supportMix_weighted_bound C r _
      (fun u hu => hmax u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩))⟩
  · intro test
    let a (i : ι) := fourierCoeff f {i}
    obtain ⟨s₀, hs₀, _⟩ := test (fun _ => 0)
    have hn : (region f).Nonempty := ⟨atom s₀ (fun _ => 0),
      atom_mem hs₀ (by simp) (by simp)⟩
    have cont : Continuous (err a) := by unfold err; fun_prop
    obtain ⟨x, hx, hmin⟩ := (compact_region f).exists_isMinOn hn cont.continuousOn
    let r (i : ι) := a i - x.2.1 i
    let U := ∑ i, a i * r i
    obtain ⟨s, hs, hcap⟩ := test r
    let M := ∑ i ∈ s, (r i)^2
    have cap : U^2 ≤ M := hcap
    have hm : 0 ≤ M := Finset.sum_nonneg fun i _ => sq_nonneg _
    let z (i : ι) := if i ∈ s then (U/M)*r i else 0
    have zout (i : ι) (hi : i ∉ s) : z i = 0 := if_neg hi
    have energy : (∑ i, (z i)^2) = (U/M)^2*M := calc
      _ = ∑ i ∈ s, (z i)^2 := by
        symm
        exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by simp [zout i hi]
      _ = ∑ i ∈ s, (U/M)^2*(r i)^2 :=
        Finset.sum_congr rfl fun i hi => by simp [z, hi, mul_pow]
      _ = _ := (Finset.mul_sum _ _ _).symm
    have en : (∑ i, (z i)^2) ≤ 1 := by
      rw [energy]
      by_cases h : M = 0
      · simp [h]
      · have pos := lt_of_le_of_ne hm (Ne.symm h)
        calc
          _ = U^2/M := by field_simp [h] <;> ring
          _ ≤ 1 := (div_le_iff₀ pos).mpr (by simpa using cap)
    have dot : (∑ i, r i*z i) = U := calc
      _ = ∑ i ∈ s, r i*z i := by
        symm
        exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by simp [zout i hi]
      _ = ∑ i ∈ s, (U/M)*(r i)^2 := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [show z i = (U/M)*r i from if_pos hi]
        ring
      _ = (U/M)*M := (Finset.mul_sum _ _ _).symm
      _ = U := by
        by_cases h : M = 0
        · rw [h] at cap
          have hu : U = 0 := by simpa using le_antisymm cap (sq_nonneg U)
          simp [hu]
        · exact div_mul_cancel₀ _ h
    have normal := nearest_normal a hx
      (by first | exact isMinOn_iff.mp hmin | exact hmin)
      (atom_mem hs zout en)
    change (∑ i, r i*(z i - x.2.1 i)) ≤ 0 at normal
    simp only [mul_sub, Finset.sum_sub_distrib, dot] at normal
    have hrr : (∑ i, (r i)^2) ≤ 0 := calc
      _ = ∑ i, (a i*r i - r i*x.2.1 i) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [r]
        ring
      _ = U - ∑ i, r i*x.2.1 i := by simp only [U, Finset.sum_sub_distrib]
      _ ≤ 0 := normal
    have same (i : ι) : a i = x.2.1 i := by
      have h := (Finset.single_le_sum (fun j _ => sq_nonneg (r j))
        (Finset.mem_univ i)).trans hrr
      have hz : r i = 0 := by simpa using le_antisymm h (sq_nonneg _)
      exact sub_eq_zero.mp hz
    obtain ⟨hp, mass, supp, he, hE, hy⟩ := hx
    have sq (i : ι) : (a i)^2 ≤ marginal x.1 i * x.2.2 i := by
      rw [same i]
      exact hy i
    refine ⟨{ p := x.1, q := marginal x.1, t := fun i => a i / marginal x.1 i,
              nonneg := hp, mass := mass, supported := fun s h h₀ => h (supp s h₀),
              inclusion := ?_, singleton_eq := ?_, energy := ?_ }⟩
    · intro i
      simp only [marginal, Finset.sum_filter]
    · intro i
      change a i = marginal x.1 i * (a i / marginal x.1 i)
      by_cases h : marginal x.1 i = 0
      · have H := sq i
        rw [h, zero_mul] at H
        have ha : a i = 0 := by simpa using le_antisymm H (sq_nonneg _)
        simp [h, ha]
      · field_simp [h]
    · refine (Finset.sum_le_sum ?_).trans hE
      intro i _
      by_cases h : marginal x.1 i = 0
      · simpa [h] using he i
      · have pos := lt_of_le_of_ne (marginal_nonneg hp i) (Ne.symm h)
        calc
          _ = (a i)^2 / marginal x.1 i := by field_simp [h] <;> ring
          _ ≤ _ := (div_le_iff₀ pos).mpr (by simpa [mul_comm] using sq i)

end

end SupportMixDual
```
