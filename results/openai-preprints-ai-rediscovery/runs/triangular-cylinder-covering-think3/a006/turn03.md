```lean
theorem oppositeEdge_sharp_weighted_repair_chord (p q : ℝ) :
    let U := max 1 |p|
    let V := max 1 |q|
    let load := fun a b : ℝ => ∫ s : ℝ in 0..1,
      (b-a) / max (a+s*(b-a)) (1-(a+s*(b-a)))
    IsGreatest {w : ℝ | ∃ a b x y : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧
      |x| ≤ 1-a ∧ |x+p*(b-a)| ≤ 1-b ∧
      |y| ≤ a ∧ |y+q*(b-a)| ≤ b ∧ w = load a b}
      (load ((V-1)/(U+V)) ((V+1)/(U+V))) := by
  intro U V load
  have hU : 1 ≤ U := le_max_left _ _
  have hV : 1 ≤ V := le_max_left _ _
  have hp : |p| ≤ U := le_max_right _ _
  have hq : |q| ≤ V := le_max_right _ _
  have hS : 0 < U+V := by linarith
  let a := (V-1)/(U+V)
  let b := (V+1)/(U+V)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hV) hS.le
  have hb : b ≤ 1 := (div_le_one hS).mpr (by linarith)
  have hd : 0 < b-a := by
    dsimp only [a,b]
    rw [← sub_div]
    exact div_pos (by linarith) hS
  have eU : U*(b-a) = 2-a-b := by
    dsimp only [a,b]
    field_simp [hS.ne'] <;> ring
  have eV : V*(b-a) = a+b := by
    dsimp only [a,b]
    field_simp [hS.ne'] <;> ring
  constructor
  · have fit (d A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (h : |d| ≤ A+B) :
        ∃ x : ℝ, |x| ≤ A ∧ |x+d| ≤ B := by
      obtain ⟨hl,hr⟩ := abs_le.mp h
      let x := max (-A) (-B-d)
      have h₁ : -A ≤ x := le_max_left _ _
      have h₂ : -B-d ≤ x := le_max_right _ _
      have h₃ : x ≤ A := max_le (by linarith) (by linarith)
      have h₄ : x ≤ B-d := max_le (by linarith) (by linarith)
      exact ⟨x, abs_le.mpr ⟨h₁,h₃⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    have px : |p*(b-a)| ≤ (1-a)+(1-b) := by
      rw [abs_mul, abs_of_nonneg hd.le]
      linarith only [mul_le_mul_of_nonneg_right hp hd.le, eU]
    have qy : |q*(b-a)| ≤ a+b := by
      rw [abs_mul, abs_of_nonneg hd.le, ← eV]
      exact mul_le_mul_of_nonneg_right hq hd.le
    obtain ⟨x,hx,hx'⟩ := fit _ _ _ (by linarith) (by linarith) px
    obtain ⟨y,hy,hy'⟩ := fit _ _ _ ha (by linarith) qy
    exact ⟨a,b,x,y,ha,(sub_pos.mp hd).le,hb,hx,hx',hy,hy',rfl⟩
  · rintro w ⟨u,v,x,y,hu,huv,hv,hx,hx',hy,hy',rfl⟩
    change load u v ≤ load a b
    have move (k z : ℝ) : |k| * (v-u) ≤ |z+k*(v-u)| + |z| := by
      have h := abs_add_le (z+k*(v-u)) (-z)
      rw [show z+k*(v-u)+ -z = k*(v-u) by ring, abs_neg, abs_mul,
        abs_of_nonneg (sub_nonneg.mpr huv)] at h
      exact h
    have pu : U*(v-u) ≤ 2-u-v := by
      change max 1 |p| * (v-u) ≤ _
      rcases le_total |p| 1 with h | h
      · rw [max_eq_left h, one_mul]
        linarith
      · rw [max_eq_right h]
        linarith only [move p x, hx, hx']
    have qv : V*(v-u) ≤ u+v := by
      change max 1 |q| * (v-u) ≤ _
      rcases le_total |q| 1 with h | h
      · rw [max_eq_left h, one_mul]
        linarith
      · rw [max_eq_right h]
        linarith only [move q y, hy, hy']
    have hl : (v-u)*a ≤ (b-a)*u := by
      have e : (V*(b-a))*(v-u) = (a+b)*(v-u) := by rw [eV]
      nlinarith only [mul_le_mul_of_nonneg_right qv hd.le, e]
    have hr : (v-u)*(1-a) ≤ (b-a)*(1-u) := by
      have e : (U*(b-a))*(v-u) = (2-a-b)*(v-u) := by rw [eU]
      nlinarith only [mul_le_mul_of_nonneg_right pu hd.le, e]
    have pos (t : ℝ) : 0 < max t (1-t) := by
      linarith only [le_max_left t (1-t), le_max_right t (1-t)]
    have cont (i j : ℝ) : Continuous (fun s : ℝ =>
        (j-i) / max (i+s*(j-i)) (1-(i+s*(j-i)))) := by
      have h : Continuous (fun s : ℝ => i+s*(j-i)) :=
        continuous_const.add (continuous_id.mul continuous_const)
      exact continuous_const.div (h.max (continuous_const.sub h)) (fun s => (pos _).ne')
    apply intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1)
      ((cont u v).intervalIntegrable _ _) ((cont a b).intervalIntegrable _ _)
    intro s _
    apply (div_le_div_iff₀ (pos _) (pos _)).mpr
    rcases le_total (1-(a+s*(b-a))) (a+s*(b-a)) with h | h
    · rw [max_eq_left h]
      calc
        _ ≤ (b-a)*(u+s*(v-u)) := by nlinarith only [hl]
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) hd.le
    · rw [max_eq_right h]
      calc
        _ ≤ (b-a)*(1-(u+s*(v-u))) := by nlinarith only [hr]
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hd.le

/-- Charge a transverse cylinder only for the portions of its lines inside
the tetrahedron. `B` is its intercept set at height zero. -/
theorem oppositeEdge_transverse_repair_mass (p q : ℝ) (B : Set (ℝ × ℝ)) :
    let U := max 1 |p|
    let V := max 1 |q|
    let a := (V-1)/(U+V)
    let b := (V+1)/(U+V)
    let L := ∫ s : ℝ in 0..1, (b-a) / max (a+s*(b-a)) (1-(a+s*(b-a)))
    (∫⁻ z in B, ∫⁻ t in {t : ℝ | t ∈ Icc 0 1 ∧
      |z.1+p*t| ≤ 1-t ∧ |z.2+q*t| ≤ t},
      ENNReal.ofReal (1 / max t (1-t))) ≤ ENNReal.ofReal L * volume B := by
  intro U V a b L
  let w (t : ℝ) := 1 / max t (1-t)
  let S (z : ℝ × ℝ) := {t : ℝ | t ∈ Icc 0 1 ∧
    |z.1+p*t| ≤ 1-t ∧ |z.2+q*t| ≤ t}
  have pos (t : ℝ) : 0 < max t (1-t) := by
    linarith only [le_max_left t (1-t), le_max_right t (1-t)]
  have hw : Continuous w :=
    continuous_const.div (continuous_id.max (continuous_const.sub continuous_id))
      (fun t => (pos t).ne')
  have hw₀ (t : ℝ) : 0 ≤ w t := one_div_nonneg.mpr (pos t).le
  have reparam (i j : ℝ) (hij : i ≤ j) :
      (∫ t in i..j, w t) =
        ∫ s : ℝ in 0..1, (j-i) / max (i+s*(j-i)) (1-(i+s*(j-i))) := by
    rcases eq_or_lt_of_le hij with he | hlt
    · subst j
      simp
    let d := j-i
    have hd : d ≠ 0 := (sub_pos.mpr hlt).ne'
    let f (v : ℝ) := w (v+i)
    have hm : (∫ s in (0:ℝ)..1, f (s*d)) =
        d⁻¹ • ∫ v in 0*d..1*d, f v := by
      apply intervalIntegral.integral_comp_mul_right <;> assumption
    have ha : (∫ v in (0:ℝ)..d, f v) = ∫ t in 0+i..d+i, w t := by
      change (∫ v in (0:ℝ)..d, w (v+i)) = _
      apply intervalIntegral.integral_comp_add_right
    have e : (∫ s : ℝ in 0..1, (j-i) / max (i+s*(j-i)) (1-(i+s*(j-i)))) =
        ∫ s in (0:ℝ)..1, d * f (s*d) := by
      apply intervalIntegral.integral_congr
      intro s _
      simp [d, f, w, div_eq_mul_inv, add_comm i (s*(j-i))]
    rw [e, intervalIntegral.integral_const_mul, hm, zero_mul, one_mul, ha, zero_add,
      show d+i=j by dsimp [d]; ring, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hd, one_mul]
  have fiber (z : ℝ × ℝ) :
      (∫⁻ t in S z, ENNReal.ofReal (w t)) ≤ ENNReal.ofReal L := by
    by_cases hn : (S z).Nonempty
    · have hs : S z ⊆ Icc (0:ℝ) 1 := fun _ ht => ht.1
      have hcl : IsClosed (S z) := by
        change IsClosed (Icc (0:ℝ) 1 ∩
          ({t : ℝ | |z.1+p*t| ≤ 1-t} ∩ {t : ℝ | |z.2+q*t| ≤ t}))
        apply isClosed_Icc.inter
        apply IsClosed.inter
        · apply isClosed_le <;> fun_prop
        · apply isClosed_le <;> fun_prop
      have hcomp := isCompact_Icc.of_isClosed_subset hcl hs
      obtain ⟨i,hi,hlo⟩ : ∃ i, IsLeast (S z) i := by
        first | exact hcomp.exists_isLeast hn | exact?
      obtain ⟨j,hj,hhi⟩ : ∃ j, IsGreatest (S z) j := by
        first | exact hcomp.exists_isGreatest hn | exact?
      have hij := hlo hj
      have hsub : S z ⊆ Icc i j := fun t ht => ⟨hlo ht,hhi ht⟩
      have hg : (∫ t in i..j, w t) ≤ L := by
        rw [reparam i j hij]
        refine (oppositeEdge_sharp_weighted_repair_chord p q).2
          ⟨i,j,z.1+p*i,z.2+q*i,hi.1.1,hij,hj.1.2,hi.2.1,?_,hi.2.2,?_,rfl⟩
        · rw [show z.1+p*i+p*(j-i) = z.1+p*j by ring]
          exact hj.2.1
        · rw [show z.2+q*i+q*(j-i) = z.2+q*j by ring]
          exact hj.2.2
      have hwi : IntegrableOn w (Icc i j) volume := hw.continuousOn.integrableOn_Icc
      calc
        _ ≤ ∫⁻ t in Icc i j, ENNReal.ofReal (w t) := by
          first | exact lintegral_mono_set hsub
                | exact lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl
        _ = ENNReal.ofReal (∫ t in Icc i j, w t) :=
          (ofReal_integral_eq_lintegral_ofReal hwi (Filter.Eventually.of_forall hw₀)).symm
        _ ≤ ENNReal.ofReal L := by
          apply ENNReal.ofReal_le_ofReal
          rwa [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hij]
    · simp [Set.not_nonempty_iff_eq_empty.mp hn]
  calc
    _ ≤ ∫⁻ _ : ℝ × ℝ in B, ENNReal.ofReal L := lintegral_mono fiber
    _ = _ := by simp
```
