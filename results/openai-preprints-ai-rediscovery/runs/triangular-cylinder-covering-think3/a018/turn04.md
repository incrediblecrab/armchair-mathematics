```lean
private noncomputable def chordFrameDet (a b c : Space) : ℝ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) +
  a 1 * (b 2 * c 0 - b 0 * c 2) +
  a 2 * (b 0 * c 1 - b 1 * c 0)

/-- Every compact body has a coordinate system in which each coordinate width
is one and is realized by a chord parallel to that coordinate axis. The three
chords need not meet. -/
theorem threeAxis_adapted_full_chords (K : Set Space)
    (hK : IsCompact K) (hI : (interior K).Nonempty) :
    ∃ T : (Fin 3 → ℝ) ≃ₗ[ℝ] Space,
      (∀ i : Fin 3, ∃ p ∈ K, ∃ q ∈ K,
        p - q = T (fun j => if j = i then 1 else 0)) ∧
      (∀ p ∈ K, ∀ q ∈ K, ∀ i : Fin 3, |(T.symm (p - q)) i| ≤ 1) := by
  classical
  let S : Set Space := (fun p : Space × Space => p.1 - p.2) '' (K ×ˢ K)
  have hS : IsCompact S := (hK.prod hK).image (continuous_fst.sub continuous_snd)
  let e (i j : Fin 3) : ℝ := if j = i then 1 else 0
  let u (i : Fin 3) : Space := WithLp.toLp 2 (e i)
  obtain ⟨x,hx⟩ := hI
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  let s (i : Fin 3) := ε / (1 + ‖u i‖)
  let w (i : Fin 3) := s i • u i
  have hs (i : Fin 3) : 0 < s i := by dsimp [s]; positivity
  have hw (i : Fin 3) : w i ∈ S := by
    have he : s i * (1 + ‖u i‖) = ε :=
      div_mul_cancel₀ _ (ne_of_gt (by positivity : 0 < 1 + ‖u i‖))
    have hn : ‖w i‖ < ε := by
      rw [show w i = s i • u i from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (hs i)]
      linarith only [he,hs i]
    have hmem : x + w i ∈ Metric.ball x ε := by
      simpa [Metric.mem_ball, dist_eq_norm] using hn
    refine ⟨(x + w i,x), ⟨interior_subset (hball hmem),interior_subset hx⟩, ?_⟩
    change x + w i - x = w i
    abel
  have hij (i j : Fin 3) : (w i) j = s i * (if j = i then 1 else 0) := rfl
  have hdet : chordFrameDet (w 0) (w 1) (w 2) ≠ 0 := by
    have he : chordFrameDet (w 0) (w 1) (w 2) = s 0 * (s 1 * s 2) := by
      norm_num [chordFrameDet,hij]
    rw [he]
    exact (mul_pos (hs 0) (mul_pos (hs 1) (hs 2))).ne'
  let price (v : Space × Space × Space) := |chordFrameDet v.1 v.2.1 v.2.2|
  have hprice : Continuous price := by unfold price chordFrameDet; fun_prop
  have htriple : IsCompact (S ×ˢ (S ×ˢ S)) := hS.prod (hS.prod hS)
  have hne : (S ×ˢ (S ×ˢ S)).Nonempty := ⟨(w 0,w 1,w 2),hw 0,hw 1,hw 2⟩
  obtain ⟨⟨a,b,c⟩,habc,hmax⟩ := htriple.exists_isMaxOn hne hprice.continuousOn
  obtain ⟨ha,hb,hc⟩ := habc
  let d := chordFrameDet a b c
  have bound (z₀ z₁ z₂ : Space) (h₀ : z₀ ∈ S) (h₁ : z₁ ∈ S) (h₂ : z₂ ∈ S) :
      |chordFrameDet z₀ z₁ z₂| ≤ |d| := by
    have hm : (z₀,z₁,z₂) ∈ S ×ˢ (S ×ˢ S) := ⟨h₀,h₁,h₂⟩
    change price (z₀,z₁,z₂) ≤ price (a,b,c)
    first | exact hmax hm | exact hmax _ hm | exact (isMaxOn_iff.mp hmax) _ hm
  have hd : d ≠ 0 := abs_pos.mp ((abs_pos.mpr hdet).trans_le
    (bound _ _ _ (hw 0) (hw 1) (hw 2)))
  let L : (Fin 3 → ℝ) →ₗ[ℝ] Space :=
    { toFun := fun t => t 0 • a + t 1 • b + t 2 • c
      map_add' := by
        intro t v
        simp only [Pi.add_apply, add_smul]
        abel
      map_smul' := by
        intro r t
        change (r * t 0) • a + (r * t 1) • b + (r * t 2) • c =
          r • (t 0 • a + t 1 • b + t 2 • c)
        simp only [smul_add,smul_smul] }
  have hL (t : Fin 3 → ℝ) (i : Fin 3) :
      (L t) i = t 0 * a i + t 1 * b i + t 2 * c i := rfl
  let U (v : Space) : Fin 3 → ℝ :=
    ![chordFrameDet v b c / d, chordFrameDet a v c / d, chordFrameDet a b v / d]
  have hleft (t : Fin 3 → ℝ) : U (L t) = t := by
    funext i
    fin_cases i
    · change chordFrameDet (L t) b c / d = t 0
      apply (div_eq_iff hd).2
      simp only [d,chordFrameDet,hL]
      ring
    · change chordFrameDet a (L t) c / d = t 1
      apply (div_eq_iff hd).2
      simp only [d,chordFrameDet,hL]
      ring
    · change chordFrameDet a b (L t) / d = t 2
      apply (div_eq_iff hd).2
      simp only [d,chordFrameDet,hL]
      ring
  have hright (v : Space) : L (U v) = v := by
    ext i
    change (chordFrameDet v b c / d) * a i + (chordFrameDet a v c / d) * b i +
      (chordFrameDet a b v / d) * c i = v i
    fin_cases i <;> field_simp [hd] <;> simp only [d,chordFrameDet] <;> ring
  let T : (Fin 3 → ℝ) ≃ₗ[ℝ] Space :=
    { toFun := L
      invFun := U
      left_inv := hleft
      right_inv := hright
      map_add' := L.map_add
      map_smul' := L.map_smul }
  refine ⟨T,?_,?_⟩
  · intro i
    have hgen : T (e i) ∈ S := by
      change e i 0 • a + e i 1 • b + e i 2 • c ∈ S
      fin_cases i <;> norm_num [e] <;> assumption
    obtain ⟨⟨p,q⟩,hpq,heq⟩ := hgen
    exact ⟨p,hpq.1,q,hpq.2,heq⟩
  · intro p hp q hq i
    have hpq : p - q ∈ S := ⟨(p,q),⟨hp,hq⟩,rfl⟩
    have ratio (N : ℝ) (hN : |N| ≤ |d|) : |N / d| ≤ 1 := by
      rw [abs_div]
      exact (div_le_one (abs_pos.mpr hd)).2 hN
    fin_cases i
    · exact ratio _ (bound _ _ _ hpq hb hc)
    · exact ratio _ (bound _ _ _ ha hpq hc)
    · exact ratio _ (bound _ _ _ ha hb hpq)

/-- For a centrally symmetric body the three full chords can be centered
simultaneously. Their convex hull and the enclosing coordinate box have
the same six axial intercepts. -/
theorem threeAxis_centered_cross_box (K : Set Space) (hK : IsConvexBody K)
    (hs : ∀ x ∈ K, -x ∈ K) :
    ∃ T : (Fin 3 → ℝ) ≃ₗ[ℝ] Space,
      (convexHull ℝ {z : Space | ∃ i : Fin 3,
        let v := (1/2 : ℝ) • T (fun j => if j = i then 1 else 0)
        z = v ∨ z = -v} ⊆ K) ∧
      (∀ z ∈ K, ∀ i : Fin 3, |(T.symm z) i| ≤ 1/2) := by
  obtain ⟨T,haxis,hwidth⟩ := threeAxis_adapted_full_chords K hK.1 hK.2.2
  refine ⟨T,?_,?_⟩
  · apply convexHull_min _ hK.2.1
    rintro z ⟨i,hz⟩
    obtain ⟨p,hp,q,hq,he⟩ := haxis i
    have hm := hK.2.1 hp (hs q hq) (a := (1/2 : ℝ)) (b := (1/2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
    have hmid : (1/2 : ℝ) • p + (1/2 : ℝ) • (-q) = (1/2 : ℝ) • (p-q) := by module
    rw [hmid,he] at hm
    rcases hz with hz | hz
    · exact hz ▸ hm
    · exact hz ▸ hs _ hm
  · intro z hz i
    have h := hwidth z hz (-z) (hs z hz) i
    have he : z - -z = (2 : ℝ) • z := by module
    rw [he,map_smul] at h
    change |2 * (T.symm z) i| ≤ 1 at h
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
    linarith
```
