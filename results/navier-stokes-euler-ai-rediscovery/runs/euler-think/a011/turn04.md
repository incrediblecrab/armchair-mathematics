```lean
theorem circulation_eq_cone_vorticity
    (w : CircleCascade.X → CircleCascade.X) (hw : ContDiff ℝ 1 w)
    (o : CircleCascade.X) (γ J : ℝ → CircleCascade.X)
    (cJ : ContinuousOn J (Icc (0 : ℝ) 1))
    (closed : γ 0 = γ 1)
    (tangent : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt γ (J s) s) :
    (∫ s in (0 : ℝ)..1, inner ℝ (w (γ s)) (J s)) =
      ∫ s in (0 : ℝ)..1, ∫ r in (0 : ℝ)..1, r *
        (inner ℝ (fderiv ℝ w (o + r • (γ s - o)) (γ s - o)) (J s) -
         inner ℝ (fderiv ℝ w (o + r • (γ s - o)) (J s)) (γ s - o)) := by
  let I := Icc (0 : ℝ) 1
  let R := I ×ˢ I
  let q := fun s => γ s - o
  let y := fun s (r : ℝ) => o + r • q s
  let m := fun s r => w (y s r)
  let A := fun s r => fderiv ℝ w (y s r)
  let F := fun s r => r * inner ℝ (m s r) (J s)
  let G := fun s r => inner ℝ (m s r) (q s)
  let K := fun s r => inner ℝ (m s r) (J s) + r * inner ℝ (A s r (J s)) (q s)
  let H := fun s r => r * (inner ℝ (A s r (q s)) (J s) - inner ℝ (A s r (J s)) (q s))
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have dq (s : ℝ) (hs : s ∈ I) : HasDerivAt q (J s) s := (tangent s hs).sub_const o
  have cq : ContinuousOn q I := fun s hs => (dq s hs).continuousAt.continuousWithinAt
  have cqR : ContinuousOn (fun z : ℝ × ℝ => q z.1) R :=
    cq.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have cJR : ContinuousOn (fun z : ℝ × ℝ => J z.1) R :=
    cJ.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have cy : ContinuousOn (Function.uncurry y) R :=
    continuousOn_const.add (continuous_snd.continuousOn.smul cqR)
  have cm : ContinuousOn (Function.uncurry m) R := hw.continuous.comp_continuousOn cy
  have cA : ContinuousOn (Function.uncurry A) R :=
    (hw.continuous_fderiv (by simp)).comp_continuousOn cy
  have ci {f g : ℝ × ℝ → CircleCascade.X} (hf : ContinuousOn f R) (hg : ContinuousOn g R) :
      ContinuousOn (fun z => inner ℝ (f z) (g z)) R :=
    continuous_inner.comp_continuousOn (hf.prodMk hg)
  have cK : ContinuousOn (Function.uncurry K) R :=
    (ci cm cJR).add (continuous_snd.continuousOn.mul (ci (cA.clm_apply cJR) cqR))
  have cH : ContinuousOn (Function.uncurry H) R :=
    continuous_snd.continuousOn.mul ((ci (cA.clm_apply cqR) cJR).sub (ci (cA.clm_apply cJR) cqR))
  have innerD {f g : ℝ → CircleCascade.X} {df dg : CircleCascade.X} {a : ℝ}
      (hf : HasDerivAt f df a) (hg : HasDerivAt g dg a) :
      HasDerivAt (fun z => inner ℝ (f z) (g z))
        (inner ℝ df (g a) + inner ℝ (f a) dg) a := by
    simpa only [add_comm, real_inner_comm] using hf.inner ℝ hg
  have dw (x : CircleCascade.X) : HasFDerivAt w (fderiv ℝ w x) x :=
    (hw.differentiable (by simp) x).hasFDerivAt
  have dyr (s r : ℝ) : HasDerivAt (y s) (q s) r := by
    simpa [y] using (((hasDerivAt_id r).smul (hasDerivAt_const r (q s))).const_add o)
  have dys (s : ℝ) (hs : s ∈ I) (r : ℝ) :
      HasDerivAt (fun a => y a r) (r • J s) s := by
    simpa [y] using (((hasDerivAt_const s r).smul (dq s hs)).const_add o)
  have drF (s r : ℝ) : HasDerivAt (F s) (K s r + H s r) r := by
    have dm : HasDerivAt (m s) (A s r (q s)) r :=
      (dw (y s r)).comp_hasDerivAt r (dyr s r)
    have he := (hasDerivAt_id r).mul (innerD dm (hasDerivAt_const r (J s)))
    convert he using 1 <;> simp [F, K, H] <;> ring
  have dsG (s : ℝ) (hs : s ∈ I) (r : ℝ) :
      HasDerivAt (fun a => G a r) (K s r) s := by
    have he := (dw (y s r)).comp_hasDerivAt s (dys s hs r)
    have dm : HasDerivAt (fun a => m a r) (r • A s r (J s)) s := by
      simpa only [m, A, Function.comp_def, map_smul] using he
    simpa [G, K, real_inner_smul_left, add_comm] using innerD dm (dq s hs)
  have col (f : ℝ → ℝ → ℝ) (cf : ContinuousOn (Function.uncurry f) R)
      (s : ℝ) (hs : s ∈ I) : IntervalIntegrable (f s) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h01]
    exact cf.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hr => ⟨hs, hr⟩)
  have y1 (s : ℝ) : y s 1 = γ s := by dsimp [y, q]; rw [one_smul]; abel
  have radial (s : ℝ) (hs : s ∈ I) : inner ℝ (w (γ s)) (J s) =
      (∫ r in (0 : ℝ)..1, K s r) + ∫ r in (0 : ℝ)..1, H s r := by
    have hk := col K cK s hs
    have hh := col H cH s hs
    rw [← intervalIntegral.integral_add hk hh]
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (f := F s) (f' := fun r => K s r + H s r) (fun r _ => drF s r) (hk.add hh)
    simpa only [F, m, y1, one_mul, zero_mul, sub_zero] using he.symm
  have loop (r : ℝ) (hr : r ∈ I) : (∫ s in (0 : ℝ)..1, K s r) = 0 := by
    have hi : IntervalIntegrable (fun s => K s r) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le h01]
      exact cK.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hs => ⟨hs, hr⟩)
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (f := fun s => G s r) (f' := fun s => K s r)
      (fun s hs => dsG s (by simpa only [I, uIcc_of_le h01] using hs) r) hi
    simpa only [G, m, y, q, closed, sub_self] using he
  have onprod (f : ℝ → ℝ → ℝ) (cf : ContinuousOn (Function.uncurry f) R) :
      Integrable (Function.uncurry f)
        ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    have hcomp : IsCompact R := isCompact_Icc.prod isCompact_Icc
    have hl : IntegrableOn (Function.uncurry f) R (volume.prod volume) :=
      cf.integrableOn_compact hcomp
    have hs : IntegrableOn (Function.uncurry f) (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1)
        (volume.prod volume) :=
      hl.mono_set (fun z hz => ⟨⟨hz.1.1.le, hz.1.2⟩, ⟨hz.2.1.le, hz.2.2⟩⟩)
    simpa only [IntegrableOn, Measure.prod_restrict, measurableSet_Ioc] using hs
  have outer (f : ℝ → ℝ → ℝ) (cf : ContinuousOn (Function.uncurry f) R) :
      IntervalIntegrable (fun s => ∫ r in (0 : ℝ)..1, f s r) volume 0 1 := by
    constructor
    · simp only [intervalIntegral.integral_of_le h01]
      first
      | exact (onprod f cf).integral_prod_left
      | exact (onprod f cf).integral_prod_right
    · simp [Ioc_eq_empty_of_le h01]
  have zeroK : (∫ s in (0 : ℝ)..1, ∫ r in (0 : ℝ)..1, K s r) = 0 := calc
    _ = ∫ r in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, K s r := by
      simp only [intervalIntegral.integral_of_le h01]
      exact integral_integral_swap (onprod K cK)
    _ = ∫ _r in (0 : ℝ)..1, (0 : ℝ) :=
      intervalIntegral.integral_congr (fun r hr =>
        loop r (by simpa only [I, uIcc_of_le h01] using hr))
    _ = 0 := by simp
  change _ = ∫ s in (0 : ℝ)..1, ∫ r in (0 : ℝ)..1, H s r
  calc
    _ = ∫ s in (0 : ℝ)..1, ((∫ r in (0 : ℝ)..1, K s r) + ∫ r in (0 : ℝ)..1, H s r) :=
      intervalIntegral.integral_congr (fun s hs =>
        radial s (by simpa only [I, uIcc_of_le h01] using hs))
    _ = _ := by rw [intervalIntegral.integral_add (outer K cK) (outer H cH), zeroK, zero_add]
```
