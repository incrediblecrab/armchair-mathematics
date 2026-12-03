```lean
open Set Filter Topology
namespace ZoomWindow

abbrev X := EuclideanSpace ℝ (Fin 3)

theorem zoom_vorticity_balance_at (w : X × ℝ → ℝ) (D : (X × ℝ) →L[ℝ] ℝ)
    (x₀ y : X) (T τ n F : ℝ) (r s : ℝ → ℝ)
    (hr : HasDerivAt r (-(r τ / 2)) τ) (hs : HasDerivAt s (-(s τ)) τ)
    (hw : HasFDerivAt w D (x₀ + r τ • y, T - s τ))
    (hphys : D (0,1) + n = F) :
    deriv (fun u => s u * w (x₀ + r u • y, T - s u)) τ +
      s τ * w (x₀ + r τ • y,T - s τ) + s τ * r τ / 2 * D (y,0) +
      s τ ^ 2 * n = s τ ^ 2 * F := by
  have hx := (hasDerivAt_const τ x₀).add (hr.smul_const y)
  have ht := (hasDerivAt_const τ T).sub hs
  have hp := hx.prodMk ht
  have h := (hs.mul (hw.comp_hasDerivAt τ hp)).deriv
  change deriv (fun u => s u * w (x₀ + r u • y, T - s u)) τ = _ at h
  rw [h]
  have hv : (0 + (-(r τ / 2)) • y, (0 : ℝ) - -s τ) =
      (-(r τ / 2)) • (y,(0 : ℝ)) + s τ • ((0 : X),(1 : ℝ)) := by
    apply Prod.ext <;> simp
  rw [hv, map_add, map_smul, map_smul]
  simp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  rw [← hphys]
  ring

theorem window_estimate {g r : ℝ → ℝ} {a h q ε η : ℝ} (hh : 0 < h)
    (hc : ContinuousOn g (Icc a (a+h)))
    (hd : DifferentiableOn ℝ g (Ioo a (a+h)))
    (hbal : ∀ c ∈ Ioo a (a+h), |deriv g c + r c| ≤ η)
    (hnear : ∀ c ∈ Ioo a (a+h), |r c - q| ≤ ε) :
    |(g (a+h) - g a) / h + q| ≤ η + ε := by
  obtain ⟨c,hc',he⟩ := exists_deriv_eq_slope g (show a < a+h by linarith) hc hd
  rw [show a+h-a=h by ring] at he
  calc
    _ = |(deriv g c + r c) + (q - r c)| := by rw [he]; ring_nf
    _ ≤ |deriv g c + r c| + |q - r c| := abs_add_le ..
    _ ≤ η + ε := add_le_add (hbal c hc') (by rw [abs_sub_comm]; exact hnear c hc')

theorem no_trapped_window {g r : ℝ → ℝ} {a h q u : ℝ} (hh : 0 < h) (hq : q ≠ 0)
    (hc : ContinuousOn g (Icc a (a+h)))
    (hd : DifferentiableOn ℝ g (Ioo a (a+h)))
    (hbal : ∀ c ∈ Ioo a (a+h), |deriv g c + r c| ≤ |q| / 4)
    (hnear : ∀ c ∈ Ioo a (a+h), |r c - q| ≤ |q| / 4)
    (hstart : |g a - u| ≤ h * |q| / 8) :
    h * |q| / 8 < |g (a+h) - u| := by
  by_contra! hstay
  have hw := window_estimate hh hc hd hbal hnear
  have hΔ : |(g (a+h) - g a) / h| ≤ |q| / 4 := by
    rw [abs_div, abs_of_pos hh, div_le_iff₀ hh]
    linarith [abs_sub_le (g (a+h)) u (g a), abs_sub_comm u (g a)]
  have he : |q| ≤ |(g (a+h) - g a) / h + q| + |(g (a+h) - g a) / h| := by
    simpa only [add_sub_cancel_left] using
      abs_sub ((g (a+h) - g a) / h + q) ((g (a+h) - g a) / h)
  linarith [abs_pos.mpr hq]

theorem compact_finite_tests {A J : Type*} [TopologicalSpace A] {K : Set A}
    (hK : IsCompact K) (radius : J → ℝ) (q : A → J → ℝ)
    (hc : ∀ j, Continuous (fun a => q a j))
    (hdetect : ∀ a ∈ K, ∃ j, q a j ≠ 0) :
    ∃ (H : Finset J) (n : ℕ) (O : Set A), IsOpen O ∧ K ⊆ O ∧
      ∀ a ∈ O, ∃ j ∈ H, radius j < (n : ℝ) + 1 ∧
        1 / ((n : ℝ) + 1) < |q a j| := by
  classical
  let G (i : J × ℕ) : Set A :=
    {a | radius i.1 < (i.2 : ℝ) + 1 ∧ 1 / ((i.2 : ℝ) + 1) < |q a i.1|}
  have ho (i) : IsOpen (G i) := IsOpen.inter isOpen_const
    (isOpen_lt continuous_const (hc i.1).abs)
  have hcov : K ⊆ ⋃ i, G i := by
    intro a ha
    obtain ⟨j,hj⟩ := hdetect a ha
    have hpos := abs_pos.mpr hj
    obtain ⟨n,hn⟩ := exists_nat_gt (max (radius j) (1 / |q a j|))
    have hr := (le_max_left (radius j) (1 / |q a j|)).trans_lt hn
    have hv := (div_lt_iff₀ hpos).1 ((le_max_right (radius j) (1 / |q a j|)).trans_lt hn)
    refine mem_iUnion.mpr ⟨(j,n), ?_⟩
    change radius j < (n : ℝ) + 1 ∧ 1 / ((n : ℝ) + 1) < |q a j|
    exact ⟨by linarith, (div_lt_iff₀ (by positivity)).2 (by nlinarith)⟩
  obtain ⟨S,hS⟩ := hK.elim_finite_subcover G ho hcov
  refine ⟨S.image Prod.fst, S.sup Prod.snd, ⋃ i ∈ S, G i,
    isOpen_iUnion (fun i => isOpen_iUnion (fun _ => ho i)), hS, ?_⟩
  intro a ha
  obtain ⟨i,hi⟩ := mem_iUnion.mp ha
  obtain ⟨hiS,hi⟩ := mem_iUnion.mp hi
  have hn : i.2 ≤ S.sup Prod.snd := Finset.le_sup (f := Prod.snd) hiS
  have hle : (i.2 : ℝ) + 1 ≤ ((S.sup Prod.snd : ℕ) : ℝ) + 1 := by
    exact_mod_cast Nat.succ_le_succ hn
  exact ⟨i.1, Finset.mem_image_of_mem _ hiS, hi.1.trans_le hle,
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) hle).trans_lt hi.2⟩

theorem compact_drift {A J I : Type*} [TopologicalSpace A] {K : Set A}
    (hK : IsCompact K) (radius : J → ℝ) (q : A → J → ℝ)
    (hc : ∀ j, Continuous (fun a => q a j))
    (hdetect : ∀ a ∈ K, ∃ j, q a j ≠ 0)
    {l : Filter I} (V : I → A) (d : I → J → ℝ)
    (hbal : ∀ j, Tendsto (fun i => d i j + q (V i) j) l (𝓝 0)) :
    ∃ (H : Finset J) (n : ℕ) (O : Set A), IsOpen O ∧ K ⊆ O ∧
      ∀ᶠ i in l, V i ∈ O → ∃ j ∈ H, radius j < (n : ℝ) + 1 ∧
        1 / ((n : ℝ) + 1) / 2 < |d i j| := by
  classical
  obtain ⟨H,n,O,ho,hK',hO⟩ := compact_finite_tests hK radius q hc hdetect
  let δ : ℝ := 1 / ((n : ℝ) + 1)
  have hj (j : J) : ∀ᶠ i in l, |d i j + q (V i) j| < δ / 2 := by
    have hp : 0 < δ / 2 := by dsimp [δ]; positivity
    simpa only [Real.dist_eq, sub_zero] using (Metric.tendsto_nhds.mp (hbal j)) _ hp
  have hall (S : Finset J) : ∀ᶠ i in l, ∀ j ∈ S, |d i j + q (V i) j| < δ / 2 := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert j S _ ih =>
      filter_upwards [hj j, ih] with i hi hi'
      simpa only [Finset.forall_mem_insert] using And.intro hi hi'
  refine ⟨H,n,O,ho,hK',?_⟩
  filter_upwards [hall H] with i hi
  intro hx
  obtain ⟨j,hjH,hr,hq⟩ := hO _ hx
  refine ⟨j,hjH,hr,?_⟩
  change δ < |q (V i) j| at hq
  change δ / 2 < |d i j|
  have htri : |q (V i) j| ≤ |d i j + q (V i) j| + |d i j| := by
    simpa only [add_sub_cancel_left] using abs_sub (d i j + q (V i) j) (d i j)
  linarith [hi j hjH]

end ZoomWindow
```
