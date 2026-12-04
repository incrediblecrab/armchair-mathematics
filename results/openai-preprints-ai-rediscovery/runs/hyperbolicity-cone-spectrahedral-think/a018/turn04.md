```lean
open scoped BigOperators Topology
open Set Filter

private theorem marked_segment_factors_nonneg {n : ℕ} (r : Fin n → ℝ)
    (h : ∀ t ∈ Ioc (0 : ℝ) 1, (∏ i, ((1 - t) * r i + t)) ≠ 0) :
    ∀ i, 0 ≤ r i := by
  intro i
  by_contra! hi
  let t := -r i / (1 - r i)
  have hd : 0 < 1 - r i := by linarith
  have ht : t ∈ Ioc (0 : ℝ) 1 :=
    ⟨div_pos (neg_pos.mpr hi) hd, (div_le_iff₀ hd).2 (by linarith)⟩
  apply h t ht
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  dsimp [t]
  field_simp [hd.ne'] <;> ring

private theorem marked_split_strip (n : ℕ) (F : ℝ × ℝ → ℝ) (hF : Continuous F)
    (hfac : ∀ s ∈ Icc (0 : ℝ) 1, ∃ r : Fin n → ℝ, ∀ t : ℝ,
      F (s,t) = ∏ i, ((1-t) * r i + t))
    (hstart : ∀ t ∈ Icc (0 : ℝ) 1, F (0,t) ≠ 0)
    (hedge : ∀ s ∈ Ico (0 : ℝ) 1, F (s,0) ≠ 0) :
    ∀ t ∈ Ioc (0 : ℝ) 1, F (1,t) ≠ 0 := by
  classical
  let U : Set ℝ := {s | ∀ t ∈ Icc (0 : ℝ) 1, F (s,t) ≠ 0}
  let K : Set ℝ := ⋂ t : Ioc (0 : ℝ) 1, {s | (t : ℝ)^n ≤ F (s,t)}
  have hU : IsOpen U := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro s hs
    let H : ℝ × ℝ → ℝ := fun q => F (q.1 + s, q.2)
    have hH : Continuous H := hF.comp ((continuous_fst.add continuous_const).prodMk continuous_snd)
    have havoid := contraction_avoid_compact_roots H hH (a := 0) (b := 1)
      (fun t ht => by simpa [H] using hs t ht)
    have hc : Continuous (fun y : ℝ => y - s) := by fun_prop
    have hsub : Tendsto (fun y : ℝ => y - s) (𝓝 s) (𝓝 0) := by
      simpa only [sub_self] using hc.tendsto s
    filter_upwards [hsub.eventually havoid] with y hy
    simpa [U, H] using hy
  have hK : IsClosed K := isClosed_iInter fun t =>
    isClosed_le continuous_const (hF.comp (continuous_id.prodMk continuous_const))
  have hUK (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (hu : s ∈ U) : s ∈ K := by
    obtain ⟨r, hr⟩ := hfac s hs
    have hr0 := marked_segment_factors_nonneg r (fun t ht => by
      rw [← hr]
      exact hu t ⟨ht.1.le, ht.2⟩)
    apply mem_iInter.mpr
    intro t
    change (t : ℝ)^n ≤ F (s,t)
    rw [hr]
    have hprod (S : Finset (Fin n)) :
        (∏ _i ∈ S, (t : ℝ)) ≤ ∏ i ∈ S, ((1 - (t : ℝ)) * r i + (t : ℝ)) := by
      induction S using Finset.induction_on with
      | empty => simp
      | insert i S hi ih =>
        simp only [Finset.prod_insert hi]
        have hterm : (t : ℝ) ≤ (1 - (t : ℝ)) * r i + (t : ℝ) := by
          linarith only [mul_nonneg (sub_nonneg.mpr t.property.2) (hr0 i)]
        exact mul_le_mul hterm ih (Finset.prod_nonneg (fun _ _ => t.property.1.le))
          (t.property.1.le.trans hterm)
    simpa using hprod Finset.univ
  have hKU (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) (hk : s ∈ K) : s ∈ U := by
    intro t ht
    rcases ht.1.eq_or_lt with he | hp
    · rw [← he]
      exact hedge s hs
    · have h := mem_iInter.mp hk (⟨t,hp,ht.2⟩ : Ioc (0 : ℝ) 1)
      exact (lt_of_lt_of_le (pow_pos hp n) h).ne'
  have sub : Ico (0 : ℝ) 1 ⊆ K := by
    intro s hs
    by_contra hn
    have cov : Ico (0 : ℝ) 1 ⊆ U ∪ Kᶜ := by
      intro z hz
      by_cases hk : z ∈ K
      · exact Or.inl (hKU z hz hk)
      · exact Or.inr hk
    obtain ⟨v,hv,hu,hnk⟩ :=
      isPreconnected_Ico U Kᶜ hU hK.isOpen_compl cov
        ⟨0, ⟨le_rfl, zero_lt_one⟩, hstart⟩ ⟨s, hs, hn⟩
    exact hnk (hUK v ⟨hv.1,hv.2.le⟩ hu)
  have h1 : (1 : ℝ) ∈ K := by
    apply closure_minimal sub hK
    rw [closure_Ico (by norm_num)]
    exact ⟨zero_le_one, le_rfl⟩
  intro t ht
  have h := mem_iInter.mp h1 (⟨t,ht⟩ : Ioc (0 : ℝ) 1)
  exact (lt_of_lt_of_le (pow_pos ht.1 n) h).ne'

theorem marked_cone_eq_of_split_directions {ι : Type} (p : MvPolynomial ι ℝ)
    (e f : ι → ℝ) (n : ℕ)
    (hsplit : ∀ v : ι → ℝ, v = e ∨ v = f → ∀ x : ι → ℝ, ∃ r : Fin n → ℝ,
      (∀ z : ℂ, Polynomial.aeval z (linePolynomial p v x) =
        (MvPolynomial.eval v p : ℂ) * ∏ i, (z - (r i : ℂ))) ∧
      (∀ t : ℝ, MvPolynomial.eval ((1-t) • x + t • v) p =
        MvPolynomial.eval v p * ∏ i, ((1-t) * r i + t)))
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, MvPolynomial.eval ((1-t) • e + t • f) p ≠ 0) :
    hyperbolicityCone p e = hyperbolicityCone p f := by
  classical
  have hcont (q : MvPolynomial ι ℝ) : Continuous (fun x : ι → ℝ => MvPolynomial.eval x q) := by
    induction q using MvPolynomial.induction_on with
    | C a => simpa only [MvPolynomial.eval_C] using
        (continuous_const : Continuous (fun _ : ι → ℝ => a))
    | add a b ha hb =>
      simp only [map_add]
      first
      | exact ha.fun_add hb
      | exact continuous_add.comp (ha.prodMk hb)
      | simpa only [Pi.add_def] using ha.add hb
    | mul_X a i ha =>
      simp only [map_mul, MvPolynomial.eval_X]
      first
      | exact ha.fun_mul (continuous_apply i)
      | exact continuous_mul.comp (ha.prodMk (continuous_apply i))
      | simpa only [Pi.mul_def] using ha.mul (continuous_apply i)
  have transfer (v w : ι → ℝ) (hv : v = e ∨ v = f) (hw : w = e ∨ w = f)
      (hpath : ∀ t ∈ Icc (0 : ℝ) 1, MvPolynomial.eval ((1-t) • v + t • w) p ≠ 0) :
      hyperbolicityCone p v ⊆ hyperbolicityCone p w := by
    intro x hx
    have hv0 : MvPolynomial.eval v p ≠ 0 := by simpa using hpath 0 ⟨le_rfl,zero_le_one⟩
    have hw0 : MvPolynomial.eval w p ≠ 0 := by simpa using hpath 1 ⟨zero_le_one,le_rfl⟩
    obtain ⟨r, hr, hbin⟩ := hsplit v hv x
    have hr0 (i : Fin n) : 0 ≤ r i := by
      have hz : Polynomial.aeval (r i : ℂ) (linePolynomial p v x) = 0 := by
        rw [hr, Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _), mul_zero]
      exact (hx _ hz).2
    let y (s : ℝ) := (1-s) • v + s • x
    let F (q : ℝ × ℝ) :=
      MvPolynomial.eval ((1-q.2) • y q.1 + q.2 • w) p / MvPolynomial.eval w p
    have hF : Continuous F := by
      dsimp only [F]
      apply Continuous.div_const
      apply (hcont p).comp
      dsimp only [y]
      fun_prop
    have hfac (s : ℝ) (_ : s ∈ Icc (0 : ℝ) 1) :
        ∃ R : Fin n → ℝ, ∀ t : ℝ, F (s,t) = ∏ i, ((1-t) * R i + t) := by
      obtain ⟨R, _, hR⟩ := hsplit w hw (y s)
      refine ⟨R, fun t => ?_⟩
      dsimp only [F]
      rw [hR]
      field_simp
    have hstart (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : F (0,t) ≠ 0 := by
      simpa [F,y] using div_ne_zero (hpath t ht) hw0
    have hedge (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) : F (s,0) ≠ 0 := by
      have h := hbin (1-s)
      rw [show (1:ℝ)-(1-s) = s by ring, add_comm (s • x)] at h
      have hpos : 0 < ∏ i, (s * r i + (1-s)) :=
        Finset.prod_pos fun i _ => add_pos_of_nonneg_of_pos (mul_nonneg hs.1 (hr0 i))
          (sub_pos.mpr hs.2)
      simpa [F, y, h] using div_ne_zero (mul_ne_zero hv0 hpos.ne') hw0
    have hend := marked_split_strip n F hF hfac hstart hedge
    obtain ⟨R, hR, hB⟩ := hsplit w hw x
    have hR0 := marked_segment_factors_nonneg R (fun t ht => by
      intro he
      apply hend t ht
      simp [F, y, hB t, he])
    intro z hz
    rw [hR, mul_eq_zero] at hz
    rcases hz with hz | hz
    · exact (hw0 (by exact_mod_cast hz)).elim
    · obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hz
      rw [sub_eq_zero.mp hi]
      exact ⟨rfl, hR0 i⟩
  refine Set.Subset.antisymm (transfer e f (Or.inl rfl) (Or.inr rfl) hseg)
    (transfer f e (Or.inr rfl) (Or.inl rfl) ?_)
  intro t ht
  have h := hseg (1-t) ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  rwa [show (1:ℝ)-(1-t) = t by ring, add_comm (t • e)] at h
```
