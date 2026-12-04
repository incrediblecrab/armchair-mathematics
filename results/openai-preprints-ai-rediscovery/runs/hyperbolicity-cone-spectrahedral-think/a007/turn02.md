```lean
private theorem disk_poly_bound (q : Polynomial ℂ) (D : ℕ) (hd : q.natDegree ≤ D)
    (hq : ∀ w : ℂ, ‖w‖ ≤ 1 → q.eval w ≠ 0) (z : ℂ) (hz : ‖z‖ < 1) :
    ((1 - ‖z‖) / 2) ^ D * ‖q.eval 1‖ ≤ ‖q.eval z‖ := by
  classical
  let k := (1 - ‖z‖) / 2
  have hk : 0 ≤ k := by dsimp [k]; linarith
  have hk' : k ≤ 1 := by dsimp [k]; linarith [norm_nonneg z]
  have hq0 : q ≠ 0 := by
    intro h
    exact hq 0 (by simp) (by simp [h])
  have hroot (a : ℂ) (ha : a ∈ q.roots) : 1 < ‖a‖ := by
    by_contra! h
    exact hq a h ((Polynomial.mem_roots hq0).mp ha)
  have hlin (a : ℂ) (ha : 1 < ‖a‖) : k * ‖1 - a‖ ≤ ‖z - a‖ := by
    have h₁ := norm_sub_le (1 : ℂ) a
    rw [norm_one] at h₁
    have h₂ := norm_add_le (a - z) z
    rw [sub_add_cancel, norm_sub_rev] at h₂
    refine (mul_le_mul_of_nonneg_left h₁ hk).trans ?_
    dsimp [k]
    nlinarith [mul_nonneg (sub_nonneg.mpr ha.le) (add_nonneg zero_le_one (norm_nonneg z))]
  let R (S : Multiset ℂ) : Polynomial ℂ :=
    (S.map (fun a => Polynomial.X - Polynomial.C a)).prod
  have hprod (S : Multiset ℂ) (hs : ∀ a ∈ S, 1 < ‖a‖) :
      k ^ S.card * ‖(R S).eval 1‖ ≤ ‖(R S).eval z‖ := by
    induction S using Multiset.induction_on with
    | empty => simp [R]
    | cons a S ih =>
      have ha := hlin a (hs a (by simp))
      have ht := ih (fun b hb => hs b (by simp [hb]))
      have he (w : ℂ) : (R (a ::ₘ S)).eval w = (w-a) * (R S).eval w := by
        simp [R]
      rw [he, he, norm_mul, norm_mul, Multiset.card_cons, pow_succ]
      calc
        _ = (k * ‖1-a‖) * (k ^ S.card * ‖(R S).eval 1‖) := by ring
        _ ≤ _ := mul_le_mul ha ht (mul_nonneg (pow_nonneg hk _) (norm_nonneg _))
          (norm_nonneg _)
  have hfactor : q = Polynomial.C q.leadingCoeff * R q.roots := by
    dsimp [R]
    first
    | exact (IsAlgClosed.splits q).eq_prod_roots
    | exact Polynomial.eq_prod_roots_of_splits (IsAlgClosed.splits q)
    | exact?
  have he (w : ℂ) : ‖q.eval w‖ = ‖q.leadingCoeff‖ * ‖(R q.roots).eval w‖ := by
    simpa using congrArg (fun u : Polynomial ℂ => ‖u.eval w‖) hfactor
  have hc : q.roots.card ≤ q.natDegree := by first | exact Polynomial.card_roots' q | exact?
  have hpow : k ^ D ≤ k ^ q.roots.card :=
    pow_le_pow_of_le_one hk hk' (hc.trans hd)
  change k ^ D * ‖q.eval 1‖ ≤ _
  calc
    _ ≤ k ^ q.roots.card * ‖q.eval 1‖ :=
      mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ = ‖q.leadingCoeff‖ * (k ^ q.roots.card * ‖(R q.roots).eval 1‖) := by rw [he]; ring
    _ ≤ ‖q.leadingCoeff‖ * ‖(R q.roots).eval z‖ :=
      mul_le_mul_of_nonneg_left (hprod _ hroot) (norm_nonneg _)
    _ = _ := (he z).symm

private theorem disk_poly_transport {T : Type} [TopologicalSpace T] [PreconnectedSpace T]
    (Q : T → Polynomial ℂ) (D : ℕ) (hd : ∀ s, (Q s).natDegree ≤ D)
    (hcont : Continuous (fun w : T × ℂ => (Q w.1).eval w.2))
    (hb : ∀ s z, ‖z‖ = 1 → (Q s).eval z ≠ 0)
    (s₀ : T) (h₀ : ∀ z, ‖z‖ ≤ 1 → (Q s₀).eval z ≠ 0) :
    ∀ s z, ‖z‖ < 1 → ((1-‖z‖)/2)^D * ‖(Q s).eval 1‖ ≤ ‖(Q s).eval z‖ := by
  classical
  let G : Set T := {s | ∀ z : ℂ, ‖z‖ < 1 →
    ((1-‖z‖)/2)^D * ‖(Q s).eval 1‖ ≤ ‖(Q s).eval z‖}
  have hG (s : T) : s ∈ G ↔ ∀ z : ℂ, ‖z‖ ≤ 1 → (Q s).eval z ≠ 0 := by
    constructor
    · intro hs z hz
      rcases lt_or_eq_of_le hz with h | h
      · have hk : 0 < (1-‖z‖)/2 := by linarith
        have h1 := hb s 1 (by simp)
        exact norm_pos_iff.mp ((mul_pos (pow_pos hk D) (norm_pos_iff.mpr h1)).trans_le (hs z h))
      · exact hb s z h
    · exact fun hs z hz => disk_poly_bound _ _ (hd s) hs z hz
  have hfix (z : ℂ) : Continuous (fun s => (Q s).eval z) :=
    hcont.comp (continuous_id.prodMk continuous_const)
  have hc : IsClosed G := by
    have heq : G = ⋂ (z : ℂ) (_ : ‖z‖ < 1),
        {s | ((1-‖z‖)/2)^D * ‖(Q s).eval 1‖ ≤ ‖(Q s).eval z‖} := by
      ext s
      simp [G]
    rw [heq]
    exact isClosed_iInter fun z => isClosed_iInter fun _ =>
      isClosed_le (continuous_const.mul (hfix 1).norm) (hfix z).norm
  let K := Metric.closedBall (0 : ℂ) 1
  letI : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let Bad : Set (T × K) := {w | (Q w.1).eval w.2.val = 0}
  have hbad : IsClosed Bad := isClosed_eq
    (hcont.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
    continuous_const
  have hproj : IsClosedMap (Prod.fst : T × K → T) := by
    first | exact isClosedMap_fst | exact?
  have ho : IsOpen G := by
    have heq : G = ((Prod.fst : T × K → T) '' Bad)ᶜ := by
      ext s
      rw [hG, Set.mem_compl_iff]
      constructor
      · rintro h ⟨⟨s',z⟩, hz, rfl⟩
        exact h z.val (by simpa [K, Metric.mem_closedBall] using z.property) hz
      · intro h z hz he
        exact h ⟨(s, ⟨z, by simpa [K, Metric.mem_closedBall] using hz⟩), he, rfl⟩
    rw [heq]
    exact (hproj Bad hbad).isOpen_compl
  have hn : G.Nonempty := ⟨s₀, (hG s₀).mpr h₀⟩
  have hcl : IsClopen G := ⟨hc, ho⟩
  have hall : G = Set.univ := by first | exact hcl.eq_univ hn | exact?
  intro s
  exact (show s ∈ G from hall.symm ▸ Set.mem_univ s)

private noncomputable def tubeSlice {ι : Type} (p : MvPolynomial ι ℝ)
    (a b : ι → ℂ) : Polynomial ℂ :=
  MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap ℝ ℂ))
    (fun i => Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X) p

private theorem tubeSlice_spec {ι : Type} (p : MvPolynomial ι ℝ) :
    (∀ a b : ι → ℂ, ∀ z : ℂ, (tubeSlice p a b).eval z =
      MvPolynomial.eval₂ (algebraMap ℝ ℂ) (fun i => a i + b i * z) p) ∧
    ∃ D : ℕ, ∀ a b, (tubeSlice p a b).natDegree ≤ D := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    constructor
    · simp [tubeSlice]
    · exact ⟨0, by simp [tubeSlice]⟩
  | add p q hp hq =>
    obtain ⟨ep, D, hd⟩ := hp
    obtain ⟨eq', E, he⟩ := hq
    constructor
    · intro a b z
      simpa [tubeSlice, MvPolynomial.eval₂_add] using congrArg₂ (· + ·) (ep a b z) (eq' a b z)
    · refine ⟨max D E, fun a b => ?_⟩
      change (MvPolynomial.eval₂ _ _ (p + q)).natDegree ≤ _
      rw [MvPolynomial.eval₂_add]
      exact Polynomial.natDegree_add_le_of_le ((hd a b).trans (le_max_left _ _))
        ((he a b).trans (le_max_right _ _))
  | mul_X p i hp =>
    obtain ⟨ep, D, hd⟩ := hp
    constructor
    · intro a b z
      simpa [tubeSlice, MvPolynomial.eval₂_mul] using
        congrArg (· * (a i + b i * z)) (ep a b z)
    · refine ⟨D + 1, fun a b => ?_⟩
      change (MvPolynomial.eval₂ _ _ (p * MvPolynomial.X i)).natDegree ≤ _
      rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
      apply Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hd a b) ?_)
      apply Polynomial.natDegree_add_le_of_le
      · simp
      · exact (Polynomial.natDegree_mul_le).trans (by simp)

private theorem cayley_im (z : ℂ) :
    (Complex.I * (1 + z) / (1 - z)).im = (1 - Complex.normSq z) / Complex.normSq (1-z) := by
  simp only [Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, zero_mul, one_mul, zero_sub, zero_add]
  rw [Complex.normSq_apply z]
  ring

/-- Tube nonvanishing propagates along any preconnected family of real
directions where the homogeneous form is nonzero. The disk anchor `z = 1`
is the direction at infinity; its value stays nonzero as the imaginary
regularization goes to zero. -/
theorem garding_tube_on_family {ι T : Type} [TopologicalSpace T] [PreconnectedSpace T]
    (p : MvPolynomial ι ℝ) (d : ℕ)
    (F : (ι → ℂ) → ℂ)
    (hF : ∀ v, F v = MvPolynomial.eval₂ (algebraMap ℝ ℂ) v p)
    (hcont : Continuous F)
    (hhom : ∀ (c : ℂ) v, F (fun i => c * v i) = c ^ d * F v)
    (y : T → ι → ℝ) (hy : Continuous y) (s₀ : T)
    (hn : ∀ s, F (fun i => (y s i : ℂ)) ≠ 0)
    (h₀ : ∀ (x : ι → ℝ) (t : ℂ), 0 < t.im →
      F (fun i => (x i : ℂ) + t * (y s₀ i : ℂ)) ≠ 0) :
    ∀ (s : T) (x : ι → ℝ), F (fun i => (x i : ℂ) + Complex.I * (y s i : ℂ)) ≠ 0 := by
  classical
  obtain ⟨hev, D, hD⟩ := tubeSlice_spec p
  intro s x
  let b (δ : ℝ) (i : ι) : ℂ := (x i : ℂ) + Complex.I * (δ : ℂ) * (y s₀ i : ℂ)
  let Q (δ : ℝ) (u : T) := tubeSlice p
    (fun i => Complex.I * (y u i : ℂ) + b δ i)
    (fun i => Complex.I * (y u i : ℂ) - b δ i)
  have ev (δ : ℝ) (u : T) (z : ℂ) : (Q δ u).eval z =
      F (fun i => Complex.I * (1+z) * (y u i : ℂ) + (1-z) * b δ i) := by
    rw [hF]
    dsimp only [Q]
    rw [hev]
    congr 1
    funext i
    ring
  have anc (δ : ℝ) (u : T) : (Q δ u).eval 1 =
      (Complex.I * 2)^d * F (fun i => (y u i : ℂ)) := by
    rw [ev, ← hhom]
    congr 1
    funext i
    ring
  have ancne (δ : ℝ) (u : T) : (Q δ u).eval 1 ≠ 0 := by
    rw [anc]
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero Complex.I_ne_zero (by norm_num))) (hn u)
  have fac (δ : ℝ) (u : T) (z : ℂ) (hz : z ≠ 1) :
      (Q δ u).eval z = (1-z)^d *
        F (fun i => b δ i + (Complex.I*(1+z)/(1-z)) * (y u i : ℂ)) := by
    have h : 1-z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
    rw [ev, ← hhom]
    congr 1
    funext i
    field_simp [h] <;> ring
  have hδ (δ : ℝ) (hpos : 0 < δ) :
      (1/2 : ℝ)^D * ‖(Q δ s).eval 1‖ ≤ ‖(Q δ s).eval 0‖ := by
    have hct : Continuous (fun a : T × ℂ => (Q δ a.1).eval a.2) := by
      simp only [ev]
      apply hcont.comp
      apply continuous_pi
      intro i
      have hi : Continuous (fun a : T × ℂ => y a.1 i) :=
        (continuous_apply i).comp (hy.comp continuous_fst)
      fun_prop
    have hns (z : ℂ) (hz : ‖z‖ ≤ 1) :
        0 ≤ (Complex.I*(1+z)/(1-z)).im := by
      rw [cayley_im, Complex.normSq_eq_norm_sq]
      exact div_nonneg (by nlinarith [norm_nonneg z]) (Complex.normSq_nonneg _)
    have hboundary (u : T) (z : ℂ) (hz : ‖z‖ = 1) : (Q δ u).eval z ≠ 0 := by
      by_cases h : z = 1
      · simpa [h] using ancne δ u
      rw [fac δ u z h]
      apply mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr h.symm))
      let t := Complex.I*(1+z)/(1-z)
      have ht : t.im = 0 := by simp [t, cayley_im, Complex.normSq_eq_norm_sq, hz]
      have htr : (t.re : ℂ) = t := by
        apply Complex.ext <;> simp [ht]
      have hI : 0 < (Complex.I*(δ : ℂ)).im := by simpa using hpos
      convert h₀ (fun i => x i + t.re * y u i) (Complex.I*(δ : ℂ)) hI using 1
      congr 1
      funext i
      push_cast
      dsimp only [b]
      rw [htr]
      ring
    have hin (z : ℂ) (hz : ‖z‖ ≤ 1) : (Q δ s₀).eval z ≠ 0 := by
      by_cases h : z = 1
      · simpa [h] using ancne δ s₀
      rw [fac δ s₀ z h]
      apply mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr h.symm))
      let t := Complex.I*(1+z)/(1-z)
      have ht : 0 < (Complex.I*(δ : ℂ) + t).im := by
        simpa [Complex.add_im] using add_pos_of_pos_of_nonneg hpos (hns z hz)
      convert h₀ x (Complex.I*(δ : ℂ) + t) ht using 1
      congr 1
      funext i
      dsimp only [b, t]
      ring
    simpa using disk_poly_transport (Q δ) D (fun _ => hD _ _) hct hboundary s₀ hin
      s 0 (by simp)
  have hclose : IsClosed {δ : ℝ | (1/2 : ℝ)^D * ‖(Q δ s).eval 1‖ ≤ ‖(Q δ s).eval 0‖} := by
    simp only [anc, ev]
    apply isClosed_le continuous_const
    apply Continuous.norm
    apply hcont.comp
    apply continuous_pi
    intro i
    dsimp only [b]
    fun_prop
  have hzero : (0 : ℝ) ∈ closure (Set.Ioi (0 : ℝ)) := by
    rw [closure_Ioi]
    exact le_refl (0 : ℝ)
  have hh := (hclose.closure_subset_iff.mpr (show Set.Ioi (0 : ℝ) ⊆
      {δ : ℝ | (1/2 : ℝ)^D * ‖(Q δ s).eval 1‖ ≤ ‖(Q δ s).eval 0‖} from
      fun δ h => hδ δ h)) hzero
  have hne : (Q 0 s).eval 0 ≠ 0 := norm_pos_iff.mp
    ((mul_pos (pow_pos (by norm_num : (0 : ℝ) < 1/2) _) (norm_pos_iff.mpr (ancne 0 s))).trans_le hh)
  simpa [ev, b, add_comm] using hne
```
