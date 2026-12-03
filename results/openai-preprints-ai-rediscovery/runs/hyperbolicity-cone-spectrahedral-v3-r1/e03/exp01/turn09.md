```lean
open Polynomial
open scoped BigOperators

private theorem hp_prod_bound (z : ℂ) (hz : 0 ≤ z.im) (s : Multiset ℂ)
    (hs : ∀ a ∈ s, a.im ≤ 0) :
    z.im ^ s.card ≤ ‖(s.map (fun a => z - a)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self _ _)
    have ht := ih (fun b hb => hs b (Multiset.mem_cons_of_mem hb))
    have hza : z.im ≤ ‖z - a‖ := calc
      z.im ≤ (z - a).im := by simp only [Complex.sub_im]; linarith
      _ ≤ |(z - a).im| := le_abs_self _
      _ ≤ _ := Complex.abs_im_le_norm _
    simpa [pow_succ, mul_comm] using mul_le_mul hza ht (pow_nonneg hz _) (norm_nonneg _)

private theorem hp_monic_eval_bound (q : Polynomial ℂ) (hm : q.Monic)
    (h : ∀ w : ℂ, q.eval w = 0 → w.im ≤ 0) (z : ℂ) (hz : 0 ≤ z.im) :
    z.im ^ q.natDegree ≤ ‖q.eval z‖ := by
  have hr := hp_prod_bound z hz q.roots
    (fun a ha => h a ((Polynomial.mem_roots hm.ne_zero).mp ha))
  rwa [(IsAlgClosed.splits q).natDegree_eq_card_roots,
    (IsAlgClosed.splits q).eval_eq_prod_roots, hm.leadingCoeff, one_mul]

theorem lowerHalfPlane_invariant {U : Type} [TopologicalSpace U] [PreconnectedSpace U]
    (q : U → Polynomial ℂ) (d : ℕ) (R : ℝ)
    (hm : ∀ u, (q u).Monic) (hd : ∀ u, (q u).natDegree = d)
    (hc : Continuous (fun t : U × ℂ => (q t.1).eval t.2))
    (hR : ∀ u z, (q u).eval z = 0 → ‖z‖ ≤ R)
    (hn : ∀ u z, (q u).eval z = 0 → z.im ≠ 0)
    (u₀ : U) (h₀ : ∀ z, (q u₀).eval z = 0 → z.im < 0) :
    ∀ u z, (q u).eval z = 0 → z.im < 0 := by
  let G : Set U := {u | ∀ z : ℂ, 0 < z.im → z.im ^ d ≤ ‖(q u).eval z‖}
  have hg (u : U) : u ∈ G ↔ ∀ z, (q u).eval z = 0 → z.im < 0 := by
    constructor
    · intro h z hz
      apply lt_of_le_of_ne _ (hn u z hz)
      by_contra! hpos
      have hh := h z hpos
      rw [hz, norm_zero] at hh
      exact (not_lt_of_ge hh) (pow_pos hpos _)
    · intro h z hz
      simpa only [hd u] using hp_monic_eval_bound _ (hm u)
        (fun w hw => (h w hw).le) z hz.le
  have hgC : IsClosed G := by
    change IsClosed {u : U | ∀ z : ℂ, ∀ _ : 0 < z.im, z.im ^ d ≤ ‖(q u).eval z‖}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun z => isClosed_iInter fun _ =>
      isClosed_le continuous_const ((hc.comp (continuous_id.prodMk continuous_const)).norm)
  let B := Metric.closedBall (0 : ℂ) R
  letI : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) R)
  let S : Set (U × B) := {t | (q t.1).eval (t.2 : ℂ) = 0 ∧ 0 ≤ (t.2 : ℂ).im}
  have hs : IsClosed S := by
    exact (isClosed_eq (hc.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))) continuous_const).inter
      (isClosed_le continuous_const
        (Complex.continuous_im.comp (continuous_subtype_val.comp continuous_snd)))
  have heq : Prod.fst '' S = Gᶜ := by
    ext u
    constructor
    · rintro ⟨⟨v,z⟩, ⟨hz, hi⟩, rfl⟩ hu
      exact (not_lt_of_ge hi) ((hg v).mp hu _ hz)
    · intro hu
      change ¬ u ∈ G at hu
      rw [hg] at hu
      push Not at hu
      obtain ⟨z, hz, hi⟩ := hu
      have hb : z ∈ B := by simpa [B, Metric.mem_closedBall] using hR u z hz
      exact ⟨(u, ⟨z,hb⟩), ⟨hz,hi⟩, rfl⟩
  have hgO : IsOpen G := isClosed_compl_iff.mp
    (heq ▸ isClosedMap_fst_of_compactSpace S hs)
  have hall := (show IsClopen G from ⟨hgC, hgO⟩).eq_univ ⟨u₀, (hg u₀).mpr h₀⟩
  intro u
  exact (hg u).mp (hall ▸ Set.mem_univ _)

theorem hp_root_bound (q : Polynomial ℂ) (hm : q.Monic) (z : ℂ) (hz : q.eval z = 0) :
    ‖z‖ ≤ 1 + ∑ i ∈ Finset.range q.natDegree, ‖q.coeff i‖ := by
  classical
  have hs : 0 ≤ ∑ i ∈ Finset.range q.natDegree, ‖q.coeff i‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  by_cases h : ‖z‖ ≤ 1
  · linarith
  have h1 : 1 ≤ ‖z‖ := le_of_lt (lt_of_not_ge h)
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ,
    show q.coeff q.natDegree = 1 from hm.leadingCoeff, one_mul] at hz
  cases hd : q.natDegree with
  | zero => simp [hd] at hz
  | succ k =>
    rw [hd] at hz hs
    have he : z ^ (k+1) = -(∑ i ∈ Finset.range (k+1), q.coeff i * z ^ i) := by
      linear_combination hz
    have hb : ‖z‖ ^ (k+1) ≤ (∑ i ∈ Finset.range (k+1), ‖q.coeff i‖) * ‖z‖ ^ k := calc
      ‖z‖ ^ (k+1) = ‖∑ i ∈ Finset.range (k+1), q.coeff i * z ^ i‖ := by
        rw [← norm_pow, he, norm_neg]
      _ ≤ ∑ i ∈ Finset.range (k+1), ‖q.coeff i * z ^ i‖ := norm_sum_le _ _
      _ ≤ _ := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1
          (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) (norm_nonneg _)
    rw [pow_succ, mul_comm (‖z‖ ^ k)] at hb
    have hp : 0 < ‖z‖ ^ k := pow_pos (by linarith) _
    have := le_of_mul_le_mul_right hb hp
    linarith

theorem lowerHalfPlane_of_compact_family {U : Type} [TopologicalSpace U]
    [CompactSpace U] [PreconnectedSpace U] (q : U → Polynomial ℂ) (d : ℕ)
    (hd : ∀ u, (q u).natDegree ≤ d) (hne : ∀ u, (q u).coeff d ≠ 0)
    (hc : ∀ i, Continuous fun u => (q u).coeff i)
    (hn : ∀ u z, (q u).eval z = 0 → z.im ≠ 0)
    (u₀ : U) (h₀ : ∀ z, (q u₀).eval z = 0 → z.im < 0) :
    ∀ u z, (q u).eval z = 0 → z.im < 0 := by
  classical
  let Q (u : U) := C ((q u).coeff d)⁻¹ * q u
  have hdeg (u : U) : (Q u).natDegree = d := by
    dsimp only [Q]
    rw [Polynomial.natDegree_C_mul (inv_ne_zero (hne u))]
    exact Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (hd u) (hne u)
  have hmon (u : U) : (Q u).Monic := by
    change (Q u).coeff (Q u).natDegree = 1
    rw [hdeg u]
    simp only [Q, Polynomial.coeff_C_mul, inv_mul_cancel₀ (hne u)]
  have hzero (u : U) (z : ℂ) : (Q u).eval z = 0 ↔ (q u).eval z = 0 := by
    simp [Q, hne u]
  have hcoeff (i : ℕ) : Continuous fun u => (Q u).coeff i := by
    simp only [Q, Polynomial.coeff_C_mul]
    exact ((hc d).inv₀ hne).mul (hc i)
  have hev : Continuous fun t : U × ℂ => (Q t.1).eval t.2 := by
    simp only [Polynomial.eval_eq_sum_range, hdeg]
    apply continuous_finsetSum
    intro i _
    exact ((hcoeff i).comp continuous_fst).mul (continuous_snd.pow i)
  let r (u : U) : ℝ := 1 + ∑ i ∈ Finset.range d, ‖(Q u).coeff i‖
  have hr : Continuous r := by
    have hs : Continuous (fun u => ∑ i ∈ Finset.range d, ‖(Q u).coeff i‖) :=
      continuous_finsetSum _ (fun i _ => (hcoeff i).norm)
    exact continuous_const.add hs
  obtain ⟨um, _, hum⟩ := isCompact_univ.exists_isMaxOn
    (show (Set.univ : Set U).Nonempty from ⟨u₀, Set.mem_univ _⟩) hr.continuousOn
  have hbound (u : U) (z : ℂ) (hz : (Q u).eval z = 0) : ‖z‖ ≤ r um := calc
    ‖z‖ ≤ r u := by simpa only [r, hdeg] using hp_root_bound _ (hmon u) z hz
    _ ≤ r um := hum (Set.mem_univ u)
  have hall := lowerHalfPlane_invariant Q d (r um) hmon hdeg hev hbound
    (fun u z hz => hn u z ((hzero u z).mp hz)) u₀
    (fun z hz => h₀ z ((hzero u₀ z).mp hz))
  intro u z hz
  exact hall u z ((hzero u z).mpr hz)

noncomputable def hpAffine {ι : Type} (p : MvPolynomial ι ℝ) (a b : ι → ℂ) :
    Polynomial ℂ :=
  MvPolynomial.eval₂ (Polynomial.C.comp Complex.ofRealHom)
    (fun i => Polynomial.C (a i) * Polynomial.X + Polynomial.C (b i)) p

private def hpTop (p : Polynomial ℂ) (n : ℕ) (c : ℂ) : Prop :=
  p.natDegree ≤ n ∧ p.coeff n = c

private theorem hpTop_mul {p q : Polynomial ℂ} {n m : ℕ} {a b : ℂ}
    (hp : hpTop p n a) (hq : hpTop q m b) : hpTop (p*q) (n+m) (a*b) := by
  classical
  refine ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add hp.1 hq.1), ?_⟩
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (n,m)]
  · exact congrArg₂ (· * ·) hp.2 hq.2
  · intro j hj hjne
    obtain ⟨i,k⟩ := j
    have hij : i + k = n + m := by simpa using hj
    by_cases h : n < i
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp.1 h)]
    · have h' : m < k := by
        by_contra! hle
        exact hjne (Prod.ext (by dsimp; omega) (by dsimp; omega))
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq.1 h')]
  · simp

private theorem hpTop_pow {p : Polynomial ℂ} {n : ℕ} {a : ℂ}
    (h : hpTop p n a) (k : ℕ) : hpTop (p^k) (n*k) (a^k) := by
  induction k with
  | zero => simp [hpTop]
  | succ k ih => simpa [pow_succ, Nat.mul_succ] using hpTop_mul ih h

private theorem hpTop_prod {J : Type} (s : Finset J)
    (P : J → Polynomial ℂ) (n : J → ℕ) (a : J → ℂ)
    (h : ∀ i ∈ s, hpTop (P i) (n i) (a i)) :
    hpTop (∏ i ∈ s, P i) (∑ i ∈ s, n i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hpTop]
  | @insert i s hi ih =>
    simpa [hi] using hpTop_mul (h i (by simp))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

private theorem hpTop_affine (a b : ℂ) :
    hpTop (C a * X + C b) 1 a := by
  refine ⟨Polynomial.natDegree_add_le_of_degree_le ?_ ?_, ?_⟩
  · exact Polynomial.natDegree_mul_le.trans (by simp)
  · simp
  · simp

theorem hpAffine_top {ι : Type} (p : MvPolynomial ι ℝ) (a b : ι → ℂ) (d : ℕ)
    (hd : p.IsHomogeneous d) :
    (hpAffine p a b).natDegree ≤ d ∧
      (hpAffine p a b).coeff d = MvPolynomial.eval₂ Complex.ofRealHom a p := by
  classical
  let L := fun i => C (a i) * X + C (b i)
  have ht (m : ι →₀ ℕ) (hm : m ∈ p.support) :
      hpTop (C (p.coeff m : ℂ) * ∏ i ∈ m.support, (L i) ^ m i) d
        ((p.coeff m : ℂ) * ∏ i ∈ m.support, (a i) ^ m i) := by
    have hC : hpTop (C (p.coeff m : ℂ)) 0 (p.coeff m : ℂ) := by simp [hpTop]
    have hprod := hpTop_prod m.support (fun i => (L i) ^ m i) (fun i => m i)
      (fun i => (a i) ^ m i) (fun i _ => by simpa [L] using hpTop_pow (hpTop_affine (a i) (b i)) (m i))
    have hs : ∑ i ∈ m.support, m i = d := (hd.degree_eq_sum_deg_support hm).symm
    simpa [hs] using hpTop_mul hC hprod
  unfold hpAffine
  rw [MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq]
  change (∑ m ∈ p.support, C (p.coeff m : ℂ) * ∏ i ∈ m.support, (L i) ^ m i).natDegree ≤ d ∧ _
  constructor
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro N hN
    rw [Polynomial.finsetSum_coeff]
    exact Finset.sum_eq_zero fun m hm =>
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (ht m hm).1 hN)
  · rw [Polynomial.finsetSum_coeff]
    exact Finset.sum_congr rfl fun m hm => (ht m hm).2

theorem hpAffine_eval {ι : Type} (p : MvPolynomial ι ℝ) (a b : ι → ℂ) (z : ℂ) :
    (hpAffine p a b).eval z =
      MvPolynomial.eval₂ Complex.ofRealHom (fun i => a i * z + b i) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [hpAffine]
  | add p q hp hq =>
    simpa only [hpAffine, MvPolynomial.eval₂_add, Polynomial.eval_add] using
      congrArg₂ (· + ·) hp hq
  | mul_X p i hp => simp_all [hpAffine, MvPolynomial.eval₂_mul]

theorem hp_cont_coeff {U ι : Type} [TopologicalSpace U] (p : MvPolynomial ι ℝ)
    (a b : U → ι → ℂ) (ha : ∀ i, Continuous fun u => a u i)
    (hb : ∀ i, Continuous fun u => b u i) (n : ℕ) :
    Continuous fun u => (hpAffine p (a u) (b u)).coeff n := by
  classical
  induction p using MvPolynomial.induction_on generalizing n with
  | C r => simp [hpAffine, continuous_const]
  | add p q ih jh =>
    simpa [Pi.add_def, hpAffine, MvPolynomial.eval₂_add] using (ih n).add (jh n)
  | mul_X p i ih =>
    simp only [hpAffine, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Polynomial.coeff_mul]
    apply continuous_finsetSum
    intro j _
    apply Continuous.mul (ih j.1)
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C]
    split_ifs <;> fun_prop

theorem hp_line_eval {ι : Type} (p : MvPolynomial ι ℝ) (e x : ι → ℝ) (z : ℂ) :
    Polynomial.aeval z (linePolynomial p e x) =
      MvPolynomial.eval₂ Complex.ofRealHom (fun i => (e i : ℂ) * z - (x i : ℂ)) p := by
  classical
  unfold linePolynomial
  rw [MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq]
  simp

theorem hp_eval_real {ι : Type} (p : MvPolynomial ι ℝ) (a : ι → ℝ) :
    MvPolynomial.eval₂ Complex.ofRealHom (fun i => (a i : ℂ)) p =
      (MvPolynomial.eval a p : ℂ) := by
  classical
  change _ = Complex.ofRealHom (MvPolynomial.eval₂ (RingHom.id _) a p)
  rw [MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq]
  simp

private abbrev hpI := Set.Icc (0 : ℝ) 1

theorem hp_segment_near {ι : Type} [Fintype ι] (p : MvPolynomial ι ℝ) (e : ι → ℝ)
    (hh : IsHyperbolic p e) :
    ∃ r : ℝ, 0 < r ∧ ∀ f : ι → ℝ, ‖f - e‖ < r → ∀ u : hpI,
      MvPolynomial.eval (fun i => (1/2 : ℝ) * e i + u.val * (f i - e i)) p ≠ 0 := by
  classical
  obtain ⟨d,hd⟩ := hh.1
  let c : ι → ℝ := (1/2 : ℝ) • e
  have hc : MvPolynomial.eval c p ≠ 0 := by
    rw [show c = (1/2 : ℝ) • e from rfl, hd.eval_smul]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hh.2.1
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    (isOpen_ne_fun (MvPolynomial.continuous_eval p) continuous_const) c hc
  refine ⟨r, hr, fun f hf u => ?_⟩
  apply hball
  change dist (c + u.val • (f - e)) c < r
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg u.property.1]
  exact lt_of_le_of_lt (by simpa using
    mul_le_mul_of_nonneg_right u.property.2 (norm_nonneg (f - e))) hf

theorem hyperbolic_uniform_tube {ι : Type} [Fintype ι] (p : MvPolynomial ι ℝ)
    (e : ι → ℝ) (hh : IsHyperbolic p e) :
    ∃ r : ℝ, 0 < r ∧ ∀ f : ι → ℝ, ‖f - e‖ < r → ∀ x : ι → ℝ,
      MvPolynomial.eval₂ Complex.ofRealHom (fun i => (x i : ℂ) + Complex.I * (f i : ℂ)) p ≠ 0 := by
  classical
  obtain ⟨r,hr,hseg⟩ := hp_segment_near p e hh
  refine ⟨r,hr,?_⟩
  intro f hf x
  obtain ⟨d,hd⟩ := hh.1
  let a (u : hpI) (i : ι) : ℝ := (1/2 : ℝ) * e i + u.val * (f i - e i)
  let b (i : ι) : ℂ := (x i : ℂ) + Complex.I * ((1/2 : ℝ) * e i : ℝ)
  let q (u : hpI) := hpAffine p (fun i => (a u i : ℂ)) b
  have hn (u : hpI) : (q u).coeff d ≠ 0 := by
    change (hpAffine p _ b).coeff d ≠ 0
    rw [(hpAffine_top p _ b d hd).2, hp_eval_real]
    exact_mod_cast hseg f hf u
  have hc (j : ℕ) : Continuous fun u => (q u).coeff j := by
    apply hp_cont_coeff
    · intro i
      dsimp [a]
      fun_prop
    · exact fun _ => continuous_const
  have hreal (u : hpI) (z : ℂ) (hz : (q u).eval z = 0) (hi : z.im = 0) : False := by
    let v (i : ι) := -(a u i * z.re + x i)
    let w : ℂ := ((1/2 : ℝ) : ℂ) * Complex.I
    have he : Polynomial.aeval w (linePolynomial p e v) = (q u).eval z := by
      rw [hp_line_eval, show (q u).eval z = _ from hpAffine_eval p _ _ z]
      apply congrArg (fun y => MvPolynomial.eval₂ Complex.ofRealHom y p)
      funext i
      apply Complex.ext <;> simp [v, w, b, Complex.mul_re, Complex.mul_im, hi] <;> ring
    have := hh.2.2 v w (he.trans hz)
    norm_num [w, Complex.mul_im] at this
  let u₀ : hpI := ⟨0, by constructor <;> norm_num⟩
  have hstart (z : ℂ) (hz : (q u₀).eval z = 0) : z.im < 0 := by
    let w : ℂ := ((1/2 : ℝ) : ℂ) * (z + Complex.I)
    have he : Polynomial.aeval w (linePolynomial p e (fun i => -x i)) = (q u₀).eval z := by
      rw [hp_line_eval, show (q u₀).eval z = _ from hpAffine_eval p _ _ z]
      apply congrArg (fun y => MvPolynomial.eval₂ Complex.ofRealHom y p)
      funext i
      simp [w, a, b, u₀] <;> ring
    have hi := hh.2.2 _ w (he.trans hz)
    norm_num [w, Complex.mul_im] at hi
    linarith
  let u₁ : hpI := ⟨1, by constructor <;> norm_num⟩
  intro h
  have he : (q u₁).eval Complex.I = 0 := by
    rw [show (q u₁).eval Complex.I = _ from hpAffine_eval p _ _ _]
    convert h using 2
    funext i
    simp [a, b, u₁] <;> ring
  letI : PreconnectedSpace hpI := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  letI : CompactSpace hpI := isCompact_iff_compactSpace.mp isCompact_Icc
  have := lowerHalfPlane_of_compact_family q d
    (fun u => (hpAffine_top p _ b d hd).1) hn hc hreal u₀ hstart u₁ _ he
  norm_num at this
```
