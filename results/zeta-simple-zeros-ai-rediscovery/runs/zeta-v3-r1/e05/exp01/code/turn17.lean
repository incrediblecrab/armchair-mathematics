import Mathlib

namespace Problem

open Complex Set

noncomputable section

def IsNontrivialZero (ρ : ℂ) : Prop := riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1

def zetaZeroOrder (ρ : ℂ) : ℕ := (analyticOrderAt riemannZeta ρ).toNat

def nontrivialZerosUpTo (T : ℝ) : Set ℂ := {ρ | IsNontrivialZero ρ ∧ 0 < ρ.im ∧ ρ.im ≤ T}

def zeroCount (T : ℝ) : ℕ := ∑ᶠ ρ ∈ nontrivialZerosUpTo T, zetaZeroOrder ρ

def simpleCriticalZeroCount (T : ℝ) : ℕ :=
  {ρ : ℂ | IsNontrivialZero ρ ∧ ρ.re = 1 / 2 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ analyticOrderAt riemannZeta ρ = 1}.ncard

def SimpleCriticalLowerDensityAtLeast (κ : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ T in Filter.atTop, (κ - ε) * (zeroCount T : ℝ) ≤ simpleCriticalZeroCount T

end


-- from e01/library/l00
theorem density_of_nonpos {κ : ℝ} (hκ : κ ≤ 0) : SimpleCriticalLowerDensityAtLeast κ := by
  intro ε hε
  apply Filter.Eventually.of_forall
  intro T
  have hmul : (κ - ε) * (zeroCount T : ℝ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hκ.trans hε.le)) (Nat.cast_nonneg _)
  exact hmul.trans (Nat.cast_nonneg _)

-- from e02/library/l00
theorem singleton_zero_of_reflection (Z : Multiset ℂ) (hone : Z.card = 1)
    (hreflect : ∀ ρ ∈ Z, 1 - (starRingEnd ℂ) ρ ∈ Z) :
    ∃ ρ : ℂ, Z = {ρ} ∧ ρ.re = 1 / 2 ∧ Z.count ρ = 1 := by
  classical
  obtain ⟨ρ, rfl⟩ : ∃ ρ : ℂ, Z = {ρ} := Multiset.card_eq_one.mp hone
  have hfix : 1 - (starRingEnd ℂ) ρ = ρ := by
    simpa using hreflect ρ (by simp)
  have hre := congrArg Complex.re hfix
  simp at hre
  exact ⟨ρ, rfl, by linarith, by simp⟩

-- from e02/library/l01
theorem certified_family_le_simpleCriticalZeroCount {T : ℝ} {k : ℕ}
    (hN : 0 < zeroCount T) (D : Fin k → Set ℂ) (Z : Fin k → Multiset ℂ)
    (hdisj : Pairwise fun i j => Disjoint (D i) (D j))
    (hone : ∀ i, (Z i).card = 1)
    (hreflect : ∀ i, ∀ ρ ∈ Z i, 1 - (starRingEnd ℂ) ρ ∈ Z i)
    (hlisted : ∀ i, ∀ ρ ∈ Z i, ρ ∈ D i ∧ ρ ∈ nontrivialZerosUpTo T ∧
      analyticOrderAt riemannZeta ρ = (Z i).count ρ) :
    k ≤ simpleCriticalZeroCount T := by
  classical
  let S : Set ℂ := {ρ : ℂ | IsNontrivialZero ρ ∧ ρ.re = 1 / 2 ∧
    0 < ρ.im ∧ ρ.im ≤ T ∧ analyticOrderAt riemannZeta ρ = 1}
  change k ≤ S.ncard
  rw [zeroCount, finsum_mem_def] at hN
  have hfin : (Function.support ((nontrivialZerosUpTo T).indicator zetaZeroOrder)).Finite := by
    by_contra hinf
    exact (ne_of_gt hN) (finsum_of_not_hasFiniteSupport hinf)
  have hS : S.Finite := hfin.subset (by
    rintro ρ ⟨hz, _, hpos, hle, hord⟩
    have hm : ρ ∈ nontrivialZerosUpTo T := ⟨hz, hpos, hle⟩
    change (nontrivialZerosUpTo T).indicator zetaZeroOrder ρ ≠ 0
    rw [Set.indicator_of_mem hm]
    simp [zetaZeroOrder, hord])
  have hw (i : Fin k) : ∃ ρ ∈ D i, ρ ∈ S := by
    obtain ⟨ρ, heq⟩ := Multiset.card_eq_one.mp (hone i)
    have hm : ρ ∈ Z i := by simp [heq]
    have hfix : 1 - (starRingEnd ℂ) ρ = ρ := by
      simpa [heq] using hreflect i ρ hm
    have hre := congrArg Complex.re hfix
    simp at hre
    obtain ⟨hd, hz, hord⟩ := hlisted i ρ hm
    exact ⟨ρ, hd, hz.1, by linarith, hz.2.1, hz.2.2, by simpa [heq] using hord⟩
  choose x hxD hxS using hw
  have hinj : Function.Injective x := by
    intro i j heq
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) (hxD i) (heq.symm ▸ hxD j)
  calc
    k = (Set.range x).ncard := by
      simpa using (Set.ncard_range_of_injective hinj).symm
    _ ≤ S.ncard := Set.ncard_le_ncard (by rintro _ ⟨i, rfl⟩; exact hxS i) hS

-- from e04/library/l00
theorem answer (κ : ℝ) (hκ : κ = 0) : SimpleCriticalLowerDensityAtLeast κ :=
  density_of_nonpos (le_of_eq hκ)

noncomputable def packetBase (a q : ℂ) : ℂ := 1 / 4 + a + q * Complex.I / 2

noncomputable def packetTop (b q : ℂ) (v : ℝ) : ℂ :=
  5 / 4 + b + (q + (v : ℂ)) * Complex.I / 2

noncomputable def packetQuot (a c : ℂ) (v : ℝ) (q : ℂ) : ℂ :=
  Complex.Gamma (packetTop c q v) / Complex.Gamma (packetBase a q)

noncomputable def packetPair (a b c d : ℂ) (v : ℝ) (q : ℂ) : ℂ :=
  packetQuot a c v q * packetQuot b d v (-q)

set_option maxHeartbeats 1200000 in
private theorem packetQuot_reg {a c q : ℂ} {v : ℝ}
    (hz : ∀ j : ℕ, packetBase a q + (j : ℂ) ≠ 0)
    (hw : ∀ j : ℕ, packetTop c q v + (j : ℂ) ≠ 0) :
    DifferentiableAt ℂ (packetQuot a c v) q := by
  have hz' : ∀ j : ℕ, packetBase a q ≠ -(j : ℂ) :=
    fun j hj => hz j (by rw [hj]; simp)
  have hw' : ∀ j : ℕ, packetTop c q v ≠ -(j : ℂ) :=
    fun j hj => hw j (by rw [hj]; simp)
  have h₁ : DifferentiableAt ℂ (fun p : ℂ => packetTop c p v) q := by
    unfold packetTop
    fun_prop
  have h₂ : DifferentiableAt ℂ (packetBase a) q := by
    unfold packetBase
    fun_prop
  have H₁ := (Complex.differentiableAt_Gamma (packetTop c q v) hw').comp q h₁
  have H₂ := (Complex.differentiableAt_Gamma (packetBase a q) hz').comp q h₂
  have H₃ : (Complex.Gamma ∘ packetBase a) q ≠ 0 := Complex.Gamma_ne_zero hz'
  exact H₁.div H₂ H₃

private theorem analytic_iterated_real_chain {f : ℂ → ℂ} {t : ℝ}
    (hf : AnalyticAt ℂ f (t : ℂ)) (j : ℕ) :
    HasDerivAt (fun x : ℝ => iteratedDeriv j f (x : ℂ))
      (iteratedDeriv (j + 1) f (t : ℂ)) t := by
  have h (n : ℕ) : AnalyticAt ℂ (iteratedDeriv n f) (t : ℂ) := by
    induction n with
    | zero => simpa using hf
    | succ n ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv
  rw [iteratedDeriv_succ]
  exact (h j).differentiableAt.hasDerivAt.comp_ofReal

set_option maxHeartbeats 1200000 in
theorem packetPair_cauchy
    {C T v t : ℝ} {a b c d : ℂ} (hT : 32 ≤ T) (ht : T ≤ t) (ht' : t ≤ 2*T)
    (ha : ‖a‖ ≤ 1/16) (hb : ‖b‖ ≤ 1/16) (hc : ‖c‖ ≤ 1/16) (hd : ‖d‖ ≤ 1/16)
    (H : ∀ (u w q : ℂ), ‖u‖ ≤ 1/16 → ‖w‖ ≤ 1/16 →
      T/2 ≤ |q.re| → ‖q‖ ≤ 3*T → |q.im| ≤ T / (64*(1+|v|)) →
      (∀ j : ℕ, packetBase u q + (j : ℂ) ≠ 0) ∧
      (∀ j : ℕ, packetTop w q v + (j : ℂ) ≠ 0) ∧ ‖packetQuot u w v q‖ ≤ C)
    (N : ℕ) :
    let F := packetPair a b c d v
    HasDerivAt (fun x : ℝ => iteratedDeriv N F (x : ℂ)) (iteratedDeriv (N+1) F (t : ℂ)) t ∧
    ‖iteratedDeriv N F (t : ℂ)‖ ≤
      (N.factorial : ℝ) * (C*C) / (T / (64*(1+|v|))) ^ N := by
  let R := T / (64 * (1 + |v|))
  let F := packetPair a b c d v
  have hpos : 0 < T := by linarith
  have hR : 0 < R := div_pos hpos (by positivity)
  have hsmall : R ≤ T / 64 := by
    dsimp [R]
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
    nlinarith only [mul_nonneg hpos.le (abs_nonneg v)]
  have geom {q : ℂ} (hq : q ∈ Metric.closedBall (t : ℂ) R) :
      T/2 ≤ |q.re| ∧ ‖q‖ ≤ 3*T ∧ |q.im| ≤ R := by
    have hx : ‖q - (t : ℂ)‖ ≤ R := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hq
    have hre := (Complex.abs_re_le_norm (q - (t : ℂ))).trans hx
    simp only [Complex.sub_re, Complex.ofReal_re] at hre
    have hl := (abs_le.mp hre).1
    have him := (Complex.abs_im_le_norm (q - (t : ℂ))).trans hx
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at him
    have hn : ‖q‖ ≤ R + t := by
      calc
        ‖q‖ = ‖(q - (t : ℂ)) + (t : ℂ)‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
        _ ≤ _ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith
    exact ⟨(show T/2 ≤ q.re by linarith).trans (le_abs_self _), by linarith, him⟩
  have localPair {q : ℂ} (hq : q ∈ Metric.closedBall (t : ℂ) R) :
      DifferentiableAt ℂ F q ∧ ‖F q‖ ≤ C*C := by
    obtain ⟨hr, hn, hi⟩ := geom hq
    obtain ⟨hz₁, hw₁, h₁⟩ := H a c q ha hc hr hn hi
    obtain ⟨hz₂, hw₂, h₂⟩ := H b d (-q) hb hd (by simpa using hr)
      (by simpa using hn) (by simpa using hi)
    have h₁' := packetQuot_reg (a := a) (c := c) (q := q) (v := v) hz₁ hw₁
    have h₂' := packetQuot_reg (a := b) (c := d) (q := -q) (v := v) hz₂ hw₂
    have hneg : DifferentiableAt ℂ (fun p : ℂ => -p) q := differentiableAt_id.neg
    refine ⟨h₁'.mul (h₂'.comp q hneg), ?_⟩
    change ‖packetQuot a c v q * packetQuot b d v (-q)‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁)
  have hdiff : DifferentiableOn ℂ F (Metric.ball (t : ℂ) R) := fun _ hq =>
    (localPair (Metric.ball_subset_closedBall hq)).1.differentiableWithinAt
  refine ⟨analytic_iterated_real_chain (f := F) (hdiff.analyticAt (Metric.ball_mem_nhds _ hR)) N, ?_⟩
  apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le N hR
  · exact ⟨hdiff, fun _ hq => (localPair
      (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall hq)).1.continuousAt.continuousWithinAt⟩
  · intro q hq
    exact (localPair (Metric.sphere_subset_closedBall hq)).2



end Problem
