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

-- from e06/library/l00
theorem tenth_density_of_ordinate_energy (E : ℝ → ℝ)
    (hcollision : ∀ᶠ T in Filter.atTop,
      2 * (zeroCount T : ℝ) ≤ simpleCriticalZeroCount T + E T)
    (henergy : ∀ᶠ T in Filter.atTop, E T ≤ 19 / 10 * (zeroCount T : ℝ)) :
    SimpleCriticalLowerDensityAtLeast (1 / 10) := by
  intro ε hε
  filter_upwards [hcollision, henergy] with T hc he
  have hN : 0 ≤ (zeroCount T : ℝ) := Nat.cast_nonneg _
  nlinarith [mul_nonneg hε.le hN]

-- from e07/library/l00
noncomputable section

namespace ContourMoment

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {s c : ℕ}

def residueForm (A : V →ₗ[ℝ] (Fin s → ℝ))
    (B I : V →ₗ[ℝ] (Fin c → ℝ)) (x : V) : ℝ :=
  (∑ i, (A x i) ^ 2) + 2 * ((∑ j, (B x j) ^ 2) - ∑ j, (I x j) ^ 2)

theorem positive_dimension_le (A : V →ₗ[ℝ] (Fin s → ℝ))
    (B I : V →ₗ[ℝ] (Fin c → ℝ))
    (hpos : ∀ x : V, x ≠ 0 → 0 < residueForm A B I x) :
    Module.finrank ℝ V ≤ s + c := by
  let L := A.prod B
  have hinj : Function.Injective L := by
    intro x y heq
    by_contra hne
    have hz : L (x - y) = 0 := by rw [map_sub, heq, sub_self]
    have ha : A (x - y) = 0 := congrArg Prod.fst hz
    have hb : B (x - y) = 0 := congrArg Prod.snd hz
    have hn : 0 ≤ ∑ j, (I (x - y) j) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hp := hpos (x - y) (sub_ne_zero.mpr hne)
    simp [residueForm, ha, hb] at hp
    simp only [map_sub, Pi.sub_apply] at hn
    linarith
  simpa using LinearMap.finrank_le_finrank_of_injective hinj

theorem simple_count_bound (A : V →ₗ[ℝ] (Fin s → ℝ))
    (B I : V →ₗ[ℝ] (Fin c → ℝ))
    (hpos : ∀ x : V, x ≠ 0 → 0 < residueForm A B I x)
    {N M : ℕ} (hcount : s + 2 * c + M ≤ N) :
    2 * Module.finrank ℝ V + M ≤ N + s := by
  have hd := positive_dimension_le A B I hpos
  omega

theorem density_of_positive_dimensions (d : ℝ → ℕ) (δ : ℝ)
    (hcount : ∀ᶠ T in Filter.atTop,
      2 * d T ≤ zeroCount T + simpleCriticalZeroCount T)
    (hdim : ∀ η > 0, ∀ᶠ T in Filter.atTop,
      (1 / 2 + δ - η) * (zeroCount T : ℝ) ≤ d T) :
    SimpleCriticalLowerDensityAtLeast (2 * δ) := by
  intro ε hε
  filter_upwards [hcount, hdim (ε / 2) (half_pos hε)] with T hc hd
  have hc' : 2 * (d T : ℝ) ≤ (zeroCount T : ℝ) + (simpleCriticalZeroCount T : ℝ) := by
    exact_mod_cast hc
  linarith only [hc', hd]

end ContourMoment

end

-- from e07/library/l01
namespace ContourLocal

open Filter Topology

theorem scaled_integrand_eq (m : ℕ) (u : ℂ) {r z b : ℂ} {g : ℂ → ℂ}
    (hg : HasDerivAt g b z) (hz : z ≠ r) :
    (z - r) * (u ^ 2 * (deriv (fun w : ℂ => (w - r) ^ (m + 1) * g w) z) ^ 3 /
      ((z - r) ^ (m + 1) * g z)) =
    (z - r) ^ (2 * m) * u ^ 2 * (((m : ℂ) + 1) * g z + (z - r) * b) ^ 3 / g z := by
  have ht : HasDerivAt (fun w : ℂ => w - r) 1 z := by
    simpa using (hasDerivAt_id z).sub_const r
  have hd : deriv (fun w : ℂ => (w - r) ^ (m + 1) * g w) z =
      (z - r) ^ m * (((m : ℂ) + 1) * g z + (z - r) * b) := by
    calc
      _ = _ := ((ht.pow (m + 1)).mul hg).deriv
      _ = _ := by simp [pow_succ] <;> ring
  rw [hd, two_mul, pow_add (z - r) m m, pow_succ (z - r) m]
  by_cases hu : g z = 0
  · simp [hu]
  · have ht0 := sub_ne_zero.mpr hz
    have hm0 := pow_ne_zero m ht0
    field_simp [hu, ht0, hm0] <;> ring

theorem analytic_scaled_germ (m : ℕ) (r : ℂ) {p g : ℂ → ℂ}
    (hp : AnalyticAt ℂ p r) (hg : AnalyticAt ℂ g r) (hu : g r ≠ 0) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H r ∧
      H r = (if m = 0 then (p r * g r) ^ 2 else 0) ∧
      ∀ᶠ z in 𝓝[≠] r,
        (z - r) * (p z ^ 2 * (deriv (fun w : ℂ => (w - r) ^ (m + 1) * g w) z) ^ 3 /
          ((z - r) ^ (m + 1) * g z)) = H z := by
  let H := fun z : ℂ => (z - r) ^ (2 * m) * p z ^ 2 *
    (((m : ℂ) + 1) * g z + (z - r) * deriv g z) ^ 3 / g z
  refine ⟨H, ?_, ?_, ?_⟩
  · have ht : AnalyticAt ℂ (fun z : ℂ => z - r) r := by
      first | exact analyticAt_id.sub analyticAt_const | fun_prop
    have hc : AnalyticAt ℂ (fun _ : ℂ => (m : ℂ) + 1) r := analyticAt_const
    have hb : AnalyticAt ℂ (fun z => ((m : ℂ) + 1) * g z + (z - r) * deriv g z) r :=
      (hc.mul hg).add (ht.mul hg.deriv)
    exact ((((ht.pow (2 * m)).mul (hp.pow 2)).mul (hb.pow 3)).div hg hu)
  · by_cases hm : m = 0
    · subst m
      simp [H] <;> field_simp [hu] <;> ring
    · have h2 : 2 * m ≠ 0 := by omega
      simp [H, hm, h2]
  · have ha : ∀ᶠ z in 𝓝 r, AnalyticAt ℂ g z := by
      first
      | exact hg.eventually_analyticAt
      | exact isOpen_analyticAt.mem_nhds hg
      | exact isOpen_setOf_analyticAt.mem_nhds hg
    have hz : ∀ᶠ z in 𝓝[≠] r, z ≠ r := self_mem_nhdsWithin
    filter_upwards [hz, ha.filter_mono nhdsWithin_le_nhds] with z hzr hzg
    exact scaled_integrand_eq m (p z) hzg.differentiableAt.hasDerivAt hzr

end ContourLocal

-- from e07/library/l02
open Set MeasureTheory
open scoped ENNReal

namespace PassingCenters

theorem increment_sq_le_energy {f g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ∀ x, HasDerivAt f (g x) x) (hg : Continuous g) :
    (f b - f a)^2 ≤ (b-a) * ∫ x in a..b, (g x)^2 := by
  rcases hab.eq_or_lt with rfl | hab'
  · simp
  let c : ℝ := (f b - f a) / (b-a)
  have hc : c * (b-a) = f b - f a := div_mul_cancel₀ _ (sub_ne_zero.mpr hab'.ne')
  have hFTC : (∫ x in a..b, g x) = f b - f a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf x)
      (hg.intervalIntegrable _ _)
  have h₁ : Continuous (fun x => (g x)^2 - (2*c) * g x) := by fun_prop
  have h₂ : Continuous (fun x => (2*c) * g x) := by fun_prop
  have h₃ : Continuous (fun x => (g x)^2) := by fun_prop
  have hQ : 0 ≤ (∫ x in a..b, (g x)^2) - (2*c)*(f b-f a) + (b-a)*c^2 := by
    calc
      0 ≤ ∫ x in a..b, (g x-c)^2 :=
        intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg _)
      _ = ∫ x in a..b, ((g x)^2 - (2*c)*g x) + c^2 := by
        apply intervalIntegral.integral_congr
        intro x _
        ring
      _ = _ := by
        rw [intervalIntegral.integral_add (h₁.intervalIntegrable _ _) intervalIntegrable_const,
          intervalIntegral.integral_sub (h₃.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, hFTC, intervalIntegral.integral_const, smul_eq_mul]
  rw [← hc] at hQ ⊢
  nlinarith only [mul_nonneg (sub_nonneg.mpr hab) hQ]

theorem two_tests {F D A : ℝ → ℝ} {t h : ℝ} (hh : 0 < h)
    (hF : ∀ x, HasDerivAt F (D x) x) (hD : ∀ x, HasDerivAt D (A x) x)
    (hA : Continuous A) (hsmall : 2 * |F t| ≤ h * |D t|)
    (hcurv : 4*h*(∫ v in t-h..t+h, (A v)^2) < (D t)^2) :
    ∃ x ∈ Icc (t-h) (t+h), F x = 0 ∧ D x ≠ 0 := by
  let E := ∫ v in t-h..t+h, (A v)^2
  change 4*h*E < (D t)^2 at hcurv
  have hA₂ : Continuous (fun v => (A v)^2) := by fun_prop
  have hseg (a b : ℝ) (ha : t-h ≤ a) (hab : a ≤ b) (hb : b ≤ t+h)
      (hlen : b-a ≤ h) : (D b-D a)^2 ≤ h*E := by
    have hmono : (∫ v in a..b, (A v)^2) ≤ E :=
      intervalIntegral.integral_mono_interval ha hab hb
        (Filter.Eventually.of_forall (fun v => sq_nonneg (A v))) (hA₂.intervalIntegrable _ _)
    exact (increment_sq_le_energy hab hD hA).trans
      (mul_le_mul hlen hmono (intervalIntegral.integral_nonneg hab (fun v _ => sq_nonneg _)) hh.le)
  have hnear (x : ℝ) (hx : x ∈ Icc (t-h) (t+h)) : |D x-D t| < |D t|/2 := by
    have hs : (D x-D t)^2 ≤ h*E := by
      rcases le_total t x with htx | hxt
      · exact hseg t x (by linarith) htx hx.2 (by linarith [hx.2])
      · nlinarith only [hseg x t hx.1 hxt (by linarith) (by linarith [hx.1])]
    by_contra! hle
    have hp := mul_self_le_mul_self (by positivity : 0 ≤ |D t|/2) hle
    nlinarith only [hp, sq_abs (D x-D t), sq_abs (D t), hs, hcurv]
  have hcont : Continuous F := continuous_iff_continuousAt.mpr (fun x => (hF x).continuousAt)
  obtain ⟨a, ha, hea⟩ := exists_hasDerivAt_eq_slope F D (show t-h < t by linarith)
    hcont.continuousOn (fun x _ => hF x)
  obtain ⟨b, hb, heb⟩ := exists_hasDerivAt_eq_slope F D (show t < t+h by linarith)
    hcont.continuousOn (fun x _ => hF x)
  rw [show t-(t-h) = h by ring] at hea
  rw [show t+h-t = h by ring] at heb
  have hleft := (eq_div_iff hh.ne').mp hea
  have hright := (eq_div_iff hh.ne').mp heb
  have hda := abs_lt.mp (hnear a ⟨ha.1.le, by linarith [ha.2]⟩)
  have hdb := abs_lt.mp (hnear b ⟨by linarith [hb.1], hb.2.le⟩)
  have hfval := abs_le.mp (show |F t| ≤ h*|D t|/2 by linarith)
  have hroot : (0 : ℝ) ∈ F '' Icc (t-h) (t+h) := by
    rcases le_or_gt 0 (D t) with hp | hn
    · rw [abs_of_nonneg hp] at hda hdb hfval
      apply intermediate_value_Icc (by linarith) hcont.continuousOn
      exact ⟨by nlinarith only [mul_lt_mul_of_pos_right hda.1 hh, hleft, hfval.2],
        by nlinarith only [mul_lt_mul_of_pos_right hdb.1 hh, hright, hfval.1]⟩
    · rw [abs_of_neg hn] at hda hdb hfval
      apply intermediate_value_Icc' (by linarith) hcont.continuousOn
      exact ⟨by nlinarith only [mul_lt_mul_of_pos_right hdb.2 hh, hright, hfval.2],
        by nlinarith only [mul_lt_mul_of_pos_right hda.2 hh, hleft, hfval.1]⟩
  obtain ⟨x, hx, hx0⟩ := hroot
  refine ⟨x, hx, hx0, ?_⟩
  intro hd0
  have hp := hnear x hx
  rw [hd0, zero_sub, abs_neg] at hp
  linarith [abs_nonneg (D t)]

end PassingCenters

-- from e07/library/l03
open Set MeasureTheory
open scoped ENNReal

namespace PassingCenters

theorem volume_le_of_root_cover {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    {G : Set ℝ} {h : ℝ}
    (hcover : ∀ t ∈ G, ∃ i ∈ s, c i ∈ Icc (t-h) (t+h)) :
    volume G ≤ (s.card : ℝ≥0∞) * ENNReal.ofReal (2*h) := by
  classical
  have hlen (u : ℝ) : u+h-(u-h) = 2*h := by ring
  calc
    volume G ≤ volume (⋃ i ∈ s, Icc (c i-h) (c i+h)) := by
      apply measure_mono
      intro t ht
      obtain ⟨i, hi, h₁, h₂⟩ := hcover t ht
      exact mem_iUnion₂.mpr ⟨i, hi, by constructor <;> linarith⟩
    _ ≤ ∑ i ∈ s, volume (Icc (c i-h) (c i+h)) :=
      measure_biUnion_finset_le s fun i => Icc (c i-h) (c i+h)
    _ = _ := by simp [Real.volume_Icc, hlen, nsmul_eq_mul]

theorem volume_le_simpleCriticalZeroCount {T h : ℝ} {G : Set ℝ}
    (hN : 0 < zeroCount T)
    (hcert : ∀ t ∈ G, ∃ ρ : ℂ, IsNontrivialZero ρ ∧ ρ.re = 1 / 2 ∧
      0 < ρ.im ∧ ρ.im ≤ T ∧ analyticOrderAt riemannZeta ρ = 1 ∧
      ρ.im ∈ Icc (t-h) (t+h)) :
    volume G ≤ (simpleCriticalZeroCount T : ℝ≥0∞) * ENNReal.ofReal (2*h) := by
  classical
  let S : Set ℂ := {ρ : ℂ | IsNontrivialZero ρ ∧ ρ.re = 1 / 2 ∧
    0 < ρ.im ∧ ρ.im ≤ T ∧ analyticOrderAt riemannZeta ρ = 1}
  change volume G ≤ (S.ncard : ℝ≥0∞) * ENNReal.ofReal (2*h)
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
  rw [ncard_eq_toFinset_card S hS]
  apply volume_le_of_root_cover hS.toFinset Complex.im
  intro t ht
  obtain ⟨ρ, hz, hre, hp, hT, ho, hw⟩ := hcert t ht
  exact ⟨ρ, hS.mem_toFinset.mpr ⟨hz, hre, hp, hT, ho⟩, hw⟩

theorem density_of_passing_measure {p C : ℝ} (hp : 0 ≤ p) (hC : 0 < C)
    (G : ℝ → Set ℝ)
    (hcert : ∀ᶠ T in Filter.atTop, 0 < zeroCount T → ∀ t ∈ G T,
      ∃ ρ : ℂ, IsNontrivialZero ρ ∧ ρ.re = 1 / 2 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧
        analyticOrderAt riemannZeta ρ = 1 ∧
        ρ.im ∈ Icc (t - 1 / Real.log T) (t + 1 / Real.log T))
    (hgood : ∀ᶠ T in Filter.atTop, ENNReal.ofReal (p*T) ≤ volume (G T))
    (hden : ∀ᶠ T in Filter.atTop, (zeroCount T : ℝ) ≤ C*T*Real.log T) :
    SimpleCriticalLowerDensityAtLeast (p/(2*C)) := by
  intro ε hε
  filter_upwards [hcert, hgood, hden, Filter.eventually_ge_atTop (2 : ℝ)] with T hc hg hd hT
  by_cases hN : 0 < zeroCount T
  · have hl : 0 < Real.log T := Real.log_pos (by linarith)
    have hv := hg.trans (volume_le_simpleCriticalZeroCount (h := 1 / Real.log T) hN (hc hN))
    have hlen : 0 ≤ 2*(1/Real.log T) := by positivity
    have hS : 0 ≤ (simpleCriticalZeroCount T : ℝ) := Nat.cast_nonneg _
    have hm : p*T ≤ (simpleCriticalZeroCount T : ℝ) * (2*(1/Real.log T)) := by
      apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hS hlen)).mp
      rw [ENNReal.ofReal_mul hS]
      simpa using hv
    have hm' : p*T*Real.log T ≤ 2*(simpleCriticalZeroCount T : ℝ) := by
      calc
        _ ≤ ((simpleCriticalZeroCount T : ℝ)*(2*(1/Real.log T))) * Real.log T :=
          mul_le_mul_of_nonneg_right hm hl.le
        _ = _ := by field_simp [hl.ne'] <;> ring
    calc
      _ ≤ (p/(2*C)) * (zeroCount T : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      _ = (p*(zeroCount T : ℝ))/(2*C) := by ring
      _ ≤ _ := (div_le_iff₀ (by positivity : 0 < 2*C)).mpr (by
        nlinarith only [mul_le_mul_of_nonneg_left hd hp, mul_le_mul_of_nonneg_left hm' hC.le])
  · have hz : zeroCount T = 0 := by omega
    rw [hz, Nat.cast_zero, mul_zero]
    exact Nat.cast_nonneg _

end PassingCenters

namespace GrowingDisk

open Filter Topology
noncomputable section

theorem answer (κ : ℝ) (hκ : κ = 0) : SimpleCriticalLowerDensityAtLeast κ :=
  density_of_nonpos (le_of_eq hκ)

def X (s : ℂ) : ℂ := 1 + s * (s - 1) * completedRiemannZeta₀ s

theorem analyticAt_X (s : ℂ) : AnalyticAt ℂ X s := by
  apply Differentiable.analyticAt
  unfold X
  have hd := differentiable_completedZeta₀
  fun_prop

theorem X_eq_zeta {s : ℂ} (hp : 0 < s.re) (h1 : s ≠ 1) :
    X s = (s * (s - 1) * s.Gammaℝ) * riemannZeta s := by
  have h0 : s ≠ 0 := by rintro rfl; simp at hp
  have hn : 1 - s ≠ 0 := sub_ne_zero.mpr h1.symm
  have hG := Gammaℝ_ne_zero_of_re_pos hp
  rw [X, riemannZeta_def_of_ne_zero h0, completedRiemannZeta_eq]
  field_simp [h0, hn, hG] <;> ring

theorem X_two_ne : X 2 ≠ 0 := by
  have hp : 0 < (2 : ℂ).re := by change (0 : ℝ) < 2; norm_num
  have h1 : (2 : ℂ) ≠ 1 := by norm_num
  rw [X_eq_zeta hp h1]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr h1))
    (Gammaℝ_ne_zero_of_re_pos hp))
    (riemannZeta_ne_zero_of_one_le_re (by change (1 : ℝ) ≤ 2; norm_num))

theorem gammaR_diff {w : ℂ} (hw : 0 < w.re) : DifferentiableAt ℂ Complex.Gammaℝ w := by
  have ha (n : ℕ) : w / 2 ≠ -(n : ℂ) := by
    intro he
    have hh := congrArg Complex.re he
    norm_num [Complex.div_re, Complex.normSq_apply] at hh
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hg : DifferentiableAt ℂ (fun v : ℂ => Complex.Gamma (v / 2)) w :=
    (Complex.differentiableAt_Gamma _ ha).comp w
      (by fun_prop : DifferentiableAt ℂ (fun v : ℂ => v / 2) w)
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  unfold Complex.Gammaℝ
  first
  | apply DifferentiableAt.mul
    · first
      | simp only [Complex.cpow_def_of_ne_zero hπ]; fun_prop
      | simp only [Complex.cpow_def, if_neg hπ]; fun_prop
      | fun_prop (disch := exact hπ)
    · exact hg
  | simp only [Complex.cpow_def, if_neg hπ]; fun_prop

theorem order_X {z : ℂ} (hz : 0 < z.re) (hz1 : z ≠ 1) :
    analyticOrderAt X z = analyticOrderAt riemannZeta z := by
  let U := {w : ℂ | 0 < w.re} ∩ ({1} : Set ℂ)ᶜ
  have hu : U ∈ 𝓝 z :=
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      isClosed_singleton.isOpen_compl).mem_nhds ⟨hz, hz1⟩
  let F := fun w : ℂ => w * (w-1) * w.Gammaℝ
  have hg : AnalyticAt ℂ Complex.Gammaℝ z := by
    apply DifferentiableOn.analyticAt (s := U) _ hu
    exact fun w hw => (gammaR_diff hw.1).differentiableWithinAt
  have hf : AnalyticAt ℂ F z :=
    (analyticAt_id.mul (analyticAt_id.sub analyticAt_const)).mul hg
  have hf0 : F z ≠ 0 := by
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz
    exact mul_ne_zero (mul_ne_zero hz0 (sub_ne_zero.mpr hz1)) (Gammaℝ_ne_zero_of_re_pos hz)
  have hζ : AnalyticAt ℂ riemannZeta z := by
    apply DifferentiableOn.analyticAt (s := U) _ hu
    exact fun w hw => (differentiableAt_riemannZeta (show w ≠ 1 from hw.2)).differentiableWithinAt
  have hloc : X =ᶠ[𝓝 z] F * riemannZeta := by
    filter_upwards [hu] with w hw
    exact X_eq_zeta hw.1 hw.2
  rw [analyticOrderAt_congr hloc, analyticOrderAt_mul hf hζ,
    analyticOrderAt_eq_zero.mpr (Or.inr hf0), zero_add]

theorem divisor_X {K : Set ℂ} {z : ℂ} (hz : z ∈ K) :
    MeromorphicOn.divisor X K z = ((analyticOrderAt X z).toNat : ℤ) := by
  have hm : MeromorphicOn X K := fun w _ => (analyticAt_X w).meromorphicAt
  rw [MeromorphicOn.divisor_apply hm hz, (analyticAt_X z).meromorphicOrderAt_eq]
  cases analyticOrderAt X z using ENat.recTopCoe <;> rfl

theorem inner_radius {T R : ℝ} (hTR : T + 2 ≤ R) {z : ℂ}
    (hz : z ∈ nontrivialZerosUpTo T) : ‖(2 : ℂ)-z‖ ≤ R := by
  obtain ⟨⟨_, hr, hr'⟩, hi, hi'⟩ := hz
  have H := Complex.norm_le_abs_re_add_abs_im (2-z)
  rw [Complex.sub_re, Complex.sub_im, show (2 : ℂ).re = 2 from rfl,
    show (2 : ℂ).im = 0 from rfl, zero_sub, abs_neg, abs_of_pos hi,
    abs_of_nonneg (by linarith : 0 ≤ 2-z.re)] at H
  linarith

theorem growing_disk_jensen {T R : ℝ} (hR : 0 < R) (hTR : T+2 ≤ R) :
    (zeroCount T : ℝ) * Real.log 2 + Real.log ‖X 2‖ ≤
      Real.circleAverage (fun z => Real.log ‖X z‖) 2 (2*R) := by
  classical
  let K := Metric.closedBall (2 : ℂ) |2*R|
  let D := MeromorphicOn.divisor X K
  have hcomp : IsCompact K := isCompact_closedBall _ _
  have hfin : (Function.support (D : ℂ → ℤ)).Finite := by
    first | exact D.finiteSupport hcomp | exact D.finite_support hcomp | exact?
  have hwithin : Function.support (D : ℂ → ℤ) ⊆ K := D.supportWithinDomain
  let A := hfin.toFinset
  let n := (nontrivialZerosUpTo T).indicator zetaZeroOrder
  let q := fun z : ℂ => (D z : ℝ) * Real.log (2*R*‖(2 : ℂ)-z‖⁻¹)
  have hrad : |2*R| = 2*R := abs_of_pos (by positivity)
  have hdist (z : ℂ) : z ∈ K ↔ ‖(2 : ℂ)-z‖ ≤ 2*R := by
    rw [← dist_eq_norm, dist_comm]
    simp [K, Metric.mem_closedBall, hrad]
  have hD (z : ℂ) (hz : z ∈ nontrivialZerosUpTo T) : D z = (zetaZeroOrder z : ℤ) := by
    have hr := inner_radius hTR hz
    have h1 : z ≠ 1 := by
      intro he
      have hh := hz.1.2.2
      simp [he] at hh
    rw [show D z = _ from divisor_X ((hdist z).mpr (by linarith)), order_X hz.1.2.1 h1]
    rfl
  have hnA : Function.support n ⊆ (A : Set ℂ) := by
    intro z hz
    change n z ≠ 0 at hz
    by_cases hm : z ∈ nontrivialZerosUpTo T
    · apply hfin.mem_toFinset.mpr
      change D z ≠ 0
      rw [hD z hm]
      exact_mod_cast (show zetaZeroOrder z ≠ 0 by simpa [n, hm] using hz)
    · simp [n, hm] at hz
  have hqA : Function.support q ⊆ (A : Set ℂ) := by
    intro z hz
    apply hfin.mem_toFinset.mpr
    change D z ≠ 0
    intro h0
    exact hz (by simp [q, h0])
  have hN : zeroCount T = ∑ z ∈ A, n z := by
    rw [zeroCount, finsum_mem_def]
    exact finsum_eq_sum_of_support_subset _ hnA
  have hJ := (show AnalyticOnNhd ℂ X K from fun z _ => analyticAt_X z).circleAverage_log_norm
    (c := (2 : ℂ)) (R := 2*R) X_two_ne
  rw [hJ]
  refine add_le_add ?_ le_rfl
  change _ ≤ ∑ᶠ z, q z
  rw [finsum_eq_sum_of_support_subset _ hqA, hN, Nat.cast_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro z hzA
  have hzK := hwithin (hfin.mem_toFinset.mp hzA)
  have hzD : 0 ≤ (D z : ℝ) := by
    change 0 ≤ ((MeromorphicOn.divisor X K z : ℤ) : ℝ)
    rw [divisor_X hzK]
    positivity
  by_cases hm : z ∈ nontrivialZerosUpTo T
  · have hr := inner_radius hTR hm
    have hn0 : 0 < ‖(2 : ℂ)-z‖ := by
      apply norm_pos_iff.mpr
      intro he
      have hh := hm.1.2.2
      rw [← sub_eq_zero.mp he] at hh
      change (2 : ℝ) < 1 at hh
      norm_num at hh
    have hw : (2 : ℝ) ≤ 2*R*‖(2 : ℂ)-z‖⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hn0]
      linarith
    simp only [n, Set.indicator_of_mem hm, q, hD z hm, Int.cast_natCast]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hw) (Nat.cast_nonneg _)
  · simp only [n, Set.indicator_of_notMem hm, Nat.cast_zero, zero_mul, q]
    apply mul_nonneg hzD
    by_cases h0 : (2 : ℂ)-z = 0
    · simp [h0]
    · apply Real.log_nonneg
      rw [← div_eq_mul_inv, le_div_iff₀ (norm_pos_iff.mpr h0), one_mul]
      exact (hdist z).mp hzK

theorem zeroCount_disk_bound {T R M : ℝ} (hR : 0 < R) (hTR : T+2 ≤ R) (hM : 1 ≤ M)
    (hb : ∀ z : ℂ, ‖z-2‖ = 2*R → ‖X z‖ ≤ M) :
    (zeroCount T : ℝ) * Real.log 2 + Real.log ‖X 2‖ ≤ Real.log M := by
  refine (growing_disk_jensen hR hTR).trans ?_
  have hi : MeromorphicOn X (Metric.sphere (2 : ℂ) |2*R|) :=
    fun z _ => (analyticAt_X z).meromorphicAt
  calc
    _ ≤ Real.circleAverage (fun _ : ℂ => Real.log M) 2 (2*R) := by
      apply Real.circleAverage_mono hi.circleIntegrable_log_norm
      · first | exact continuous_const.circleIntegrable _ _ | exact circleIntegrable_const .. | exact?
      · intro z hz
        have hd : dist z 2 = |2*R| := hz
        rw [dist_eq_norm, abs_of_pos (by positivity : 0 < 2*R)] at hd
        by_cases h0 : X z = 0
        · simpa only [h0, norm_zero, Real.log_zero] using Real.log_nonneg hM
        · exact Real.log_le_log (norm_pos_iff.mpr h0) (hb z hd)
    _ = _ := Real.circleAverage_const _ _ _

theorem norm_X_le_of_theta_bound {s : ℂ} {R : ℕ} (hs : ‖s-2‖ ≤ 2*(R : ℝ))
    (hθ : ‖completedRiemannZeta₀ s‖ ≤ 4*(R.factorial : ℝ)) :
    ‖X s‖ ≤ 1 + 4*(2*(R : ℝ)+2)*(2*(R : ℝ)+1)*(R.factorial : ℝ) := by
  have h₁ : ‖s‖ ≤ 2*(R : ℝ)+2 := calc
    ‖s‖ = ‖(s-2)+2‖ := by rw [sub_add_cancel]
    _ ≤ ‖s-2‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
    _ ≤ _ := by simpa using add_le_add_right hs 2
  have h₂ : ‖s-1‖ ≤ 2*(R : ℝ)+1 := calc
    ‖s-1‖ = ‖(s-2)+1‖ := by congr 1; ring
    _ ≤ ‖s-2‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
    _ ≤ _ := by simpa using add_le_add_right hs 1
  calc
    _ ≤ ‖(1 : ℂ)‖ + ‖s * (s - 1) * completedRiemannZeta₀ s‖ := norm_add_le _ _
    _ = 1 + (‖s‖ * ‖s-1‖) * ‖completedRiemannZeta₀ s‖ := by simp only [norm_one, norm_mul]
    _ ≤ 1 + ((2*(R : ℝ)+2)*(2*(R : ℝ)+1))*(4*(R.factorial : ℝ)) := by gcongr
    _ = _ := by ring

theorem factorial_jensen_of_theta_bound {T : ℝ} {R : ℕ}
    (hR : 0 < (R : ℝ)) (hTR : T+2 ≤ R)
    (hθ : ∀ z : ℂ, ‖z-2‖ = 2*(R : ℝ) → ‖completedRiemannZeta₀ z‖ ≤ 4*(R.factorial : ℝ)) :
    (zeroCount T : ℝ) * Real.log 2 + Real.log ‖X 2‖ ≤
      Real.log (1 + 4*(2*(R : ℝ)+2)*(2*(R : ℝ)+1)*(R.factorial : ℝ)) := by
  apply zeroCount_disk_bound hR hTR
  · have hp : 0 ≤ 4*(2*(R : ℝ)+2)*(2*(R : ℝ)+1)*(R.factorial : ℝ) := by positivity
    linarith only [hp]
  · exact fun z hz => norm_X_le_of_theta_bound hz.le (hθ z hz)

end
end GrowingDisk


#check @answer
#print axioms answer

end Problem
