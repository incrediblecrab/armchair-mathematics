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

namespace SpoiledCells

open Set Filter Topology MeasureTheory
open scoped ENNReal

theorem oriented_taylor_energy {F D A G : ℝ → ℝ}
    (hF : ∀ t, HasDerivAt F (D t) t) (hD : ∀ t, HasDerivAt D (A t) t)
    (hA : ∀ t, HasDerivAt A (G t) t) (hG : Continuous G)
    {u : ℝ} (hu : F u = 0) (hd : D u = 0) (ha : A u = 0) (x : ℝ) :
    20 * (F x)^2 ≤ (x-u)^5 * ∫ v in u..x, (G v)^2 := by
  by_cases he : x = u
  · subst x
    simp [hu]
  have hk (t : ℝ) : HasDerivAt (fun v : ℝ => x-v) (-1) t := by
    have hc : HasDerivAt (fun _ : ℝ => x) 0 t := hasDerivAt_const t x
    have hi : HasDerivAt (fun v : ℝ => v) 1 t := hasDerivAt_id t
    simpa only [Pi.sub_def, zero_sub] using hc.sub hi
  have hP (t : ℝ) : HasDerivAt
      (fun v => 2 * F v + 2 * ((x-v) * D v) + (x-v)^2 * A v)
      ((x-t)^2 * G t) t := by
    convert (((hF t).const_mul 2).add (((hk t).mul (hD t)).const_mul 2)).add
      (((hk t).pow 2).mul (hA t)) using 1 <;> try simp only [Pi.pow_apply]
    all_goals ring
  have hK (t : ℝ) : HasDerivAt (fun v => (-1/5 : ℝ) * (x-v)^5) ((x-t)^4) t := by
    convert (((hk t).pow 5).const_mul (-1/5 : ℝ)) using 1 <;> ring
  have hcont : Continuous (fun v => (x-v)^2 * G v) := by fun_prop
  have hpow : Continuous (fun v : ℝ => (x-v)^4) := by fun_prop
  have hI : (∫ v in u..x, (x-v)^2 * G v) = 2 * F x := by
    simpa [hu, hd, ha] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hP t) (hcont.intervalIntegrable u x)
  have hJ : (∫ v in u..x, (x-v)^4) = (x-u)^5/5 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hK t)
      (hpow.intervalIntegrable u x)]
    ring
  let c := 10 * F x / (x-u)^5
  have hc : c * (x-u)^5 = 10 * F x :=
    div_mul_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr he))
  have h₁ : Continuous (fun v => (G v)^2 - (2*c)*((x-v)^2*G v)) := by fun_prop
  have h₂ : Continuous (fun v => (2*c)*((x-v)^2*G v)) := by fun_prop
  have h₃ : Continuous (fun v => c^2*(x-v)^4) := by fun_prop
  have h₄ : Continuous (fun v => (G v)^2) := by fun_prop
  have hQ : (∫ v in u..x, (G v - c*(x-v)^2)^2) =
      (∫ v in u..x, (G v)^2) - (2*c)*(2*F x) + c^2*((x-u)^5/5) := by
    calc
      _ = ∫ v in u..x, ((G v)^2 - (2*c)*((x-v)^2*G v)) + c^2*(x-v)^4 := by
        apply intervalIntegral.integral_congr
        intro v _
        ring
      _ = _ := by
        rw [intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₃.intervalIntegrable _ _),
          intervalIntegral.integral_sub (h₄.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hI, hJ]
  have hs : 0 ≤ (x-u)^5 * ∫ v in u..x, (G v - c*(x-v)^2)^2 := by
    rcases le_total u x with h | h
    · exact mul_nonneg (pow_nonneg (sub_nonneg.mpr h) _)
        (intervalIntegral.integral_nonneg h (fun _ _ => sq_nonneg _))
    · have hneg : (x-u)^5 ≤ 0 := calc
        (x-u)^5 = -((u-x)^5) := by ring
        _ ≤ 0 := neg_nonpos.mpr (pow_nonneg (sub_nonneg.mpr h) _)
      rw [intervalIntegral.integral_symm]
      exact mul_nonneg_of_nonpos_of_nonpos hneg (neg_nonpos.mpr
        (intervalIntegral.integral_nonneg h (fun _ _ => sq_nonneg _)))
  have halg (E : ℝ) : (x-u)^5 * (E - (2*c)*(2*F x) + c^2*((x-u)^5/5)) =
      (x-u)^5 * E - 20*(F x)^2 := by
    calc
      _ = (x-u)^5*E - 4*(c*(x-u)^5)*F x + (c*(x-u)^5)^2/5 := by ring
      _ = _ := by rw [hc]; ring
  rw [hQ, halg] at hs
  exact sub_nonneg.mp hs

theorem cheap_cell_interval {F D A G : ℝ → ℝ}
    (hF : ∀ t, HasDerivAt F (D t) t) (hD : ∀ t, HasDerivAt D (A t) t)
    (hA : ∀ t, HasDerivAt A (G t) t) (hG : Continuous G)
    {a b u r B : ℝ} (hu : u ∈ Icc a b)
    (hf : F u = 0) (hd : D u = 0) (ha : A u = 0)
    (hr : 0 < r) (hw : r ≤ b-a) (hB : (∫ v in a..b, (G v)^2) ≤ B) :
    ∃ l : ℝ, a ≤ l ∧ l+r ≤ b ∧ ∀ x ∈ Icc l (l+r), 20*(F x)^2 ≤ B*r^5 := by
  have hG₂ : Continuous (fun v => (G v)^2) := by fun_prop
  have hseg (s t : ℝ) (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) (hlen : t-s ≤ r) :
      (t-s)^5 * (∫ v in s..t, (G v)^2) ≤ B*r^5 := by
    have hm : (∫ v in s..t, (G v)^2) ≤ (∫ v in a..b, (G v)^2) :=
      intervalIntegral.integral_mono_interval hs hst ht
        (Filter.Eventually.of_forall (fun v => sq_nonneg (G v))) (hG₂.intervalIntegrable _ _)
    rw [mul_comm B]
    exact mul_le_mul (pow_le_pow_left₀ (sub_nonneg.mpr hst) hlen 5) (hm.trans hB)
      (intervalIntegral.integral_nonneg hst (fun _ _ => sq_nonneg _)) (pow_nonneg hr.le _)
  let l := max a (u-r)
  have h₁ : a ≤ l := le_max_left _ _
  have h₂ : u-r ≤ l := le_max_right _ _
  have h₃ : l ≤ u := max_le hu.1 (by linarith)
  have h₄ : l ≤ b-r := max_le (by linarith) (by linarith [hu.2])
  refine ⟨l, h₁, by linarith, ?_⟩
  intro x hx
  obtain ⟨hlx, hxr⟩ := hx
  have h := oriented_taylor_energy hF hD hA hG hf hd ha x
  rcases le_total u x with hux | hxu
  · exact h.trans (hseg u x hu.1 hux (by linarith) (by linarith))
  · have hn : (x-u)^5 = -((u-x)^5) := by ring
    rw [hn, intervalIntegral.integral_symm, neg_mul_neg] at h
    exact h.trans (hseg x u (h₁.trans hlx) hxu hu.2 (by linarith))

private def positiveSide (F A : ℝ → ℝ) : Set ℝ :=
  interior {x | 0 < F x ∨ 0 ≤ F x ∧ 0 < A x}

private theorem side_of_pos {F A : ℝ → ℝ} (hc : Continuous F)
    {u : ℝ} (hu : 0 < F u) : u ∈ positiveSide F A := by
  apply mem_interior_iff_mem_nhds.mpr
  have hh : ∀ᶠ x in 𝓝 u, 0 < F x := hc.continuousAt (Ioi_mem_nhds hu)
  filter_upwards [hh] with x hx
  exact Or.inl hx

private theorem side_of_curvature {F D A : ℝ → ℝ}
    (hF : ∀ t, HasDerivAt F (D t) t) (hD : ∀ t, HasDerivAt D (A t) t)
    (hA : Continuous A) {u : ℝ} (hf : F u = 0) (hd : D u = 0) (ha : 0 < A u) :
    u ∈ positiveSide F A := by
  have hh : ∀ᶠ t in 𝓝 u, 0 < A t := hA.continuousAt (Ioi_mem_nhds ha)
  obtain ⟨d, hdp, hball⟩ := Metric.eventually_nhds_iff.mp hh
  have hpos (t : ℝ) (h₁ : u-d < t) (h₂ : t < u+d) : 0 ≤ A t :=
    (hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)).le
  apply mem_interior_iff_mem_nhds.mpr
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨d, hdp, ?_⟩
  intro x hx
  refine Or.inr ⟨?_, hball hx⟩
  rw [Real.dist_eq, abs_lt] at hx
  have hprim (t : ℝ) : HasDerivAt (fun v => F v + (x-v)*D v) ((x-t)*A t) t := by
    have hc : HasDerivAt (fun _ : ℝ => x) 0 t := hasDerivAt_const t x
    have hi : HasDerivAt (fun v : ℝ => v) 1 t := hasDerivAt_id t
    have hk : HasDerivAt (fun v : ℝ => x-v) (-1) t := by
      simpa only [Pi.sub_def, zero_sub] using hc.sub hi
    convert (hF t).add (hk.mul (hD t)) using 1 <;> ring
  have hc : Continuous (fun v => (x-v)*A v) := by fun_prop
  have hI : (∫ v in u..x, (x-v)*A v) = F x := by
    simpa [hf, hd] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hprim t) (hc.intervalIntegrable u x)
  rw [← hI]
  rcases le_total u x with h | h
  · apply intervalIntegral.integral_nonneg h
    intro t ht
    exact mul_nonneg (sub_nonneg.mpr ht.2)
      (hpos t (by linarith [ht.1]) (by linarith [ht.2, hx.2]))
  · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_nonneg h
    intro t ht
    exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith [ht.1])
      (hpos t (by linarith [ht.1, hx.1]) (by linarith [ht.2])))

theorem sign_cell_witness {F D A : ℝ → ℝ}
    (hF : ∀ t, HasDerivAt F (D t) t) (hD : ∀ t, HasDerivAt D (A t) t)
    (hA : Continuous A) {a b : ℝ} (hab : a ≤ b) (hop : F a * F b < 0) :
    ∃ u ∈ Ioo a b, F u = 0 ∧ (D u ≠ 0 ∨ A u = 0) := by
  classical
  by_contra hn
  have hroot {x : ℝ} (hx : x ∈ Icc a b) (hz : F x = 0) : D x = 0 ∧ A x ≠ 0 := by
    have hl : a ≠ x := by rintro rfl; simp [hz] at hop
    have hr : x ≠ b := by rintro rfl; simp [hz] at hop
    have hi : x ∈ Ioo a b := ⟨lt_of_le_of_ne hx.1 hl, lt_of_le_of_ne hx.2 hr⟩
    exact ⟨not_not.mp (fun h => hn ⟨x, hi, hz, Or.inl h⟩),
      fun h => hn ⟨x, hi, hz, Or.inr h⟩⟩
  let p := positiveSide F A
  let n := positiveSide (fun t => -F t) (fun t => -A t)
  have hc : Continuous F := continuous_iff_continuousAt.mpr (fun x => (hF x).continuousAt)
  have hp {x} (hx : 0 < F x) : x ∈ p := side_of_pos hc hx
  have hm {x} (hx : F x < 0) : x ∈ n := side_of_pos hc.neg (neg_pos.mpr hx)
  have hcover : Icc a b ⊆ p ∪ n := by
    intro x hx
    rcases lt_trichotomy (F x) 0 with h | h | h
    · exact Or.inr (hm h)
    · obtain ⟨hz, hne⟩ := hroot hx h
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr (side_of_curvature (fun t => (hF t).neg) (fun t => (hD t).neg)
          hA.neg (by simp [h]) (by simp [hz]) (neg_pos.mpr hlt))
      · exact Or.inl (side_of_curvature hF hD hA h hz hgt)
    · exact Or.inl (hp h)
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hboth : (Icc a b ∩ p).Nonempty ∧ (Icc a b ∩ n).Nonempty := by
    rcases mul_neg_iff.mp hop with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> first
      | exact ⟨⟨a, ha, hp h₁⟩, ⟨b, hb, hm h₂⟩⟩
      | exact ⟨⟨b, hb, hp h₂⟩, ⟨a, ha, hm h₁⟩⟩
  obtain ⟨x, _, hxp, hxn⟩ := isPreconnected_Icc p n isOpen_interior isOpen_interior
    hcover hboth.1 hboth.2
  have hu : 0 < F x ∨ 0 ≤ F x ∧ 0 < A x := interior_subset hxp
  have hv : 0 < -F x ∨ 0 ≤ -F x ∧ 0 < -A x := interior_subset hxn
  rcases hu with h | ⟨h,h'⟩ <;> rcases hv with k | ⟨k,k'⟩ <;> linarith

private theorem count_charged_cells {ι : Type*} (s : Finset ι) (C : ι → Set ℝ)
    (L R : Set ℝ) (e : ℝ → ℝ) (J : ι → Prop) [DecidablePred J]
    {B r : ℝ} (hB : 0 < B) (hr : 0 < r)
    (hm : ∀ i ∈ s, MeasurableSet (C i)) (hL : MeasurableSet L)
    (hdis : (s : Set ι).PairwiseDisjoint C)
    (hfin : ∀ i ∈ s, volume (C i) ≠ ∞)
    (hint : ∀ i ∈ s, IntegrableOn e (C i)) (he : ∀ x, 0 ≤ e x)
    (hc : ∀ i ∈ s, J i → (∃ x ∈ C i, x ∈ R) ∨
      B ≤ ∫ x in C i, e x ∨ r ≤ volume.real (L ∩ C i)) :
    ∃ q : Finset ℝ, (∀ x ∈ q, x ∈ R ∩ (⋃ i ∈ s, C i)) ∧
      ((s.filter J).card : ℝ) - (∫ x in ⋃ i ∈ s, C i, e x) / B -
        volume.real (L ∩ (⋃ i ∈ s, C i)) / r ≤ q.card := by
  classical
  let P (i : ι) := ∃ x ∈ C i, x ∈ R
  let g := s.filter P
  let f (i : ι) := if h : P i then h.choose else 0
  have hf {i : ι} (hi : P i) : f i ∈ C i ∧ f i ∈ R := by
    simpa [f, hi] using hi.choose_spec
  have hinj : Set.InjOn f (g : Set ι) := by
    intro i hi j hj hij
    obtain ⟨his, hip⟩ := Finset.mem_filter.mp hi
    obtain ⟨hjs, hjp⟩ := Finset.mem_filter.mp hj
    by_contra hne
    exact Set.disjoint_left.mp (hdis his hjs hne) (hf hip).1 (hij ▸ (hf hjp).1)
  have hcard : (g.image f).card = g.card := Finset.card_image_of_injOn hinj
  refine ⟨g.image f, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨his, hip⟩ := Finset.mem_filter.mp hi
    exact ⟨(hf hip).2, mem_iUnion₂.mpr ⟨i, his, (hf hip).1⟩⟩
  let E i := ∫ x in C i, e x
  let V i := volume.real (L ∩ C i)
  have hE : ∀ i, 0 ≤ E i := fun i => integral_nonneg he
  have hV : ∀ i, 0 ≤ V i := fun i => ENNReal.toReal_nonneg
  have h1 (i) (hi : i ∈ s) :
      (if J i then (1 : ℝ) else 0) ≤ (if P i then 1 else 0) + E i / B + V i / r := by
    have h₁ := div_nonneg (hE i) hB.le
    have h₂ := div_nonneg (hV i) hr.le
    by_cases hj : J i
    · simp only [if_pos hj]
      by_cases hp : P i
      · simp only [if_pos hp]
        linarith
      · simp only [if_neg hp, zero_add]
        rcases hc i hi hj with h | h | h
        · exact (hp h).elim
        · have hb : 1 ≤ E i / B := (le_div_iff₀ hB).mpr (by simpa [E] using h)
          linarith
        · have hv : 1 ≤ V i / r := (le_div_iff₀ hr).mpr (by simpa [V] using h)
          linarith
    · simp only [if_neg hj]
      split_ifs <;> linarith
  have ht := Finset.sum_le_sum h1
  have hg : (∑ i ∈ s, if P i then (1 : ℝ) else 0) = g.card := by simp [g]
  have hj : (∑ i ∈ s, if J i then (1 : ℝ) else 0) = (s.filter J).card := by simp
  have hEs : (∫ x in ⋃ i ∈ s, C i, e x) = ∑ i ∈ s, E i := by
    apply integral_biUnion_finset <;> assumption
  have hdis' : (s : Set ι).PairwiseDisjoint (fun i => L ∩ C i) := by
    intro i hi j hj hne
    exact (hdis hi hj hne).mono inter_subset_right inter_subset_right
  have hmeas : ∀ i ∈ s, MeasurableSet (L ∩ C i) := fun i hi => hL.inter (hm i hi)
  have hfinite : ∀ i ∈ s, volume (L ∩ C i) ≠ ∞ := by
    intro i hi
    exact ne_top_of_le_ne_top (hfin i hi) (measure_mono inter_subset_right)
  have hun : (L ∩ ⋃ i ∈ s, C i) = ⋃ i ∈ s, L ∩ C i := by
    ext x
    simp only [mem_inter_iff, mem_iUnion]
    aesop
  have hmeasure : volume (⋃ i ∈ s, L ∩ C i) = ∑ i ∈ s, volume (L ∩ C i) := by
    apply measure_biUnion_finset <;> assumption
  have hVs : volume.real (L ∩ ⋃ i ∈ s, C i) = ∑ i ∈ s, V i := by
    rw [hun]
    change (volume (⋃ i ∈ s, L ∩ C i)).toReal = _
    rw [hmeasure, ENNReal.toReal_sum hfinite]
    rfl
  simp only [Finset.sum_add_distrib, hg, hj, ← Finset.sum_div] at ht
  rw [hcard, hEs, hVs]
  linarith only [ht]

theorem sign_cells_bound {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    {F D A G : ℝ → ℝ}
    (hF : ∀ t, HasDerivAt F (D t) t) (hD : ∀ t, HasDerivAt D (A t) t)
    (hA : ∀ t, HasDerivAt A (G t) t) (hG : Continuous G)
    {B r : ℝ} (hB : 0 < B) (hr : 0 < r) (hw : ∀ i ∈ s, r ≤ b i - a i)
    (hdis : (s : Set ι).PairwiseDisjoint (fun i => Ioo (a i) (b i))) :
    let U := ⋃ i ∈ s, Ioc (a i) (b i)
    ∃ q : Finset ℝ, (∀ x ∈ q, x ∈ {y : ℝ | F y = 0 ∧ D y ≠ 0} ∩ U) ∧
      ((s.filter (fun i => F (a i) * F (b i) < 0)).card : ℝ) -
        (∫ x in U, (G x)^2) / B -
        volume.real ({x : ℝ | 20*(F x)^2 ≤ B*r^5} ∩ U) / r ≤ q.card := by
  classical
  let C (i : ι) := Ioc (a i) (b i)
  let L := {x : ℝ | 20*(F x)^2 ≤ B*r^5}
  have hdis' : (s : Set ι).PairwiseDisjoint C := by
    intro i hi j hj hne
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    change a i < x ∧ x ≤ b i at hxi
    change a j < x ∧ x ≤ b j at hxj
    have hm : max (a i) (a j) < x := max_lt hxi.1 hxj.1
    obtain ⟨y, hy, hyx⟩ := exists_between hm
    have yi : y ∈ Ioo (a i) (b i) := ⟨(le_max_left _ _).trans_lt hy, hyx.trans_le hxi.2⟩
    have yj : y ∈ Ioo (a j) (b j) := ⟨(le_max_right _ _).trans_lt hy, hyx.trans_le hxj.2⟩
    exact Set.disjoint_left.mp (hdis hi hj hne) yi yj
  have hFc : Continuous F := continuous_iff_continuousAt.mpr (fun x => (hF x).continuousAt)
  have hAc : Continuous A := continuous_iff_continuousAt.mpr (fun x => (hA x).continuousAt)
  have hval : Continuous (fun x => 20*(F x)^2) := by fun_prop
  have hL : MeasurableSet L := (isClosed_le hval continuous_const).measurableSet
  have hG₂ : Continuous (fun x => (G x)^2) := by fun_prop
  have hfin (i : ι) : volume (C i) ≠ ∞ := measure_Ioc_lt_top.ne
  apply count_charged_cells s C L {y : ℝ | F y = 0 ∧ D y ≠ 0} (fun x => (G x)^2)
    (fun i => F (a i) * F (b i) < 0) hB hr (fun _ _ => measurableSet_Ioc) hL
    hdis' (fun i _ => hfin i) (fun _ _ => hG₂.integrableOn_Ioc) (fun x => sq_nonneg (G x))
  intro i hi hs
  have hab : a i ≤ b i := by linarith [hw i hi]
  obtain ⟨u, hu, hf, hwit⟩ := sign_cell_witness hF hD hAc hab hs
  by_cases hd : D u = 0
  · have ha : A u = 0 := hwit.resolve_left (fun hn => hn hd)
    by_cases he : B ≤ ∫ x in C i, (G x)^2
    · exact Or.inr (Or.inl he)
    · apply Or.inr
      apply Or.inr
      have hbudget : (∫ x in a i..b i, (G x)^2) ≤ B := by
        rw [intervalIntegral.integral_of_le hab]
        exact (lt_of_not_ge he).le
      obtain ⟨l, hl, hb, hsmall⟩ := cheap_cell_interval hF hD hA hG
        (show u ∈ Icc (a i) (b i) from ⟨hu.1.le, hu.2.le⟩)
        hf hd ha hr (hw i hi) hbudget
      have hinc : Ioc l (l+r) ⊆ L ∩ C i := by
        intro x hx
        exact ⟨hsmall x ⟨hx.1.le, hx.2⟩, hl.trans_lt hx.1, hx.2.trans hb⟩
      calc
        r = volume.real (Ioc l (l+r)) := by
          rw [measureReal_def, Real.volume_Ioc, show l+r-l = r by ring,
            ENNReal.toReal_ofReal hr.le]
        _ ≤ volume.real (L ∩ C i) := measureReal_mono hinc
          (ne_top_of_le_ne_top (hfin i) (measure_mono inter_subset_right))
  · exact Or.inl ⟨u, ⟨hu.1, hu.2.le⟩, hf, hd⟩

end SpoiledCells



end Problem
