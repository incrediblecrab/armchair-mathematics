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

namespace PoissonBand

theorem reflected_pair_lower {β : ℝ} (h₀ : 0 < β) (h₁ : β < 1) :
    (4 : ℝ) / 3 ≤ 1 / (2 - β) + 1 / (1 + β) := by
  have ha : 0 < 2 - β := by linarith
  have hb : 0 < 1 + β := by linarith
  rw [div_add_div _ _ ha.ne' hb.ne']
  apply (div_le_div_iff₀ (by norm_num) (mul_pos ha hb)).2
  nlinarith [sq_nonneg (2 * β - 1)]

theorem completed_endpoint_certificate :
    3 / 196 + 58 / 100 + (259 / 100) / 2 - Real.log Real.pi / 2 < 4 / 3 := by
  have hp : (2 : ℝ)^13 < Real.pi^8 := calc
    _ < (3.14 : ℝ)^8 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) Real.pi_gt_d2.le 8
  have hl := Real.log_lt_log (by positivity) hp
  rw [Real.log_pow, Real.log_pow] at hl
  norm_num at hl
  linarith [Real.log_two_gt_d9]

theorem tsum_le_prefix_tail {f g : ℕ → ℝ} {N : ℕ}
    (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k)
    (ht : ∀ k, f (N + k) ≤ g k - g (k+1)) :
    ∑' k, f k ≤ (∑ k ∈ Finset.range N, f k) + g 0 := by
  apply Real.tsum_le_of_sum_le hf
  intro s
  let m := s.sup id + 1
  have hsub : s ⊆ Finset.range (N + m) := by
    intro k hk
    have h : k ≤ s.sup id := Finset.le_sup (f := id) hk
    apply Finset.mem_range.mpr
    dsimp [m]
    omega
  calc
    _ ≤ ∑ k ∈ Finset.range (N + m), f k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hf k)
    _ = _ := Finset.sum_range_add f N m
    _ ≤ (∑ k ∈ Finset.range N, f k) + ∑ k ∈ Finset.range m, (g k - g (k+1)) :=
      add_le_add le_rfl (Finset.sum_le_sum fun k _ => ht k)
    _ ≤ _ := by
      rw [Finset.sum_range_sub']
      exact add_le_add le_rfl (sub_le_self _ (hg m))

theorem digamma_summand_le {y n : ℝ} (hy : |y| ≤ 13) (hn : 0 < n) :
    y^2 / (n * (n^2 + y^2)) ≤ 169 / (n * (n^2 + 169)) := by
  have hy₂ : y^2 ≤ 169 := by
    have := mul_self_le_mul_self (abs_nonneg y) hy
    nlinarith [sq_abs y]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith only [mul_nonneg (sub_nonneg.mpr hy₂) (pow_nonneg hn.le 3)]

set_option maxHeartbeats 0 in
theorem digamma_endpoint_certificate :
    -(9 / 16 : ℝ) +
      (∑ k ∈ Finset.range 32,
        169 / (((k : ℝ) + 1) * (((k : ℝ) + 1)^2 + 169))) +
      169 / (2 * 32^2) < 259 / 100 := by
  norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 0 in
theorem gamma_lower_certificate : (9 / 16 : ℝ) < Real.eulerMascheroniConstant := by
  have h := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 63
  have hlog : Real.log 64 = 6 * Real.log 2 := by
    calc
      Real.log 64 = Real.log ((2 : ℝ)^6) := by norm_num
      _ = _ := by rw [Real.log_pow]; norm_num
  unfold Real.eulerMascheroniSeq at h
  norm_num [harmonic, Finset.sum_range_succ] at h
  linarith [Real.log_two_lt_d9]

set_option maxHeartbeats 0 in
theorem digamma_series_certificate {y : ℝ} (hy : |y| ≤ 13) :
    -Real.eulerMascheroniConstant +
      ∑' k : ℕ, y^2 / (((k : ℝ) + 1) * (((k : ℝ) + 1)^2 + y^2)) < 259 / 100 := by
  let f (k : ℕ) := y^2 / (((k : ℝ) + 1) * (((k : ℝ) + 1)^2 + y^2))
  let a (k : ℕ) := 169 / (((k : ℝ) + 1) * (((k : ℝ) + 1)^2 + 169))
  let g (k : ℕ) := 169 / (2 * ((k : ℝ) + 32)^2)
  have hfa (k : ℕ) : f k ≤ a k := digamma_summand_le hy (by positivity)
  have ht (k : ℕ) : a (32+k) ≤ g k - g (k+1) := by
    dsimp [a, g]
    push_cast
    field_simp
    rw [← sub_nonneg]
    ring_nf
    positivity
  have hs := tsum_le_prefix_tail (N := 32) (f := f) (g := g)
    (fun k => by dsimp [f]; positivity) (fun k => by dsimp [g]; positivity)
    (fun k => (hfa _).trans (ht k))
  change -Real.eulerMascheroniConstant + ∑' k, f k < _
  calc
    _ ≤ -(9/16 : ℝ) + ((∑ k ∈ Finset.range 32, a k) + g 0) :=
      add_le_add (neg_le_neg gamma_lower_certificate.le)
        (hs.trans (add_le_add (Finset.sum_le_sum fun k _ => hfa k) le_rfl))
    _ < _ := by
      rw [← add_assoc]
      simpa only [a, g, Nat.cast_zero, zero_add] using digamma_endpoint_certificate

theorem log_upper_by_power (n b : ℕ) (hn : 0 < n) :
    (b : ℝ) * Real.log n ≤ (((n ^ b).log2 + 1 : ℕ) : ℝ) * (694 / 1000) := by
  have hn' : n^b < 2^((n^b).log2 + 1) := Nat.lt_log2_self
  have hp : (n : ℝ)^b < (2 : ℝ)^((n^b).log2 + 1) := by exact_mod_cast hn'
  have hl := Real.log_lt_log (pow_pos (Nat.cast_pos.mpr hn) b) hp
  rw [Real.log_pow, Real.log_pow] at hl
  exact hl.le.trans (mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9])
    (Nat.cast_nonneg _))

def mangoldtMajorant (n : ℕ) : ℚ :=
  if IsPrimePow n then
    (((n.minFac ^ 256).log2 + 1 : ℕ) : ℚ) * (694 / 256000) / (n : ℚ)^2
  else 0

set_option maxRecDepth 4096 in
theorem mangoldt_term_le (n : ℕ) :
    ArithmeticFunction.vonMangoldt n / (n : ℝ)^2 ≤ (mangoldtMajorant n : ℝ) := by
  rw [ArithmeticFunction.vonMangoldt_apply]
  by_cases h : IsPrimePow n
  · simp only [mangoldtMajorant, if_pos h, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast,
      Rat.cast_pow, Rat.cast_ofNat]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have hl := log_upper_by_power n.minFac 256 (Nat.minFac_pos _)
    norm_num only [Nat.cast_ofNat] at hl
    linarith only [hl]
  · simp [mangoldtMajorant, h]

def mangoldtPrefix : ℕ → ℚ
  | 0 => 0
  | n+1 => mangoldtPrefix n + mangoldtMajorant (n+1)

theorem mangoldtPrefix_eq (n : ℕ) :
    mangoldtPrefix n = ∑ k ∈ Finset.range n, mangoldtMajorant (k+1) := by
  induction n with
  | zero => simp [mangoldtPrefix]
  | succ n ih => rw [mangoldtPrefix, ih, Finset.sum_range_succ]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mangoldt_rational_certificate :
    (∑ k ∈ Finset.range 1024, mangoldtMajorant (k+1)) +
      (10 * (694 / 1000) + 1) / 1024 < 58 / 100 := by
  rw [← mangoldtPrefix_eq]
  decide +kernel

theorem log_tail_step {x : ℝ} (hx : 1024 ≤ x) :
    Real.log (x+1) / (x+1)^2 ≤
      (Real.log x + 1)/x - (Real.log (x+1) + 1)/(x+1) := by
  have hx₀ : 0 < x := by linarith
  have hx₁ : 0 < x+1 := by linarith
  have hlog : 1 ≤ Real.log x := calc
    (1:ℝ) ≤ 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
    _ = Real.log ((2:ℝ)^2) := by rw [Real.log_pow]; norm_num
    _ ≤ _ := Real.log_le_log (by norm_num) (by linarith)
  have hd : (Real.log (x+1) - Real.log x) * x ≤ 1 := by
    apply (le_div_iff₀ hx₀).mp
    rw [← Real.log_div hx₁.ne' hx₀.ne']
    calc
      _ ≤ _ := Real.log_le_sub_one_of_pos (div_pos hx₁ hx₀)
      _ = _ := by field_simp; ring
  have hd' := mul_le_mul_of_nonneg_right hd (show 0 ≤ x+2 by linarith)
  have hw : Real.log (x+1)*x ≤
      ((Real.log x+1)*(x+1) - x*(Real.log (x+1)+1))*(x+1) := by
    nlinarith only [hd', hlog]
  rw [div_sub_div _ _ hx₀.ne' hx₁.ne']
  apply (div_le_div_iff₀ (by positivity) (mul_pos hx₀ hx₁)).2
  nlinarith only [mul_le_mul_of_nonneg_right hw hx₁.le]

private theorem cast_endpoint (s : Finset ℕ) (a : ℕ → ℚ)
    (h : (∑ k ∈ s, a k) + (10*(694/1000)+1)/1024 < 58/100) :
    (∑ k ∈ s, (a k : ℝ)) + (10*(694/1000)+1)/1024 < 58/100 := by
  have transfer {x y : ℚ} (hlt : x < y) : (x : ℝ) < (y : ℝ) := by exact_mod_cast hlt
  have hsum : ((↑(∑ k ∈ s, a k)) : ℝ) = ∑ k ∈ s, (a k : ℝ) := by
    clear h
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih => simp [Finset.sum_insert hk, ih]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, hsum]
    using transfer h

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem mangoldt_series_certificate :
    (∑' k : ℕ, ArithmeticFunction.vonMangoldt (k+1) / ((k:ℝ)+1)^2) < 58/100 := by
  let f (k : ℕ) := ArithmeticFunction.vonMangoldt (k+1) / ((k:ℝ)+1)^2
  let g (k : ℕ) := (Real.log ((k:ℝ)+1024)+1) / ((k:ℝ)+1024)
  have ht (k : ℕ) : f (1024+k) ≤ g k - g (k+1) := by
    have hv := ArithmeticFunction.vonMangoldt_le_log (n := 1024+k+1)
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
    have hh := log_tail_step (x := (k:ℝ)+1024) (by linarith only [hk])
    dsimp only [f, g]
    push_cast at hv ⊢
    calc
      _ ≤ Real.log ((1024:ℝ)+k+1) / ((1024:ℝ)+k+1)^2 :=
        div_le_div_of_nonneg_right hv (sq_nonneg _)
      _ ≤ _ := by simpa only [add_comm, add_assoc, add_left_comm] using hh
  have hg₀ (k : ℕ) : 0 ≤ g k := by
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
    have hl := Real.log_nonneg (show 1 ≤ (k:ℝ)+1024 by linarith only [hk])
    exact div_nonneg (add_nonneg hl zero_le_one) (by positivity : 0 ≤ (k:ℝ)+1024)
  have hs := tsum_le_prefix_tail (N := 1024) (f := f) (g := g)
    (fun k => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg _)) hg₀ ht
  have hp (k : ℕ) : f k ≤ (mangoldtMajorant (k+1) : ℝ) := by
    simpa only [f, Nat.cast_add, Nat.cast_one] using mangoldt_term_le (k+1)
  have hg : g 0 ≤ (10*(694/1000)+1)/1024 := by
    have hl : Real.log 1024 = 10 * Real.log 2 := by
      calc
        Real.log 1024 = Real.log ((2:ℝ)^10) := by norm_num
        _ = _ := by rw [Real.log_pow]; norm_num
    simp only [g, Nat.cast_zero, zero_add, hl]
    linarith [Real.log_two_lt_d9]
  have hprefix : (∑ k ∈ Finset.range 1024, f k) ≤
      ∑ k ∈ Finset.range 1024, (mangoldtMajorant (k+1) : ℝ) :=
    Finset.sum_le_sum fun k _ => hp k
  exact (hs.trans (add_le_add hprefix hg)).trans_lt
    (cast_endpoint (Finset.range 1024) (fun k => mangoldtMajorant (k+1))
      mangoldt_rational_certificate)

theorem zeta_log_deriv_bound {s : ℂ} (hs : s.re = 2) :
    ‖deriv riemannZeta s / riemannZeta s‖ < 58/100 := by
  let a : ℕ → ℂ := fun n => ↑(ArithmeticFunction.vonMangoldt n)
  have hσ : 1 < s.re := by rw [hs]; norm_num
  have hsum : Summable (LSeries.term a s) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hσ
  have heq : LSeries a s = -deriv riemannZeta s / riemannZeta s :=
    ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hσ
  have hpow (x : ℝ) : x ^ (2 : ℝ) = x ^ (2 : ℕ) := by
    exact Real.rpow_natCast x 2
  have hterm (k : ℕ) : ‖LSeries.term a s (k+1)‖ =
      ArithmeticFunction.vonMangoldt (k+1) / ((k:ℝ)+1)^2 := by
    rw [LSeries.norm_term_eq, if_neg (Nat.succ_ne_zero k), hs, hpow]
    simp [a, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  have hzero : ‖LSeries.term a s 0‖ = 0 := by simp [LSeries.norm_term_eq]
  calc
    ‖deriv riemannZeta s / riemannZeta s‖ = ‖LSeries a s‖ := by
      rw [heq, neg_div, norm_neg]
    _ ≤ ∑' n, ‖LSeries.term a s n‖ := norm_tsum_le_tsum_norm hsum.norm
    _ = ∑' k : ℕ, ArithmeticFunction.vonMangoldt (k+1) / ((k:ℝ)+1)^2 := by
      rw [hsum.norm.tsum_eq_zero_add, hzero, zero_add]
      exact tsum_congr hterm
    _ < _ := mangoldt_series_certificate

theorem band_expression_bound {s : ℂ} (hs : s.re = 2) {t : ℝ}
    (ht : 14 ≤ t) (hT : t ≤ 26) :
    2/(4+t^2) + 1/(1+t^2) + (deriv riemannZeta s / riemannZeta s).re +
      (-Real.eulerMascheroniConstant + ∑' k : ℕ,
        (t/2)^2 / (((k:ℝ)+1) * (((k:ℝ)+1)^2 + (t/2)^2))) / 2 -
      Real.log Real.pi / 2 < 4/3 := by
  have ht₂ : (196 : ℝ) ≤ t^2 := by nlinarith only [sq_nonneg (t-14), ht]
  have hpol : 2/(4+t^2) + 1/(1+t^2) ≤ (3:ℝ)/196 := by
    calc
      _ ≤ 2/(196:ℝ) + 1/196 := add_le_add
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [ht₂]))
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [ht₂]))
      _ = _ := by norm_num
  have hy : |t/2| ≤ 13 := abs_le.mpr ⟨by linarith only [ht], by linarith only [hT]⟩
  have hz := (Complex.re_le_norm (deriv riemannZeta s / riemannZeta s)).trans_lt
    (zeta_log_deriv_bound hs)
  linarith only [hpol, hz, digamma_series_certificate hy, completed_endpoint_certificate]

theorem answer (κ : ℝ) (hκ : κ = 0) : SimpleCriticalLowerDensityAtLeast κ :=
  density_of_nonpos (le_of_eq hκ)

end PoissonBand


#check @answer
#print axioms answer

end Problem
