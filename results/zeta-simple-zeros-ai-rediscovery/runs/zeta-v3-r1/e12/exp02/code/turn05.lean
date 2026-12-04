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

-- from e09/library/l00
namespace GramModThree

def phase2 (k : ℕ) : ℤ := if k % 3 = 1 then 2 else -1

theorem bin_bound (k : ℕ) :
    4 + 4 * phase2 k ≤ 3 * (k : ℤ) + 9 * (if k = 1 then (1 : ℤ) else 0) := by
  unfold phase2
  split_ifs <;> omega

theorem mesh_bound {M : ℕ} (K : Fin M → ℕ) :
    4 * (M : ℤ) + 4 * (∑ j, phase2 (K j)) ≤
      3 * (∑ j, (K j : ℤ)) + 9 * (∑ j, if K j = 1 then (1 : ℤ) else 0) := by
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm (M : ℤ) 4] using
    (Finset.sum_le_sum (s := Finset.univ) (fun (j : Fin M) _ => bin_bound (K j)))

end GramModThree

-- from e10/library/l00
namespace OrderSelector

open Filter Topology MeasureTheory
open scoped ComplexConjugate

noncomputable section

def sharp (g : ℂ → ℂ) (z : ℂ) : ℂ := conj (g (conj z))

def energy {ι : Type*} [Fintype ι] (f : ι → ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ i, f i z * sharp (f i) z

def A (F : ℂ → ℂ) (k : ℕ) : ℂ → ℂ :=
  energy (fun j : Fin (k+1) => iteratedDeriv (j : ℕ) F)

private theorem conj_tends (r : ℝ) :
    Tendsto (starRingEnd ℂ) (𝓝 (r : ℂ)) (𝓝 (r : ℂ)) := by
  simpa only [Complex.conj_ofReal] using Complex.continuous_conj.tendsto (r : ℂ)

theorem analytic_sharp {g : ℂ → ℂ} {r : ℝ} (hg : AnalyticAt ℂ g (r : ℂ)) :
    AnalyticAt ℂ (sharp g) (r : ℂ) := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [(conj_tends r).eventually
    (Complex.analyticAt_iff_eventually_differentiableAt.mp hg)] with z hz
  change DifferentiableAt ℂ g (conj z) at hz
  change DifferentiableAt ℂ (conj ∘ g ∘ conj) z
  have H : DifferentiableAt ℂ (conj ∘ g ∘ conj) (conj (conj z)) := hz.conj_conj
  rwa [show conj (conj z) = z by simp] at H

private theorem analytic_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) {r : ℂ}
    (hf : ∀ i, AnalyticAt ℂ (f i) r) :
    AnalyticAt ℂ (fun z => ∑ i ∈ s, f i z) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact analyticAt_const
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih

theorem energy_order {ι : Type*} [Fintype ι] {r : ℝ} {d : ℕ} (f b : ι → ℂ → ℂ)
    (hb : ∀ i, AnalyticAt ℂ (b i) (r : ℂ))
    (hfactor : ∀ i, f i =ᶠ[𝓝 (r : ℂ)] fun z => (z-r)^d * b i z)
    (hnz : ∃ i, b i r ≠ 0) :
    analyticOrderAt (energy f) (r : ℂ) = ((2*d : ℕ) : ℕ∞) := by
  classical
  have ha : AnalyticAt ℂ (energy b) (r : ℂ) :=
    analytic_sum Finset.univ _ fun i => (hb i).mul (analytic_sharp (hb i))
  obtain ⟨i₀, hi₀⟩ := hnz
  have hp : 0 < ∑ i, ‖b i (r : ℂ)‖^2 :=
    Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i₀, Finset.mem_univ _,
      sq_pos_of_pos (norm_pos_iff.mpr hi₀)⟩
  have hval : energy b (r : ℂ) = ((∑ i, ‖b i (r : ℂ)‖^2 : ℝ) : ℂ) := by
    simp [energy, sharp, Complex.mul_conj, Complex.sq_norm]
  have hu : energy b (r : ℂ) ≠ 0 := by rw [hval]; exact_mod_cast hp.ne'
  have hall : ∀ᶠ z in 𝓝 (r : ℂ), ∀ i, f i z = (z-r)^d * b i z :=
    Filter.eventually_all.mpr hfactor
  have heq : energy f =ᶠ[𝓝 (r : ℂ)] fun z => (z-r)^(2*d) * energy b z := by
    filter_upwards [hall, (conj_tends r).eventually hall] with z hz hw
    unfold energy
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold sharp
    rw [hz i, hw i]
    simp [two_mul, pow_add] <;> ring
  have ht : AnalyticAt ℂ (fun z : ℂ => z-r) (r : ℂ) :=
    analyticAt_id.sub analyticAt_const
  have hf := (((ht.pow (2*d)).mul ha).congr heq.symm)
  apply hf.analyticOrderAt_eq_natCast.mpr
  refine ⟨energy b, ha, hu, ?_⟩
  filter_upwards [heq] with z hz
  exact hz

theorem peel_one {r : ℂ} {g : ℂ → ℂ} (n : ℕ) (hg : AnalyticAt ℂ g r)
    (hu : g r ≠ 0) :
    ∃ b : ℂ → ℂ, AnalyticAt ℂ b r ∧ b r ≠ 0 ∧
      deriv (fun z : ℂ => (z-r)^(n+1)*g z) =ᶠ[𝓝 r] fun z => (z-r)^n*b z := by
  let b := fun z : ℂ => ((n : ℂ)+1)*g z + (z-r)*deriv g z
  have ht : AnalyticAt ℂ (fun z : ℂ => z-r) r := analyticAt_id.sub analyticAt_const
  have hc : AnalyticAt ℂ (fun _ : ℂ => (n : ℂ)+1) r := analyticAt_const
  have hc0 : (n : ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  refine ⟨b, (hc.mul hg).add (ht.mul hg.deriv), ?_, ?_⟩
  · simpa [b] using mul_ne_zero hc0 hu
  · filter_upwards [hg.eventually_analyticAt] with z hz
    have hd : HasDerivAt (fun w : ℂ => w-r) 1 z := by
      simpa using (hasDerivAt_id z).sub_const r
    calc
      _ = _ := ((hd.pow (n+1)).mul hz.differentiableAt.hasDerivAt).deriv
      _ = _ := by simp [b, pow_succ]; ring

private theorem jet_factor {F g : ℂ → ℂ} {r : ℂ} {m : ℕ}
    (hg : AnalyticAt ℂ g r) (hu : g r ≠ 0)
    (hF : F =ᶠ[𝓝 r] fun z => (z-r)^m*g z) (j : ℕ) (hj : j ≤ m) :
    ∃ b : ℂ → ℂ, AnalyticAt ℂ b r ∧ b r ≠ 0 ∧
      iteratedDeriv j F =ᶠ[𝓝 r] fun z => (z-r)^(m-j)*b z := by
  induction j with
  | zero => exact ⟨g, hg, hu, by simpa using hF⟩
  | succ j ih =>
    obtain ⟨b, hb, hb₀, he⟩ := ih (by omega)
    rw [show m-j = (m-(j+1))+1 by omega] at he
    obtain ⟨c, hc, hc₀, he'⟩ := peel_one (m-(j+1)) hb hb₀
    exact ⟨c, hc, hc₀, by rw [iteratedDeriv_succ]; exact he.deriv.trans he'⟩

private theorem jet_analytic {F : ℂ → ℂ} {r : ℂ} (hF : AnalyticAt ℂ F r) (j : ℕ) :
    AnalyticAt ℂ (iteratedDeriv j F) r := by
  induction j with
  | zero => simpa using hF
  | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv

theorem order_A {F : ℂ → ℂ} {r : ℝ} {m : ℕ} (hF : AnalyticAt ℂ F (r : ℂ))
    (hm : analyticOrderAt F (r : ℂ) = (m : ℕ∞)) (k : ℕ) :
    analyticOrderAt (A F k) (r : ℂ) = ((2*(m-k) : ℕ) : ℕ∞) := by
  classical
  obtain ⟨g, hg, hu, hfg⟩ := hF.analyticOrderAt_eq_natCast.mp hm
  simp only [smul_eq_mul] at hfg
  have hw (i : Fin (k+1)) : ∃ b : ℂ → ℂ, AnalyticAt ℂ b (r : ℂ) ∧
      (iteratedDeriv (i : ℕ) F =ᶠ[𝓝 (r : ℂ)] fun z => (z-r)^(m-k)*b z) ∧
      ((i : ℕ) = min k m → b r ≠ 0) := by
    let j : ℕ := i
    have hjk : j ≤ k := Nat.le_of_lt_succ i.isLt
    change ∃ b : ℂ → ℂ, AnalyticAt ℂ b (r : ℂ) ∧
      (iteratedDeriv j F =ᶠ[𝓝 (r : ℂ)] fun z => (z-r)^(m-k)*b z) ∧
      (j = min k m → b r ≠ 0)
    by_cases hjm : j ≤ m
    · obtain ⟨c, hc, hc₀, he⟩ := jet_factor hg hu hfg j hjm
      have ht : AnalyticAt ℂ (fun z : ℂ => z-r) (r : ℂ) :=
        analyticAt_id.sub analyticAt_const
      refine ⟨fun z => (z-r)^(m-j-(m-k))*c z, (ht.pow _).mul hc, ?_, ?_⟩
      · filter_upwards [he] with z hz
        rw [hz, ← mul_assoc, ← pow_add, show m-k+(m-j-(m-k)) = m-j by omega]
      · intro hj
        have hzero : m-j-(m-k) = 0 := by omega
        simpa [hzero] using hc₀
    · refine ⟨iteratedDeriv j F, jet_analytic hF j, ?_, ?_⟩
      · simp [show m-k = 0 by omega]
      · intro hj; exfalso; omega
  choose b hb he hu' using hw
  let i₀ : Fin (k+1) := ⟨min k m, by omega⟩
  exact energy_order _ b hb he ⟨i₀, hu' i₀ rfl⟩

theorem selector {F : ℂ → ℂ} {r : ℝ} {m : ℕ} (hF : AnalyticAt ℂ F (r : ℂ))
    (hm : analyticOrderAt F (r : ℂ) = (m : ℕ∞)) :
    ((analyticOrderAt (A F 0) (r : ℂ)).toNat : ℤ) -
      2*((analyticOrderAt (A F 1) (r : ℂ)).toNat : ℤ) +
      ((analyticOrderAt (A F 2) (r : ℂ)).toNat : ℤ) =
      if m = 1 then 2 else 0 := by
  rw [order_A hF hm 0, order_A hF hm 1, order_A hF hm 2]
  simp only [ENat.toNat_natCast]
  split_ifs <;> omega

end
end OrderSelector

-- from e10/library/l01
namespace SelectorKernel

open Filter Topology MeasureTheory

noncomputable section

def kernel (h x : ℝ) := Real.log (1 + h^2/x^2)

def primitive (h x : ℝ) :=
  x * Real.log (x^2+h^2) - 2*(x*Real.log x) + 2*h*Real.arctan (x/h)

theorem log_split {h x : ℝ} (hh : 0 < h) (hx : x ≠ 0) :
    kernel h x = Real.log (x^2+h^2) - 2*Real.log x := by
  unfold kernel
  rw [show 1+h^2/x^2 = (x^2+h^2)/x^2 by field_simp [hx]]
  rw [Real.log_div (by positivity) (pow_ne_zero 2 hx), Real.log_pow]
  norm_num

theorem primitive_deriv {h x : ℝ} (hh : 0 < h) (hx : x ≠ 0) :
    HasDerivAt (primitive h) (kernel h x) x := by
  have hq : HasDerivAt (fun y : ℝ => y^2+h^2) (2*x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const (h^2)
  have hq0 : x^2+h^2 ≠ 0 := by positivity
  have ha := (Real.hasDerivAt_arctan (x/h)).comp x ((hasDerivAt_id x).div_const h)
  have hd := (((hasDerivAt_id x).mul (hq.log hq0)).sub
    (((hasDerivAt_id x).mul (Real.hasDerivAt_log hx)).const_mul 2)).add
    (ha.const_mul (2*h))
  rw [log_split hh hx]
  convert hd using 1 <;> first | rfl | (dsimp; field_simp [hx, hh.ne', hq0] <;> ring)

theorem kernel_bounds (h x : ℝ) : 0 ≤ kernel h x ∧ kernel h x ≤ h^2/x^2 := by
  unfold kernel
  have hq : 0 ≤ h^2/x^2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
  exact ⟨Real.log_nonneg (by linarith),
    by simpa using Real.log_le_sub_one_of_pos (show 0 < 1+h^2/x^2 by linarith)⟩

theorem continuous_primitive {h : ℝ} (hh : 0 < h) : Continuous (primitive h) := by
  have hc : Continuous (fun x : ℝ => x^2+h^2) :=
    (continuous_id.pow 2).add continuous_const
  have hq : Continuous (fun x : ℝ => Real.log (x^2+h^2)) :=
    hc.log (fun x => (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos hh)).ne')
  exact ((continuous_id.mul hq).sub (continuous_const.mul Real.continuous_mul_log)).add
    (continuous_const.mul (Real.continuous_arctan.comp (continuous_id.div_const h)))

theorem primitive_atTop {h : ℝ} (hh : 0 < h) :
    Tendsto (primitive h) atTop (𝓝 (h*Real.pi)) := by
  have hk : Tendsto (fun x : ℝ => x*kernel h x) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ : ℝ => 0)
      (h := fun x : ℝ => h^2/x) tendsto_const_nhds (tendsto_id.const_div_atTop _)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact mul_nonneg hx.le (kernel_bounds h x).1
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      calc
        _ ≤ x*(h^2/x^2) := mul_le_mul_of_nonneg_left (kernel_bounds h x).2 hx.le
        _ = _ := by field_simp [hx.ne'] <;> ring
  have ha : Tendsto (fun x : ℝ => Real.arctan (x/h)) atTop (𝓝 (Real.pi/2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (tendsto_id.atTop_div_const hh)
  have he : primitive h =ᶠ[atTop] fun x : ℝ => x*kernel h x + 2*h*Real.arctan (x/h) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [primitive, log_split hh hx.ne']
    ring
  have ht : Tendsto (fun x : ℝ => x*kernel h x + 2*h*Real.arctan (x/h)) atTop
      (𝓝 (0+2*h*(Real.pi/2))) := hk.add (ha.const_mul (2*h))
  rw [show 0+2*h*(Real.pi/2) = h*Real.pi by ring] at ht
  exact ht.congr' he.symm

theorem right_tail {h a : ℝ} (hh : 0 < h) (ha : 0 ≤ a) :
    (∫ x in Ioi a, kernel h x) = h*Real.pi - primitive h a := by
  apply integral_Ioi_of_hasDerivAt_of_nonneg (continuous_primitive hh).continuousWithinAt
    (fun x hx => primitive_deriv hh ((ha.trans_lt hx).ne'))
    (fun x _ => (kernel_bounds h x).1) (primitive_atTop hh)

theorem reflected_tail (h a : ℝ) :
    (∫ x in Iic (-a), kernel h x) = ∫ x in Ioi a, kernel h x := by
  rw [integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio,
    ← integral_indicator measurableSet_Ioi]
  calc
    _ = ∫ x : ℝ, (Ioi a).indicator (kernel h) (-x) := by
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : a < -x
      · have hy : x < -a := by linarith
        simp [Set.indicator, hx, hy, kernel]
      · have hy : ¬ x < -a := by linarith
        simp [Set.indicator, hx, hy]
    _ = _ := integral_neg_eq_self _ _

theorem half_integrals {h : ℝ} (hh : 0 < h) :
    (∫ x in Ioi (0 : ℝ), kernel h x) = h*Real.pi ∧
    (∫ x in Iic (0 : ℝ), kernel h x) = h*Real.pi := by
  have hr : (∫ x in Ioi (0 : ℝ), kernel h x) = h*Real.pi := by
    simpa [primitive] using right_tail hh (le_refl (0 : ℝ))
  exact ⟨hr, by simpa using (reflected_tail h 0).trans hr⟩

theorem integrable_kernel {h : ℝ} (hh : 0 < h) : Integrable (kernel h) := by
  have hi {s : Set ℝ} (hs : (∫ x in s, kernel h x) = h*Real.pi) :
      IntegrableOn (kernel h) s := by
    by_contra hn
    rw [integral_undef hn] at hs
    exact (mul_pos hh Real.pi_pos).ne' hs.symm
  obtain ⟨hr, hl⟩ := half_integrals hh
  have H : IntegrableOn (kernel h) (Iic (0 : ℝ) ∪ (Iic (0 : ℝ))ᶜ) :=
    (hi hl).union (by simpa only [compl_Iic] using hi hr)
  simpa using H

theorem scalar_integral {h : ℝ} (hh : 0 < h) :
    (∫ x : ℝ, Real.log (1+h^2/x^2)) = 2*Real.pi*h := by
  obtain ⟨hr, hl⟩ := half_integrals hh
  have H := integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic (integrable_kernel hh)
  rw [compl_Iic, hr, hl] at H
  change (∫ x : ℝ, kernel h x) = _
  linarith

theorem window_mass {a b h : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 < h) :
    (∫ x in Ioc (-b) a, kernel h x) = primitive h a + primitive h b := by
  have H := integral_add_compl (s := Iic a) measurableSet_Iic (integrable_kernel hh)
  rw [compl_Iic, right_tail hh ha] at H
  have H' := H.trans (scalar_integral hh)
  have hs : Ioc (-b) a = Iic a \ Iic (-b) := by
    ext x
    simp [and_comm]
  have hba : Iic (-b) ⊆ Iic a := by
    intro x hx
    exact (show x ≤ -b from hx).trans (show -b ≤ a by linarith)
  rw [hs, setIntegral_diff measurableSet_Iic (integrable_kernel hh).integrableOn hba,
    reflected_tail h b, right_tail hh hb]
  linarith only [H']

end
end SelectorKernel

-- from e10/library/l02
namespace EtaCrossings

open Complex Set Filter Metric MeasureTheory
open scoped Topology

theorem divisor_nat_on_disk {f : ℂ → ℂ} {c z : ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hcR : c ∈ closedBall c R)
    (hc : f c ≠ 0) (hz : z ∈ closedBall c R) :
    ∃ k : ℕ, MeromorphicOn.divisor f (closedBall c R) z = (k : ℤ) ∧
      (f z = 0 → 1 ≤ k) := by
  have hnt : analyticOrderAt f z ≠ ⊤ := by
    intro ht
    exact hc (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_closedBall hz (analyticOrderAt_eq_top.mp ht) hcR)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ENat) = analyticOrderAt f z :=
    WithTop.ne_top_iff_exists.mp hnt
  refine ⟨k, ?_, ?_⟩
  · rw [hf.meromorphicOn.divisor_apply hz, (hf z hz).meromorphicOrderAt_eq, ← hk]
    rfl
  · intro hzero
    by_contra! hbad
    have hk0 : k = 0 := by omega
    have ha0 : analyticOrderAt f z = 0 := by simp [← hk, hk0]
    exact (analyticOrderAt_eq_zero.mp ha0).elim (fun h => h (hf z hz)) (fun h => h hzero)

theorem disk_crossing_bound {f : ℂ → ℂ} {c : ℂ} (t : ℝ)
    (hf : AnalyticOnNhd ℂ f (closedBall c (7 / 4)))
    (hcenter : 1 / 4 ≤ ‖f c‖)
    (houter : ∀ z ∈ sphere c (7 / 4), ‖f z‖ ≤ 4 * (|t| + 4))
    (S : Finset ℂ) (hS : ∀ z ∈ S, z ∈ closedBall c (3 / 2) ∧ f z = 0) :
    (S.card : ℝ) * Real.log (7 / 6) ≤ Real.log (16 * (|t| + 4)) := by
  classical
  let R : ℝ := 7 / 4
  let M : ℝ := 4 * (|t| + 4)
  have hR : 0 ≤ R := by norm_num [R]
  have ha := abs_of_nonneg hR
  have hM : 1 ≤ M := by dsimp [M]; linarith [abs_nonneg t]
  have hc : f c ≠ 0 := by
    intro he
    rw [he, norm_zero] at hcenter
    norm_num at hcenter
  have hcR : c ∈ closedBall c R := mem_closedBall_self hR
  let D := MeromorphicOn.divisor f (closedBall c R)
  let w := fun z : ℂ => (D z : ℝ) * Real.log (R * ‖c - z‖⁻¹)
  have hfin := D.finiteSupport (isCompact_closedBall c R)
  let F := hfin.toFinset
  have hF (z : ℂ) : z ∈ F ↔ D z ≠ 0 := hfin.mem_toFinset
  have hb (z : ℂ) (hz : z ∈ F) : z ∈ closedBall c R :=
    D.supportWithinDomain ((hF z).mp hz)
  have hd {z : ℂ} {a : ℝ} (hz : z ∈ closedBall c a) : ‖c - z‖ ≤ a := by
    rw [← dist_eq_norm, dist_comm]
    exact hz
  have hratio {z : ℂ} (hz : z ≠ c) {L : ℝ} (h : L * ‖c-z‖ ≤ R) :
      L ≤ R * ‖c-z‖⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hz.symm))).mpr h
  have hposz (z : ℂ) (hz : z ∈ S) : 1 ≤ D z := by
    obtain ⟨hzi, hz0⟩ := hS z hz
    have hzR : z ∈ closedBall c R :=
      closedBall_subset_closedBall (by norm_num [R] : (3 / 2 : ℝ) ≤ R) hzi
    obtain ⟨k, hk, hpos⟩ := divisor_nat_on_disk hf hcR hc hzR
    change (1 : ℤ) ≤ MeromorphicOn.divisor f (closedBall c R) z
    rw [hk]
    exact_mod_cast hpos hz0
  have hsub : S ⊆ F := by
    intro z hz
    exact (hF z).mpr (by have := hposz z hz; omega)
  have hlow (z : ℂ) (hz : z ∈ S) : Real.log (7/6) ≤ w z := by
    obtain ⟨hzi, hz0⟩ := hS z hz
    have hne : z ≠ c := fun he => hc (he ▸ hz0)
    have hr : 7/6 ≤ R * ‖c-z‖⁻¹ := hratio hne (by dsimp [R]; linarith [hd hzi])
    have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 7/6) hr
    have h1 : (1 : ℝ) ≤ (D z : ℝ) := by exact_mod_cast hposz z hz
    exact hl.trans (le_mul_of_one_le_left
      ((Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 7/6)).trans hl) h1)
  have hnon (z : ℂ) (hz : z ∈ F) : 0 ≤ w z := by
    by_cases he : z = c
    · simp [w, he]
    obtain ⟨k, hk, _⟩ := divisor_nat_on_disk hf hcR hc (hb z hz)
    have hD : 0 ≤ D z := by change 0 ≤ MeromorphicOn.divisor _ _ _; rw [hk]; positivity
    exact mul_nonneg (by exact_mod_cast hD)
      (Real.log_nonneg (hratio he (by simpa using hd (hb z hz))))
  have hcount : (S.card : ℝ) * Real.log (7/6) ≤ ∑ᶠ z, w z := by
    rw [finsum_eq_sum_of_support_subset w (s := F) (by
      intro z hz
      apply (hF z).mpr
      intro he
      exact hz (by simp [w, he]))]
    calc
      _ = ∑ z ∈ S, Real.log (7/6) := by simp [nsmul_eq_mul]
      _ ≤ ∑ z ∈ S, w z := Finset.sum_le_sum hlow
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z hz _ => hnon z hz)
  have hf' : AnalyticOnNhd ℂ f (closedBall c |R|) := by rwa [ha]
  have hj := hf'.circleAverage_log_norm (R := R) hc
  rw [ha] at hj
  change Real.circleAverage (fun z => Real.log ‖f z‖) c R =
    (∑ᶠ z, w z) + Real.log ‖f c‖ at hj
  have hi : CircleIntegrable (fun z => Real.log ‖f z‖) c R := by
    apply MeromorphicOn.circleIntegrable_log_norm
    rw [ha]
    intro z hz
    exact hf.meromorphicOn z (mem_sphere.mp hz).le
  have hu : Real.circleAverage (fun z => Real.log ‖f z‖) c R ≤ Real.log M := by
    rw [← Real.circleAverage_const (Real.log M) c R]
    apply Real.circleAverage_mono hi (ContinuousOn.circleIntegrable hR continuousOn_const)
    intro z hz
    rw [ha] at hz
    by_cases he : f z = 0
    · simpa [he] using Real.log_nonneg hM
    · exact Real.log_le_log (norm_pos_iff.mpr he) (houter z hz)
  rw [hj] at hu
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 4) hcenter
  calc
    _ ≤ Real.log M - Real.log (1/4) := by linarith
    _ = _ := by
      rw [← Real.log_div (by linarith : M ≠ 0) (by norm_num)]
      congr 1
      dsimp [M]
      ring

theorem paired_term_bound {s : ℂ} (hs : 0 < s.re) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    ‖(a : ℂ) ^ (-s) - (b : ℂ) ^ (-s)‖ ≤
      ‖s‖ / s.re * (a ^ (-s.re) - b ^ (-s.re)) := by
  have hxpos (x : ℝ) (hx : x ∈ uIcc a b) : 0 < x := by
    rw [uIcc_of_le hab] at hx
    exact ha.trans_le hx.1
  have hns : -s ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith
  have hns' : -s - 1 ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith
  let g := fun x : ℝ => -s * (x : ℂ) ^ (-s - 1)
  have hcont : ContinuousOn g (uIcc a b) := by
    intro x hx
    exact (continuousAt_const.mul
      (hasDerivAt_ofReal_cpow_const (hxpos x hx).ne' hns').continuousAt).continuousWithinAt
  have dC (x : ℝ) (hx : x ∈ uIcc a b) :
      HasDerivAt (fun y : ℝ => (y : ℂ) ^ (-s)) (g x) x :=
    hasDerivAt_ofReal_cpow_const (hxpos x hx).ne' hns
  have dR (x : ℝ) (hx : x ∈ uIcc a b) :
      HasDerivAt (fun y : ℝ => -(‖s‖ / s.re) * y ^ (-s.re)) ‖g x‖ x := by
    have hn : ‖g x‖ = ‖s‖ * x ^ (-s.re - 1) := by
      simp only [g, norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos (hxpos x hx),
        Complex.sub_re, Complex.neg_re, Complex.one_re]
    rw [hn]
    have hp : HasDerivAt (fun y : ℝ => y ^ (-s.re)) ((-s.re) * x ^ (-s.re - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl (hxpos x hx).ne')
    convert hp.const_mul (-(‖s‖ / s.re)) using 1 <;> field_simp [hs.ne'] <;> ring
  have hC := intervalIntegral.integral_eq_sub_of_hasDerivAt dC hcont.intervalIntegrable
  have hR := intervalIntegral.integral_eq_sub_of_hasDerivAt dR hcont.norm.intervalIntegrable
  calc
    ‖(a : ℂ) ^ (-s) - (b : ℂ) ^ (-s)‖ = ‖(b : ℂ) ^ (-s) - (a : ℂ) ^ (-s)‖ :=
      norm_sub_rev _ _
    _ = ‖∫ x in a..b, g x‖ := by rw [hC]
    _ ≤ ∫ x in a..b, ‖g x‖ := intervalIntegral.norm_integral_le_integral_norm hab
    _ = _ := by rw [hR]; ring

theorem paired_partial_bound {s : ℂ} (hs : 0 < s.re) (N : ℕ) :
    (∑ j ∈ Finset.range N,
      ‖((2 * (j : ℝ) + 1 : ℝ) : ℂ) ^ (-s) - ((2 * (j : ℝ) + 2 : ℝ) : ℂ) ^ (-s)‖) ≤
      ‖s‖ / s.re * (1 - (2 * (N : ℝ) + 1) ^ (-s.re)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ,
      show 2 * ((n : ℝ) + 1) + 1 = 2 * (n : ℝ) + 3 by ring]
    have hterm := paired_term_bound hs (a := 2 * (n : ℝ) + 1) (b := 2 * (n : ℝ) + 2)
      (by positivity) (by linarith)
    have htail : (2 * (n : ℝ) + 3) ^ (-s.re) ≤ (2 * (n : ℝ) + 2) ^ (-s.re) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (neg_nonpos.mpr hs.le)
    have hm := mul_le_mul_of_nonneg_left htail (div_nonneg (norm_nonneg s) hs.le)
    nlinarith only [ih, hterm, hm]

end EtaCrossings

-- from e11/library/l00
namespace DerivativePencil

open Polynomial

private theorem not_both_zero {U V : ℝ[X]} (h : IsCoprime U V) (r : ℝ) :
    ¬ (U.eval r = 0 ∧ V.eval r = 0) := by
  rintro ⟨hU, hV⟩
  obtain ⟨A, B, hAB⟩ := h
  have he := congrArg (Polynomial.eval r) hAB
  simp [hU, hV] at he

theorem reduced_pencil_ne_zero {U V : ℝ[X]} (h : IsCoprime U V)
    {c : ℝ} (hc : 0 < c) (r : ℝ) :
    Complex.ofReal (U.eval r) -
      Complex.ofReal c * Complex.I * Complex.ofReal (V.eval r) ≠ 0 := by
  intro hz
  have hU : U.eval r = 0 := by
    simpa [Complex.mul_re, Complex.mul_im] using congrArg Complex.re hz
  have hV : c * V.eval r = 0 := by
    simpa [Complex.mul_re, Complex.mul_im] using congrArg Complex.im hz
  exact not_both_zero h r ⟨hU, (mul_eq_zero.mp hV).resolve_left hc.ne'⟩

private theorem residual_at_root {A U V : ℝ[X]} {r : ℝ} (m : ℕ)
    (hA : A.eval r ≠ 0) (hcop : IsCoprime U V)
    (h : (C ((m : ℝ) + 1) * A + (X - C r) * A.derivative) * U =
      (X - C r) * A * V) :
    U.eval r = 0 ∧ V.eval r = ((m : ℝ) + 1) * U.derivative.eval r ∧
      U.derivative.eval r ≠ 0 := by
  let B : ℝ[X] := C ((m : ℝ) + 1) * A + (X - C r) * A.derivative
  change B * U = (X - C r) * A * V at h
  have hB : B.eval r = ((m : ℝ) + 1) * A.eval r := by simp [B]
  have hB₀ : B.eval r ≠ 0 := by
    rw [hB]
    exact mul_ne_zero (by positivity) hA
  have he : B.eval r * U.eval r = 0 := by
    simpa using congrArg (Polynomial.eval r) h
  have hU := (mul_eq_zero.mp he).resolve_left hB₀
  have hd := congrArg (fun p : ℝ[X] => p.derivative.eval r) h
  have he' : A.eval r * (((m : ℝ) + 1) * U.derivative.eval r) =
      A.eval r * V.eval r := by
    simpa [derivative_mul, hU, hB, mul_assoc, mul_left_comm, mul_comm] using hd
  have hV := (mul_left_cancel₀ hA he').symm
  refine ⟨hU, hV, ?_⟩
  intro hz
  exact not_both_zero hcop r ⟨hU, by simpa [hz] using hV⟩

theorem reduced_values {P A D U V : ℝ[X]} {r : ℝ} (m : ℕ)
    (hfac : P = (X - C r) ^ (m + 1) * A) (hA : A.eval r ≠ 0)
    (hU : P = D * U) (hV : P.derivative = D * V) (hcop : IsCoprime U V) :
    U.eval r = 0 ∧ V.eval r = ((m : ℝ) + 1) * U.derivative.eval r ∧
      U.derivative.eval r ≠ 0 := by
  have hd : P.derivative = (X - C r) ^ m *
      (C ((m : ℝ) + 1) * A + (X - C r) * A.derivative) := by
    rw [hfac, derivative_mul, derivative_pow]
    simp [pow_succ] <;> ring
  have hcross : P.derivative * U = P * V := by
    calc
      P.derivative * U = (D * V) * U := congrArg (· * U) hV
      _ = (D * U) * V := by ring
      _ = P * V := congrArg (· * V) hU.symm
  apply residual_at_root m hA hcop
  apply mul_left_cancel₀ (pow_ne_zero m (Polynomial.X_sub_C_ne_zero r))
  calc
    _ = P.derivative * U := by rw [hd]; ring
    _ = P * V := hcross
    _ = _ := by rw [hfac, pow_succ]; ring

end DerivativePencil

namespace DisplacedPoints

open Filter Topology Complex Set Metric

noncomputable section

abbrev value (t : ℝ) : ℂ := ((t^3 : ℝ) : ℂ) * I

theorem exists_nonvanishing_cone (r : ℝ) (m : ℕ) {g : ℂ → ℂ}
    (hg : ContinuousAt g (r : ℂ)) (ha : (g r).re ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ z : ℂ, ‖z - r‖ < d →
      |z.im| < d * |z.re - r| → ((z - r)^m * g z).re ≠ 0 := by
  let p₀ : ℂ × ℝ := ((r : ℂ), 0)
  let f : ℂ × ℝ → ℝ := fun p => ((1 + (p.2 : ℂ) * I)^m * g p.1).re
  have hlin : Continuous (fun p : ℂ × ℝ => 1 + (p.2 : ℂ) * I) := by fun_prop
  have hg₁ : ContinuousAt (fun p : ℂ × ℝ => g p.1) p₀ :=
    (show ContinuousAt g p₀.1 from hg).comp
      (show ContinuousAt (Prod.fst : ℂ × ℝ → ℂ) p₀ from continuousAt_fst)
  have hc : ContinuousAt f p₀ :=
    Complex.continuous_re.continuousAt.comp ((hlin.continuousAt.pow m).mul hg₁)
  have hf : f p₀ ≠ 0 := by simpa [f, p₀] using ha
  have hev : ∀ᶠ p in 𝓝 p₀, f p ≠ 0 := hc.eventually_ne hf
  obtain ⟨d, hd, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨d, hd, ?_⟩
  intro z hz hthin
  have hx : z.re - r ≠ 0 := by
    intro he
    rw [he, abs_zero, mul_zero] at hthin
    exact (abs_nonneg _).not_gt hthin
  have hs : |z.im / (z.re - r)| < d := by
    rwa [abs_div, div_lt_iff₀ (abs_pos.mpr hx)]
  have hw : f (z, z.im / (z.re - r)) ≠ 0 := by
    apply hball
    change max (dist z (r : ℂ)) (dist (z.im / (z.re - r)) 0) < d
    exact max_lt (by rwa [dist_eq_norm]) (by rwa [Real.dist_eq, sub_zero])
  have hfac : z - (r : ℂ) = ((z.re - r : ℝ) : ℂ) *
      (1 + ((z.im / (z.re - r) : ℝ) : ℂ) * I) := by
    apply Complex.ext <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
        zero_mul, mul_zero, mul_one, sub_zero, zero_add, add_zero] <;> field_simp [hx]
  have heval : ((z - r)^m * g z).re =
      (z.re - r)^m * f (z, z.im / (z.re - r)) := by
    rw [hfac, mul_pow, mul_assoc, ← Complex.ofReal_pow]
    simp only [f, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [heval]
  exact mul_ne_zero (pow_ne_zero _ hx) hw

theorem multiple_root_bound (r : ℝ) {m : ℕ} (hm : 2 ≤ m) {g : ℂ → ℂ}
    (hg : ContinuousAt g (r : ℂ)) (ha : (g r).re ≠ 0) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ (z : ℂ) (η : ℝ), ‖z-r‖ < R →
      (z-r)^m * g z = (η : ℂ)*I → |η| ≤ C * |z.im|^2 := by
  obtain ⟨d, hd, hcone⟩ := exists_nonvanishing_cone r m hg ha
  have hloc : ∀ᶠ z in 𝓝 (r : ℂ), ‖g z‖ < ‖g r‖ + 1 :=
    hg.norm.eventually (Iio_mem_nhds (by linarith : ‖g r‖ < ‖g r‖ + 1))
  obtain ⟨b, hb, hball⟩ := Metric.eventually_nhds_iff.mp hloc
  refine ⟨min d (min b 1), (1/d+1)^2 * (‖g r‖+1),
    lt_min hd (lt_min hb zero_lt_one), by positivity, ?_⟩
  intro z η hz he
  obtain ⟨hzd, hzb, hz₁⟩ := (show ‖z-(r:ℂ)‖ < d ∧ ‖z-(r:ℂ)‖ < b ∧
      ‖z-(r:ℂ)‖ < 1 by simpa only [lt_min_iff] using hz)
  have hgB : ‖g z‖ < ‖g r‖+1 := hball (by rwa [dist_eq_norm])
  have hzero : ((z-r)^m * g z).re = 0 := by rw [he]; simp
  have hy : d * |z.re-r| ≤ |z.im| :=
    le_of_not_gt (fun ht => hcone z hzd ht hzero)
  have hx : |z.re-r| ≤ |z.im| / d := (le_div_iff₀ hd).mpr (by rwa [mul_comm])
  have htri (w : ℂ) : ‖w‖ ≤ |w.re| + |w.im| := calc
    ‖w‖ = ‖(w.re : ℂ) + (w.im : ℂ) * I‖ := congrArg norm (Complex.re_add_im w).symm
    _ ≤ ‖(w.re : ℂ)‖ + ‖(w.im : ℂ) * I‖ := norm_add_le _ _
    _ = _ := by simp [Real.norm_eq_abs]
  have hnorm : ‖z-(r:ℂ)‖ ≤ (1/d+1)*|z.im| := calc
    _ ≤ |z.re-r| + |z.im| := by
      simpa only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
        sub_zero] using htri (z - (r : ℂ))
    _ ≤ |z.im| / d + |z.im| := add_le_add hx le_rfl
    _ = _ := by ring
  have hp : ‖z-(r:ℂ)‖^m ≤ ‖z-(r:ℂ)‖^2 :=
    pow_le_pow_of_le_one (norm_nonneg _) hz₁.le hm
  have hsq : ‖z-(r:ℂ)‖^2 ≤ ((1/d+1)*|z.im|)^2 := by gcongr
  calc
    |η| = ‖z-(r:ℂ)‖^m * ‖g z‖ := by
      simpa [norm_mul, norm_pow, Real.norm_eq_abs] using (congrArg norm he).symm
    _ ≤ ((1/d+1)*|z.im|)^2 * (‖g r‖+1) :=
      mul_le_mul (hp.trans hsq) hgB.le (norm_nonneg _) (sq_nonneg _)
    _ = _ := by ring

theorem multiple_root_exclusion (r : ℝ) {m : ℕ} (hm : 2 ≤ m) {g : ℂ → ℂ}
    (hg : ContinuousAt g (r : ℂ)) (ha : (g r).re ≠ 0) :
    ∃ R δ : ℝ, 0 < R ∧ 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ → ∀ z : ℂ,
      ‖z-r‖ < R → |z.im| ≤ t^2 → (z-r)^m * g z ≠ value t := by
  obtain ⟨R, C, hR, hC, H⟩ := multiple_root_bound r hm hg ha
  refine ⟨R, 1/C, hR, by positivity, ?_⟩
  intro t ht hδ z hz hthin he
  have hbound := H z (t^3) hz he
  rw [abs_of_pos (pow_pos ht 3)] at hbound
  have hs : |z.im|^2 ≤ (t^2)^2 := by gcongr
  have hh := hbound.trans (mul_le_mul_of_nonneg_left hs hC.le)
  have hc : t*C < 1 := (lt_div_iff₀ hC).mp hδ
  nlinarith only [mul_lt_mul_of_pos_right hc (pow_pos ht 3), hh]

theorem simple_root_lift (r : ℝ) {F g : ℂ → ℂ} {a : ℂ}
    (hd : HasStrictDerivAt F a (r : ℂ)) (ha : a ≠ 0)
    (hg : ContinuousAt g (r : ℂ)) (hu : g r ≠ 0)
    (hfac : ∀ᶠ z in 𝓝 (r : ℂ), F z = (z-r)*g z) :
    ∃ R > 0, ∀ U ∈ 𝓝 (r : ℂ), ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ →
      ∃ z ∈ U, |z.im| < t^2 ∧ F z = value t ∧
        ∀ w : ℂ, ‖w-r‖ < R → F w = value t → w = z := by
  let G := HasStrictDerivAt.localInverse F a (r : ℂ) hd ha
  have hl : ∀ᶠ z in 𝓝 (r : ℂ), G (F z) = z := hd.eventually_left_inverse ha
  have hzero : F (r : ℂ) = 0 := by simpa using hfac.self_of_nhds
  have hG0 : G (F r) = (r : ℂ) := hl.self_of_nhds
  have hGc : Tendsto G (𝓝 (F r)) (𝓝 (G (F r))) :=
    (hd.to_localInverse ha).hasDerivAt.continuousAt
  rw [hG0, hzero] at hGc
  have hr : ∀ᶠ w in 𝓝 (F r), F (G w) = w := hd.eventually_right_inverse ha
  rw [hzero] at hr
  obtain ⟨R, hR, hleft⟩ := Metric.eventually_nhds_iff.mp hl
  refine ⟨R, hR, ?_⟩
  intro U hU
  have hvC : Continuous value := by unfold value; fun_prop
  have hv : Tendsto value (𝓝 0) (𝓝 0) := by simpa [value] using hvC.tendsto 0
  have hvG : Tendsto (fun t => G (value t)) (𝓝 (0 : ℝ)) (𝓝 (r : ℂ)) := hGc.comp hv
  have hpos := norm_pos_iff.mpr hu
  have hlow : ∀ᶠ z in 𝓝 (r : ℂ), ‖g r‖/2 < ‖g z‖ :=
    hg.norm.eventually (Ioi_mem_nhds (by linarith : ‖g r‖/2 < ‖g r‖))
  have hev : ∀ᶠ t : ℝ in 𝓝 0, F (G (value t)) = value t ∧ G (value t) ∈ U ∧
      F (G (value t)) = (G (value t)-r)*g (G (value t)) ∧ ‖g r‖/2 < ‖g (G (value t))‖ :=
    (hv.eventually hr).and ((hvG.eventually hU).and
      ((hvG.eventually hfac).and (hvG.eventually hlow)))
  obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨min e (‖g r‖/2), lt_min he (half_pos hpos), ?_⟩
  intro t ht htδ
  obtain ⟨hte, htg⟩ := lt_min_iff.mp htδ
  obtain ⟨hvz, hzU, hzf, hzlow⟩ := hball
    (show dist t 0 < e by simpa [Real.dist_eq, abs_of_pos ht] using hte)
  let z := G (value t)
  have hnorm : ‖z-(r:ℂ)‖ * ‖g z‖ = t^3 := by
    simpa [value, z, norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos ht] using
      congrArg norm (hzf.symm.trans hvz)
  have hlt : ‖z-(r:ℂ)‖ < t^2 := by
    by_contra! hle
    have H := mul_le_mul_of_nonneg_right hle (norm_nonneg (g z))
    have hg' : t < ‖g z‖ := htg.trans hzlow
    nlinarith only [hnorm, H, mul_lt_mul_of_pos_left hg' (sq_pos_of_pos ht)]
  have him : |z.im| ≤ ‖z-(r:ℂ)‖ := by
    simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using
      Complex.abs_im_le_norm (z-(r:ℂ))
  refine ⟨z, hzU, him.trans_lt hlt, hvz, ?_⟩
  intro w hw heq
  have H := hleft (show dist w (r:ℂ) < R by rwa [dist_eq_norm])
  simpa only [heq] using H.symm

theorem compact_exclusion {F : ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K)
    (hF : ContinuousOn F K) (hn : ∀ z ∈ K, z.im = 0 → F z ≠ 0) :
    ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ → ∀ z ∈ K, |z.im| ≤ t^2 → F z ≠ value t := by
  by_cases hem : K.Nonempty
  · let f : ℂ → ℝ := fun z => |z.im| + ‖F z‖
    have hf : ContinuousOn f K := Complex.continuous_im.abs.continuousOn.add hF.norm
    obtain ⟨c, hc, hmin⟩ := hK.exists_isMinOn hem hf
    have hpos : 0 < f c := by
      by_cases hi : c.im = 0
      · simpa [f, hi] using norm_pos_iff.mpr (hn c hc hi)
      · exact add_pos_of_pos_of_nonneg (abs_pos.mpr hi) (norm_nonneg _)
    refine ⟨min 1 (f c / 2), lt_min zero_lt_one (half_pos hpos), ?_⟩
    intro t ht htδ z hz hthin heq
    obtain ⟨ht1, htc⟩ := lt_min_iff.mp htδ
    have hm : f c ≤ f z := hmin hz
    have hnorm : ‖F z‖ = t^3 := by simp [heq, value, norm_pow, Real.norm_eq_abs, abs_of_pos ht]
    have hub : f z ≤ t^2+t^3 := add_le_add hthin hnorm.le
    nlinarith only [hm, hub, htc, mul_nonneg ht.le (sub_nonneg.mpr ht1.le),
      mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht1.le)]
  · exact ⟨1, zero_lt_one, fun _ _ _ z hz => (hem ⟨z, hz⟩).elim⟩

private theorem eventually_small {d : ℝ} {Q : ℝ → Prop} (hd : 0 < d)
    (h : ∀ t, 0 < t → t < d → Q t) : ∀ᶠ t in 𝓝[>] (0 : ℝ), Q t := by
  have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), t < d := Iio_mem_nhds hd
  filter_upwards [hp, he.filter_mono nhdsWithin_le_nhds] with t ht htd
  exact h t ht htd

def bandFiber (F : ℂ → ℂ) (K : Set ℂ) (t : ℝ) : Set ℂ :=
  {z | z ∈ K ∧ |z.im| ≤ t^2 ∧ F z = value t}

theorem fixed_band_of_local_counts {ι : Type*} [Finite ι] {F : ℂ → ℂ} {K : Set ℂ}
    (hK : IsCompact K) (hF : ContinuousOn F K) (c : ι → ℂ) (hinj : Function.Injective c)
    (hc : ∀ i, c i ∈ interior K)
    (hcover : ∀ z ∈ K, z.im = 0 → F z = 0 → ∃ i, c i = z) (P : ι → Prop)
    (hreg : ∀ i, P i → ∀ᶠ z in 𝓝 (c i), deriv F z ≠ 0)
    (hs : ∀ i, P i → ∃ R > 0, ∀ U ∈ 𝓝 (c i), ∃ δ > 0,
      ∀ t : ℝ, 0 < t → t < δ → ∃ z ∈ U, |z.im| < t^2 ∧ F z = value t ∧
        ∀ w : ℂ, ‖w-c i‖ < R → F w = value t → w = z)
    (hm : ∀ i, ¬ P i → ∃ R δ : ℝ, 0 < R ∧ 0 < δ ∧
      ∀ t : ℝ, 0 < t → t < δ → ∀ z : ℂ, ‖z-c i‖ < R → |z.im| ≤ t^2 → F z ≠ value t) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (bandFiber F K t).ncard = Nat.card {i // P i} ∧
      ∀ z ∈ bandFiber F K t, z ∈ interior K ∧ |z.im| < t^2 ∧ deriv F z ≠ 0 := by
  classical
  let cell (i : ι) : Set ℂ := {z | ∀ j, i ≠ j → dist z (c i) < dist z (c j)}
  have hcell (i : ι) : cell i ∈ 𝓝 (c i) := by
    change ∀ᶠ z in 𝓝 (c i), ∀ j, i ≠ j → dist z (c i) < dist z (c j)
    apply Filter.eventually_all.mpr
    intro j
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ h => (h hij).elim
    · have hlt : ∀ᶠ z in 𝓝 (c i), dist z (c i) < dist z (c j) :=
        (isOpen_lt (continuous_id.dist continuous_const)
          (continuous_id.dist continuous_const)).mem_nhds (by
            simpa using dist_pos.mpr (hinj.ne hij))
      exact hlt.mono fun _ h _ => h
  have radius (i : ι) (R : ℝ) (hR : 0 < R) :
      ∃ e > 0, ball (c i) e ⊆ cell i ∩ ball (c i) R :=
    Metric.mem_nhds_iff.mp (inter_mem (hcell i) (ball_mem_nhds _ hR))
  let L (i : ι) (V : Set ℂ) (t : ℝ) : Prop :=
    (P i → ∃ z ∈ V, z ∈ interior K ∧ |z.im| < t^2 ∧ F z = value t ∧
      deriv F z ≠ 0 ∧ ∀ w ∈ V, F w = value t → w = z) ∧
    (¬ P i → ∀ w ∈ V, |w.im| ≤ t^2 → F w ≠ value t)
  have chart (i : ι) : ∃ V : Set ℂ, IsOpen V ∧ c i ∈ V ∧ V ⊆ cell i ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), L i V t := by
    by_cases hi : P i
    · obtain ⟨R, hR, H⟩ := hs i hi
      obtain ⟨e, he, hsub⟩ := radius i R hR
      let V := ball (c i) e
      refine ⟨V, isOpen_ball, mem_ball_self he, fun z hz => (hsub hz).1, ?_⟩
      have hU : V ∩ (interior K ∩ {z | deriv F z ≠ 0}) ∈ 𝓝 (c i) :=
        inter_mem (ball_mem_nhds _ he) (inter_mem (isOpen_interior.mem_nhds (hc i)) (hreg i hi))
      obtain ⟨d, hd, H'⟩ := H _ hU
      apply eventually_small hd
      intro t ht htd
      obtain ⟨z, hz, hthin, hv, huniq⟩ := H' t ht htd
      refine ⟨fun _ => ⟨z, hz.1, hz.2.1, hthin, hv, hz.2.2, ?_⟩, fun h => (h hi).elim⟩
      intro w hw heq
      exact huniq w (by simpa only [Metric.mem_ball, dist_eq_norm] using (hsub hw).2) heq
    · obtain ⟨R, d, hR, hd, H⟩ := hm i hi
      obtain ⟨e, he, hsub⟩ := radius i R hR
      refine ⟨ball (c i) e, isOpen_ball, mem_ball_self he, fun z hz => (hsub hz).1, ?_⟩
      apply eventually_small hd
      intro t ht htd
      refine ⟨fun h => (hi h).elim, ?_⟩
      intro _ z hz hthin
      exact H t ht htd z (by simpa only [Metric.mem_ball, dist_eq_norm] using (hsub hz).2) hthin
  choose U hopen hcen hsub hlocal using chart
  let K' := K \ ⋃ i, U i
  have hcpt : IsCompact K' := hK.inter_right (isOpen_iUnion hopen).isClosed_compl
  have hnon : ∀ z ∈ K', z.im = 0 → F z ≠ 0 := by
    intro z hz hzi hz0
    obtain ⟨i, rfl⟩ := hcover z hz.1 hzi hz0
    exact hz.2 (mem_iUnion.mpr ⟨i, hcen i⟩)
  obtain ⟨δ, hδ, hout⟩ := compact_exclusion hcpt (hF.mono (fun _ hz => hz.1)) hnon
  filter_upwards [Filter.eventually_all.mpr hlocal, eventually_small hδ hout] with t ht haway
  choose x hxU hxK hxthin hxF hxreg huniq using fun i : {j // P j} => (ht i.1).1 i.2
  have hmem (i : {j // P j}) : x i ∈ bandFiber F K t :=
    ⟨interior_subset (hxK i), (hxthin i).le, hxF i⟩
  have hsur (z : ℂ) (hz : z ∈ bandFiber F K t) : ∃ i, x i = z := by
    have hex : z ∈ ⋃ j, U j := by
      by_contra hn
      exact haway z ⟨hz.1, hn⟩ hz.2.1 hz.2.2
    obtain ⟨j, hj⟩ := mem_iUnion.mp hex
    by_cases hp : P j
    · exact ⟨⟨j, hp⟩, (huniq ⟨j, hp⟩ z hj hz.2.2).symm⟩
    · exact ((ht j).2 hp z hj hz.2.1 hz.2.2).elim
  have hxi : Function.Injective x := by
    intro i j he
    apply Subtype.ext
    by_contra hij
    have h₁ := (hsub i.1 (hxU i)) j.1 hij
    have h₂ := (hsub j.1 (hxU j)) i.1 (Ne.symm hij)
    rw [he] at h₁
    exact (not_lt_of_ge h₁.le) h₂
  constructor
  · have heq : bandFiber F K t = range x :=
      Subset.antisymm (fun z hz => hsur z hz) (by rintro _ ⟨i, rfl⟩; exact hmem i)
    rw [heq, Set.ncard_range_of_injective hxi]
  · intro z hz
    obtain ⟨i, rfl⟩ := hsur z hz
    exact ⟨hxK i, hxthin i, hxreg i⟩

theorem unit_re_ne (r : ℝ) (m : ℕ) {F g : ℂ → ℂ}
    (hreal : ∀ x : ℝ, (F x).im = 0)
    (hg : ContinuousAt g (r : ℂ)) (hu : g r ≠ 0)
    (hfac : ∀ᶠ z in 𝓝 (r : ℂ), F z = (z-r)^m*g z) :
    (g r).re ≠ 0 := by
  intro hr
  have hi : (g r).im ≠ 0 := fun he => hu (Complex.ext hr he)
  have hc : ContinuousAt (fun z => (g z).im) (r : ℂ) :=
    Complex.continuous_im.continuousAt.comp hg
  obtain ⟨d, hd, H⟩ := Metric.eventually_nhds_iff.mp (hfac.and (hc.eventually_ne hi))
  let x := r + d/2
  have hx : 0 < x-r := by dsimp [x]; linarith
  have hdist : dist (x : ℂ) (r : ℂ) < d := by
    rw [dist_eq_norm, ← Complex.ofReal_sub]
    simpa [Real.norm_eq_abs, abs_of_pos hx] using (show x-r < d by dsimp [x]; linarith)
  obtain ⟨hf, hgi⟩ := H hdist
  have Hz := hreal x
  rw [hf, ← Complex.ofReal_sub, ← Complex.ofReal_pow] at Hz
  exact mul_ne_zero (pow_ne_zero m hx.ne') hgi (by
    simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] using Hz)

theorem fixed_band {F : ℂ → ℂ} {K : Set ℂ}
    (hF : AnalyticOnNhd ℂ F univ) (hnz : ∃ b, F b ≠ 0)
    (hreal : ∀ x : ℝ, (F x).im = 0) (hK : IsCompact K)
    (hboundary : ∀ z ∈ K, z.im = 0 → F z = 0 → z ∈ interior K) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (bandFiber F K t).ncard =
        {z : ℂ | z ∈ K ∧ z.im = 0 ∧ F z = 0 ∧ analyticOrderAt F z = 1}.ncard ∧
      ∀ z ∈ bandFiber F K t, z ∈ interior K ∧ |z.im| < t^2 ∧ deriv F z ≠ 0 := by
  classical
  obtain ⟨b, hb⟩ := hnz
  have hA (z : ℂ) : AnalyticAt ℂ F z := hF z (mem_univ _)
  have ord (z : ℂ) : ∃ n : ℕ, (n : ℕ∞) = analyticOrderAt F z := by
    apply WithTop.ne_top_iff_exists.mp
    intro ht
    exact hb (hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (mem_univ z) (analyticOrderAt_eq_top.mp ht) (mem_univ b))
  choose m hm using ord
  have hm0 (z : ℂ) (hz : F z = 0) : m z ≠ 0 := by
    intro he
    have ho : analyticOrderAt F z = 0 := by simp [← hm z, he]
    exact (analyticOrderAt_eq_zero.mp ho).elim (fun h => h (hA z)) (fun h => h hz)
  let S : Set ℂ := {z | z ∈ K ∧ z.im = 0 ∧ F z = 0}
  let D := MeromorphicOn.divisor F K
  have hFK : AnalyticOnNhd ℂ F K := fun z _ => hA z
  have hD (z : ℂ) (hz : z ∈ K) : D z = (m z : ℤ) := by
    change MeromorphicOn.divisor F K z = _
    rw [hFK.meromorphicOn.divisor_apply hz, (hA z).meromorphicOrderAt_eq, ← hm z]
    rfl
  have hfin : S.Finite := (D.finiteSupport hK).subset (by
    intro z hz
    change D z ≠ 0
    rw [hD z hz.1]
    exact_mod_cast hm0 z hz.2.2)
  letI : Finite S := hfin
  let r (i : S) := i.val.re
  have hrc (i : S) : ((r i : ℝ) : ℂ) = i.val := Complex.ext rfl i.property.2.1.symm
  let P (i : S) := analyticOrderAt F i.val = 1
  have h1 (i : S) : P i ↔ m i.val = 1 := by
    change analyticOrderAt F i.val = 1 ↔ _
    rw [← hm i.val]
    first | simp | exact_mod_cast Iff.rfl
  have hunit (i : S) : ∃ g : ℂ → ℂ, AnalyticAt ℂ g i.val ∧ g i.val ≠ 0 ∧
      F =ᶠ[𝓝 i.val] fun z => (z-i.val)^(m i.val)*g z := by
    simpa only [smul_eq_mul] using
      (hA i.val).analyticOrderAt_eq_natCast.mp (hm i.val).symm
  choose g hg hu hfac using hunit
  have hlin (i : S) (hi : P i) : F =ᶠ[𝓝 i.val] fun z => (z-i.val)*g i z := by
    simpa only [(h1 i).mp hi, pow_one] using hfac i
  have hder (i : S) (hi : P i) : deriv F i.val = g i i.val := by
    have hd : HasDerivAt (fun z : ℂ => z-i.val) 1 i.val := by
      simpa using (hasDerivAt_id i.val).sub_const i.val
    apply (hlin i hi).deriv.self_of_nhds.trans
    simpa using (hd.mul (hg i).differentiableAt.hasDerivAt).deriv
  have hne (i : S) (hi : P i) : deriv F i.val ≠ 0 := by
    rw [hder i hi]
    exact hu i
  have H : ∀ᶠ t in 𝓝[>] (0 : ℝ), (bandFiber F K t).ncard = Nat.card {i // P i} ∧
      ∀ z ∈ bandFiber F K t, z ∈ interior K ∧ |z.im| < t^2 ∧ deriv F z ≠ 0 := by
    apply fixed_band_of_local_counts hK (fun z _ => (hA z).continuousAt.continuousWithinAt)
      (fun i : S => i.val) Subtype.val_injective
      (fun i => hboundary _ i.property.1 i.property.2.1 i.property.2.2)
      (fun z hz he hf => ⟨⟨z, hz, he, hf⟩, rfl⟩) P
    · intro i hi
      exact (hA i.val).deriv.continuousAt.eventually_ne (hne i hi)
    · intro i hi
      have hs : HasStrictDerivAt F (deriv F i.val) i.val := by
        first
        | exact (hA i.val).hasStrictDerivAt
        | have hc : ContDiffAt ℂ 1 F i.val := by
            first | exact (hA i.val).contDiffAt | exact (hA i.val).contDiffAt.of_le (by simp)
          first
          | exact hc.hasStrictDerivAt (le_refl _)
          | exact hc.hasStrictDerivAt
          | exact hc.hasStrictFDerivAt (le_refl _) | exact?
      have lift := simple_root_lift (r i) (F := F) (g := g i) (a := deriv F i.val)
      rw [hrc i] at lift
      exact lift hs (hne i hi) (hg i).continuousAt (hu i) (hlin i hi)
    · intro i hi
      have htwo : 2 ≤ m i.val := by
        have h₀ := hm0 i.val i.property.2.2
        have h₁ := mt (h1 i).mpr hi
        omega
      have hunitre := unit_re_ne (r i) (m i.val) (g := g i) hreal
      rw [hrc i] at hunitre
      have Hex := multiple_root_exclusion (r i) (g := g i) htwo
      rw [hrc i] at Hex
      obtain ⟨R, d, hR, hd, hexc⟩ := Hex (hg i).continuousAt
        (hunitre (hg i).continuousAt (hu i) (hfac i))
      obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff.mp (hfac i)
      refine ⟨min R e, d, lt_min hR he, hd, ?_⟩
      intro t ht htd z hz hthin hv
      obtain ⟨hzR, hze⟩ := lt_min_iff.mp hz
      exact hexc t ht htd z hzR hthin
        ((hball (show dist z i.val < e by rwa [dist_eq_norm])).symm.trans hv)
  let eqv : {i : S // P i} ≃
      {z : ℂ // z ∈ K ∧ z.im = 0 ∧ F z = 0 ∧ analyticOrderAt F z = 1} :=
    { toFun := fun i => ⟨i.1.val, i.1.property.1, i.1.property.2.1, i.1.property.2.2, i.2⟩
      invFun := fun z => ⟨⟨z.val, z.2.1, z.2.2.1, z.2.2.2.1⟩, z.2.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  filter_upwards [H] with t ht
  exact ⟨ht.1.trans (Nat.card_congr eqv), ht.2⟩

theorem answer (κ : ℝ) (hκ : κ = 0) : SimpleCriticalLowerDensityAtLeast κ :=
  density_of_nonpos (le_of_eq hκ)

end
end DisplacedPoints


#check @answer
#print axioms answer

end Problem
