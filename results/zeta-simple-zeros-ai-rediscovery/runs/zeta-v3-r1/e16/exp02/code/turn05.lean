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

-- from e12/library/l00
namespace AffineMoment

open MeasureTheory

noncomputable section

def Q (v : ℝ) : ℝ := 1 - (21 / 20) * v

theorem deriv_Q (v : ℝ) : deriv Q v = -(21 / 20 : ℝ) := by
  have h : HasDerivAt Q (0 - (21 / 20 : ℝ) * 1) v :=
    (hasDerivAt_const v (1 : ℝ)).sub ((hasDerivAt_id v).const_mul (21 / 20 : ℝ))
  simpa only [mul_one, zero_sub] using h.deriv

def c (θ : ℝ) : ℝ :=
  1 + θ⁻¹ * ∫ v : ℝ in 0..1, ∫ u : ℝ in 0..1,
    Real.exp (2*v) * (Q v + (θ * (Q v + deriv Q v)) * u)^2

theorem affine_sq (q b : ℝ) :
    (∫ u : ℝ in 0..1, (q + b*u)^2) = q^2 + q*b + b^2/3 := by
  let F := fun u : ℝ => q^2*u + (q*b)*u^2 + (b^2/3)*u^3
  have hd (x : ℝ) : HasDerivAt F ((q + b*x)^2) x := by
    convert ((((hasDerivAt_id x).const_mul (q^2)).add
      ((hasDerivAt_pow 2 x).const_mul (q*b))).add
      ((hasDerivAt_pow 3 x).const_mul (b^2/3))) using 1 <;>
      first | rfl | (funext y; dsimp [F] <;> ring) | (dsimp [F] <;> ring)
  have hc : Continuous (fun u : ℝ => (q + b*u)^2) := by fun_prop
  simpa [F] using (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hd x) (hc.intervalIntegrable 0 1))

theorem exp_quad (a b d : ℝ) :
    (∫ v : ℝ in 0..1, Real.exp (2*v) * (a + b*v + d*v^2)) =
      Real.exp 2 * (a/2 + b/4 + d/4) - (a/2 - b/4 + d/4) := by
  let p := fun x : ℝ => (a/2-b/4+d/4) + (b/2-d/2)*x + (d/2)*x^2
  have hp (x : ℝ) : HasDerivAt p (b/2-d/2+d*x) x := by
    convert (((hasDerivAt_const x (a/2-b/4+d/4)).add
      ((hasDerivAt_id x).const_mul (b/2-d/2))).add
      ((hasDerivAt_pow 2 x).const_mul (d/2))) using 1 <;>
      first | rfl | (funext y; dsimp [p] <;> ring) | (dsimp [p] <;> ring)
  have he (x : ℝ) : HasDerivAt (fun y : ℝ => Real.exp (2*y)) (Real.exp (2*x)*2) x := by
    simpa using (((hasDerivAt_id x).const_mul (2 : ℝ)).exp)
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ => Real.exp (2*y)*p y)
      (Real.exp (2*x)*(a+b*x+d*x^2)) x := by
    convert (he x).mul (hp x) using 1 <;> dsimp [p] <;> ring
  have hc : Continuous (fun x : ℝ => Real.exp (2*x)*(a+b*x+d*x^2)) := by fun_prop
  calc
    _ = Real.exp (2*1)*p 1 - Real.exp (2*0)*p 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable 0 1)
    _ = _ := by simp [p]; ring

theorem c_exact {θ : ℝ} (hθ : θ ≠ 0) :
    c θ = 1 + (401*Real.exp 2-2081)/(1600*θ) + (2*Real.exp 2-800)/1600 +
      θ*(485*Real.exp 2-401)/4800 := by
  let t : ℝ := -(21/20)
  let w := θ*(1+t)
  let a := 1+w+w^2/3
  let b := 2*t+θ*t+t*w+2*w*θ*t/3
  let d := t^2+θ*t^2+(θ*t)^2/3
  have hi (v : ℝ) :
      (∫ u : ℝ in 0..1, Real.exp (2*v) * (Q v + (θ*(Q v + deriv Q v))*u)^2) =
        Real.exp (2*v) * (a + b*v + d*v^2) := by
    rw [intervalIntegral.integral_const_mul, affine_sq, deriv_Q]
    dsimp [a,b,d,w,t,Q]
    ring
  unfold c
  simp_rw [hi]
  rw [exp_quad]
  dsimp [a,b,d,w,t]
  field_simp [hθ] <;> ring

theorem numerical_certificate :
    0 < c (499/1000) ∧ c (499/1000) < 1946/1000 ∧
      (1946/1000 : ℝ) < Real.exp (2/3) := by
  have hu : Real.exp 1 < 27183/10000 :=
    lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hl : (2718/1000 : ℝ) < Real.exp 1 :=
    lt_trans (by norm_num) Real.exp_one_gt_d9
  have hu₂ := mul_self_lt_mul_self (Real.exp_pos 1).le hu
  have hl₂ := mul_self_lt_mul_self (by norm_num : (0 : ℝ) ≤ 2718/1000) hl
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have hh : Real.exp (2/3)^3 = Real.exp 1 * Real.exp 1 := by
    rw [pow_succ, pow_two, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    norm_num
  rw [← h2] at hu₂ hl₂ hh
  rw [c_exact (by norm_num : (499/1000 : ℝ) ≠ 0)]
  refine ⟨?_, ?_, ?_⟩
  · ring_nf at hl₂ ⊢
    linarith only [hl₂]
  · ring_nf at hu₂ ⊢
    linarith only [hu₂]
  · by_contra! hle
    have hpow : Real.exp (2/3)^3 ≤ (1946/1000 : ℝ)^3 := by gcongr
    rw [hh] at hpow
    linarith only [hpow, hl₂]

theorem margin : (1/3 : ℝ) < 1 - Real.log (c (499/1000)) := by
  obtain ⟨hp, hu, he⟩ := numerical_certificate
  have h := (Real.log_lt_iff_lt_exp hp).mpr (hu.trans he)
  linarith

end
end AffineMoment

-- from e12/library/l01
namespace ShiftCauchy

open Filter Metric
open scoped Topology

noncomputable section

def affine (a : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ := f z + a * deriv f z

def mixed (a : ℂ) (F : ℂ × ℂ → ℂ) (z w : ℂ) : ℂ :=
  affine a (fun x => affine a (fun y => F (x, y)) w) z

theorem affine_bound (a : ℂ) {f : ℂ → ℂ} {z : ℂ} {r D : ℝ} (hr : 0 < r)
    (hh : ∀ x ∈ closedBall z r, AnalyticAt ℂ f x)
    (hb : ∀ x ∈ closedBall z r, ‖f x‖ ≤ D) :
    ‖affine a f z‖ ≤ D * (1 + ‖a‖ / r) := by
  have hcl : closure (ball z r) ⊆ closedBall z r :=
    closure_minimal ball_subset_closedBall isClosed_closedBall
  have hd : DiffContOnCl ℂ f (ball z r) :=
    ⟨fun x hx => (hh x (ball_subset_closedBall hx)).differentiableAt.differentiableWithinAt,
      fun x hx => (hh x (hcl hx)).continuousAt.continuousWithinAt⟩
  have hder := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hd
    (fun x hx => hb x (mem_closedBall.mpr (mem_sphere.mp hx).le))
  calc
    ‖affine a f z‖ ≤ ‖f z‖ + ‖a * deriv f z‖ := norm_add_le _ _
    _ = ‖f z‖ + ‖a‖ * ‖deriv f z‖ := by rw [norm_mul]
    _ ≤ D + ‖a‖ * (D / r) := add_le_add (hb z (mem_closedBall_self hr.le))
      (mul_le_mul_of_nonneg_left hder (norm_nonneg _))
    _ = _ := by ring

private theorem partial_value {F : ℂ × ℂ → ℂ} {x w : ℂ}
    (h : AnalyticAt ℂ F (x, w)) :
    deriv (fun y => F (x, y)) w = fderiv ℂ F (x, w) (0, 1) := by
  have hp : HasDerivAt (fun y : ℂ => (x, y)) ((0, 1) : ℂ × ℂ) w :=
    (hasDerivAt_const w x).prodMk (hasDerivAt_id w)
  exact (h.differentiableAt.hasFDerivAt.comp_hasDerivAt w hp).deriv

theorem analytic_partial {F : ℂ × ℂ → ℂ} {z w : ℂ} (h : AnalyticAt ℂ F (z, w)) :
    AnalyticAt ℂ (fun x => deriv (fun y => F (x, y)) w) z := by
  have hi : AnalyticAt ℂ (fun x : ℂ => (x, w)) z := by fun_prop
  have hd : AnalyticAt ℂ (fderiv ℂ F ∘ (fun x : ℂ => (x, w))) z := by
    apply AnalyticAt.comp
    · exact h.fderiv
    · exact hi
  let L : ((ℂ × ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.apply ℂ ℂ ((0, 1) : ℂ × ℂ)
  have hv : AnalyticAt ℂ (L ∘ (fderiv ℂ F ∘ (fun x : ℂ => (x, w)))) z := by
    apply AnalyticAt.comp
    · exact L.analyticAt _
    · exact hd
  apply hv.congr
  have he : ∀ᶠ x in 𝓝 z, AnalyticAt ℂ F (x, w) :=
    hi.continuousAt.tendsto.eventually h.eventually_analyticAt
  filter_upwards [he] with x hx
  exact (partial_value hx).symm

private theorem analytic_slice {F : ℂ × ℂ → ℂ} {x w : ℂ}
    (h : AnalyticAt ℂ F (x, w)) :
    AnalyticAt ℂ (fun y => F (x, y)) w := by
  change AnalyticAt ℂ (F ∘ (fun y : ℂ => (x, y))) w
  apply AnalyticAt.comp
  · exact h
  · fun_prop

private theorem analytic_affine_slice (a : ℂ) {F : ℂ × ℂ → ℂ} {x w : ℂ}
    (h : AnalyticAt ℂ F (x, w)) :
    AnalyticAt ℂ (fun t => affine a (fun y => F (t, y)) w) x := by
  have hi : AnalyticAt ℂ (fun t : ℂ => (t, w)) x := by fun_prop
  have hv : AnalyticAt ℂ (F ∘ (fun t : ℂ => (t, w))) x := by
    apply AnalyticAt.comp
    · exact h
    · exact hi
  have hc : AnalyticAt ℂ (fun _ : ℂ => a) x := analyticAt_const
  exact hv.add (hc.mul (analytic_partial h))

theorem mixed_bound (a : ℂ) {F : ℂ × ℂ → ℂ} {z w : ℂ} {r D : ℝ} (hr : 0 < r)
    (hh : ∀ x ∈ closedBall z r, ∀ y ∈ closedBall w r, AnalyticAt ℂ F (x, y))
    (hb : ∀ x ∈ closedBall z r, ∀ y ∈ closedBall w r, ‖F (x, y)‖ ≤ D) :
    ‖mixed a F z w‖ ≤ D * (1 + ‖a‖ / r)^2 := by
  let G := fun x => affine a (fun y => F (x, y)) w
  have hg (x : ℂ) (hx : x ∈ closedBall z r) : AnalyticAt ℂ G x :=
    analytic_affine_slice a (hh x hx w (mem_closedBall_self hr.le))
  have hG (x : ℂ) (hx : x ∈ closedBall z r) :
      ‖G x‖ ≤ D * (1 + ‖a‖ / r) :=
    affine_bound a hr (fun y hy => analytic_slice (hh x hx y hy)) (hb x hx)
  calc
    ‖mixed a F z w‖ ≤ (D * (1 + ‖a‖ / r)) * (1 + ‖a‖ / r) := affine_bound a hr hg hG
    _ = _ := by ring

theorem mixed_tendsto_zero {ι : Type*} {l : Filter ι} (a z w : ℂ) {r : ℝ}
    (hr : 0 < r) (E : ι → ℂ × ℂ → ℂ) (δ : ι → ℝ)
    (hδ : Tendsto δ l (𝓝 0))
    (hh : ∀ᶠ i in l, ∀ x ∈ closedBall z r, ∀ y ∈ closedBall w r,
      AnalyticAt ℂ (E i) (x, y))
    (hb : ∀ᶠ i in l, ∀ x ∈ closedBall z r, ∀ y ∈ closedBall w r,
      ‖E i (x, y)‖ ≤ δ i) :
    Tendsto (fun i => mixed a (E i) z w) l (𝓝 0) := by
  have hd : Tendsto (fun i => δ i * (1 + ‖a‖ / r)^2) l (𝓝 0) := by
    simpa only [zero_mul] using hδ.mul_const ((1 + ‖a‖ / r)^2)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hh, hb, (tendsto_order.mp hd).2 ε hε] with i hi bi hεi
  simpa only [dist_zero_right] using (mixed_bound a hr hi bi).trans_lt hεi

end
end ShiftCauchy

-- from e12/library/l02
namespace TwoRealSamples

noncomputable section

def K (a u : ℝ) : ℝ := a / (a^2 + u^2)

theorem sample_difference (u : ℝ) :
    (10 / 3) * (K 1 u - K 2 u / 2) =
      10 / ((1 + u^2) * (4 + u^2)) := by
  have h₁ : 0 < 1 + u^2 := by positivity
  have h₄ : 0 < 4 + u^2 := by positivity
  norm_num [K] <;> field_simp [h₁.ne', h₄.ne'] <;> ring

theorem unit_majorant (u : ℝ) :
    (if 0 ≤ u ∧ u ≤ 1 then (1 : ℝ) else 0) ≤
      (10 / 3) * (K 1 u - K 2 u / 2) := by
  rw [sample_difference]
  split_ifs with hu
  · have hs : u^2 ≤ 1 := by
      nlinarith only [hu.2, mul_nonneg hu.1 (sub_nonneg.mpr hu.2)]
    have hb := mul_le_mul
      (show 1 + u^2 ≤ 2 by linarith)
      (show 4 + u^2 ≤ 5 by linarith) (by positivity) (by norm_num)
    apply (le_div_iff₀ (by positivity : 0 < (1 + u^2) * (4 + u^2))).mpr
    linarith only [hb]
  · positivity

theorem multiset_majorant (Z : Multiset ℝ) :
    ((Z.filter (fun u => 0 ≤ u ∧ u ≤ 1)).card : ℝ) ≤
      (10 / 3) * ((Z.map (K 1)).sum - (Z.map (K 2)).sum / 2) := by
  classical
  refine Multiset.induction_on Z (by simp) ?_
  intro u s ih
  have hp := unit_majorant u
  by_cases hu : 0 ≤ u ∧ u ≤ 1
  · simp [hu] at hp ⊢
    linarith only [hp, ih]
  · simp [hu] at hp ⊢
    linarith only [hp, ih]

end

theorem kernel_displacement {x b : ℝ} (y : ℝ) (hx : 1 ≤ x)
    (hb : |b - x| ≤ 1 / 2) :
    |b / (b^2 + y^2) - x / (x^2 + y^2)| ≤ 1 / (x^2 + y^2) := by
  obtain ⟨hl, hr⟩ := abs_le.mp hb
  have hx₀ : 0 < x := by linarith
  have hb₀ : 0 < b := by linarith
  have hX : 0 < x^2 + y^2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hx₀) (sq_nonneg y)
  have hB : 0 < b^2 + y^2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hb₀) (sq_nonneg y)
  have hxb : x * b ≤ 2 * b^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right (show x ≤ 2*b by linarith) hb₀.le]
  have hw : |y^2 - x*b| ≤ 2*(b^2 + y^2) := by
    apply abs_le.mpr
    constructor <;> linarith [sq_nonneg b, sq_nonneg y, mul_nonneg hx₀.le hb₀.le]
  have hid : b / (b^2 + y^2) - x / (x^2 + y^2) =
      (b-x)*(y^2-x*b) / ((b^2+y^2)*(x^2+y^2)) := by
    field_simp [hB.ne', hX.ne'] <;> ring
  rw [hid, abs_div, abs_mul, abs_of_pos (mul_pos hB hX)]
  apply (div_le_iff₀ (mul_pos hB hX)).mpr
  calc
    _ ≤ (1/2 : ℝ)*(2*(b^2+y^2)) := mul_le_mul hb hw (abs_nonneg _) (by norm_num)
    _ = _ := by field_simp [hX.ne'] <;> ring

theorem conjugate_pair_re (s : ℝ) (ρ : ℂ) :
    (((s : ℂ) - ρ)⁻¹ + ((s : ℂ) - (starRingEnd ℂ) ρ)⁻¹).re =
      2 * ((s - ρ.re) / ((s - ρ.re)^2 + ρ.im^2)) := by
  simp [Complex.inv_re, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    pow_two, two_mul, div_eq_mul_inv] <;> ring

theorem paired_displacement {a T : ℝ} (ha : 1 ≤ a) (hT : 1 ≤ T) (ρ : ℂ)
    (hβ₀ : 0 ≤ ρ.re) (hβ₁ : ρ.re ≤ 1) :
    |((((1/2 + a*T : ℝ) : ℂ) - ρ)⁻¹ +
       (((1/2 + a*T : ℝ) : ℂ) - (starRingEnd ℂ) ρ)⁻¹).re -
       (2/T) * (a / (a^2 + (ρ.im/T)^2))| ≤
      (1/(a*T)) * ((2/T) * (a / (a^2 + (ρ.im/T)^2))) := by
  have hx : 1 ≤ a*T := by
    simpa using mul_le_mul ha hT (by norm_num : (0 : ℝ) ≤ 1) (by linarith : 0 ≤ a)
  have ht₀ : 0 < T := by linarith
  have hx₀ : 0 < a*T := by linarith
  have hq : 0 < (a*T)^2 + ρ.im^2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hx₀) (sq_nonneg _)
  have hscale : a^2 + (ρ.im/T)^2 = ((a*T)^2 + ρ.im^2)/T^2 := by
    field_simp [ht₀.ne'] <;> ring
  have hs : (2/T) * (a / (a^2 + (ρ.im/T)^2)) =
      2 * (a*T / ((a*T)^2 + ρ.im^2)) := by
    rw [hscale]
    field_simp [ht₀.ne', hq.ne'] <;> ring
  have hd := kernel_displacement (b := 1/2 + a*T - ρ.re) ρ.im hx
    (abs_le.mpr ⟨by linarith, by linarith⟩)
  rw [conjugate_pair_re, hs, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ 2*(1 / ((a*T)^2 + ρ.im^2)) := mul_le_mul_of_nonneg_left hd (by norm_num)
    _ = _ := by field_simp [hx₀.ne', hq.ne'] <;> ring

end TwoRealSamples

-- from e12/library/l03
namespace TwoSampleCount

open Filter Topology

noncomputable section

def weight : ℂ → ℕ :=
  {ρ : ℂ | IsNontrivialZero ρ ∧ 0 < ρ.im}.indicator zetaZeroOrder

def sample (a T : ℝ) (ρ : ℂ) : ℝ :=
  (weight ρ : ℝ) * (a / (a^2 + (ρ.im / T)^2))

private theorem diff_eq (T : ℝ) (ρ : ℂ) :
    (10/3) * (sample 1 T ρ - (1/2) * sample 2 T ρ) =
      (weight ρ : ℝ) * (10 / ((1 + (ρ.im/T)^2) * (4 + (ρ.im/T)^2))) := by
  unfold sample
  generalize ρ.im / T = u
  have h₁ : 0 < 1 + u^2 := by positivity
  have h₄ : 0 < 4 + u^2 := by positivity
  norm_num <;> field_simp [h₁.ne', h₄.ne'] <;> ring

private theorem finsum_nat_le_of_hasSum {ι : Type*} (f : ι → ℕ) {g : ι → ℝ}
    {a : ℝ} (hg : HasSum g a) (hle : ∀ i, (f i : ℝ) ≤ g i) :
    ((finsum f : ℕ) : ℝ) ≤ a := by
  classical
  have hn (i : ι) : 0 ≤ g i := (Nat.cast_nonneg (f i)).trans (hle i)
  by_cases hf : (Function.support f).Finite
  · rw [finsum_eq_sum_of_support_subset f (s := hf.toFinset) (by simp), Nat.cast_sum,
      ← hg.tsum_eq]
    exact (Finset.sum_le_sum (fun i _ => hle i)).trans
      (hg.summable.sum_le_tsum _ (fun i _ => hn i))
  · rw [finsum_of_not_hasFiniteSupport hf, Nat.cast_zero, ← hg.tsum_eq]
    exact tsum_nonneg hn

theorem count_le {T A B : ℝ} (hT : 0 < T)
    (h₁ : HasSum (sample 1 T) A) (h₂ : HasSum (sample 2 T) B) :
    (zeroCount T : ℝ) ≤ (10/3) * (A - (1/2) * B) := by
  classical
  have hs : HasSum (fun ρ => (10/3) * (sample 1 T ρ - (1/2) * sample 2 T ρ))
      ((10/3) * (A - (1/2) * B)) := (h₁.sub (h₂.mul_left _)).mul_left _
  rw [zeroCount, finsum_mem_def]
  apply finsum_nat_le_of_hasSum ((nontrivialZerosUpTo T).indicator zetaZeroOrder) hs
  intro ρ
  rw [diff_eq]
  by_cases hz : ρ ∈ nontrivialZerosUpTo T
  · have hm : ρ ∈ {z : ℂ | IsNontrivialZero z ∧ 0 < z.im} := ⟨hz.1, hz.2.1⟩
    have hw : weight ρ = zetaZeroOrder ρ := Set.indicator_of_mem hm _
    rw [Set.indicator_of_mem hz, hw]
    have hu : 0 ≤ ρ.im / T := div_nonneg hz.2.1.le hT.le
    have hv : ρ.im / T ≤ 1 := (div_le_one hT).mpr hz.2.2
    have hsq : (ρ.im / T)^2 ≤ 1 := by
      nlinarith only [hv, mul_nonneg hu (sub_nonneg.mpr hv)]
    have hb := mul_le_mul
      (show 1 + (ρ.im/T)^2 ≤ 2 by linarith)
      (show 4 + (ρ.im/T)^2 ≤ 5 by linarith) (by positivity) (by norm_num)
    apply le_mul_of_one_le_right (Nat.cast_nonneg _)
    apply (le_div_iff₀ (by positivity : 0 < (1 + (ρ.im/T)^2) * (4 + (ρ.im/T)^2))).mpr
    linarith only [hb]
  · have hn : 0 ≤ (weight ρ : ℝ) * (10 / ((1 + (ρ.im/T)^2) * (4 + (ρ.im/T)^2))) := by
      positivity
    simpa [Set.indicator, hz] using hn

theorem denominator_of_sample_limits (A B : ℝ → ℝ)
    (h₁ : ∀ᶠ T in atTop, HasSum (sample 1 T) (A T))
    (h₂ : ∀ᶠ T in atTop, HasSum (sample 2 T) (B T))
    (hA : Tendsto (fun T => A T / (T * Real.log T)) atTop (𝓝 (1/4)))
    (hB : Tendsto (fun T => B T / (T * Real.log T)) atTop (𝓝 (1/4)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, (zeroCount T : ℝ) ≤ (5/12 + ε) * (T * Real.log T) := by
  have hlim : Tendsto
      (fun T => (10/3) * (A T / (T * Real.log T) - (1/2) * (B T / (T * Real.log T))))
      atTop (𝓝 ((10/3) * (1/4 - (1/2) * (1/4)) : ℝ)) :=
    (hA.sub (hB.const_mul _)).const_mul _
  have hev := hlim.eventually (gt_mem_nhds
    (show (10/3 : ℝ) * (1/4 - (1/2) * (1/4)) < 5/12 + ε by linarith))
  filter_upwards [h₁, h₂, hev, eventually_gt_atTop (1 : ℝ)] with T ha hb he hT
  have ht : 0 < T := by linarith
  have hq : 0 < T * Real.log T := mul_pos ht (Real.log_pos hT)
  change (10/3) * (A T / (T * Real.log T) - (1/2) * (B T / (T * Real.log T))) <
    5/12 + ε at he
  have hdiv : ((10/3) * (A T - (1/2) * B T)) / (T * Real.log T) < 5/12 + ε := by
    calc
      _ = _ := by ring
      _ < _ := he
  exact (count_le ht ha hb).trans ((div_lt_iff₀ hq).mp hdiv).le

theorem sum_displacement {ι : Type*} {p q : ι → ℝ} {P c : ℝ}
    (hp : HasSum p P) (hq : ∀ i, 0 ≤ q i) (hc : c ≤ 1/2)
    (hd : ∀ i, |p i - q i| ≤ c * q i) :
    ∃ Q : ℝ, HasSum q Q ∧ |P - Q| ≤ c * Q := by
  classical
  have hdom (i : ι) : q i ≤ 2 * p i := by
    linarith only [(abs_le.mp (hd i)).1, mul_le_mul_of_nonneg_right hc (hq i)]
  have hmaj : Summable (fun i => 2 * p i) := (hp.mul_left (2 : ℝ)).summable
  have hs : Summable q := Summable.of_nonneg_of_le hq hdom hmaj
  let Q : ℝ := ∑' i, q i
  have hQ : HasSum q Q := hs.hasSum
  have he : HasSum (fun i => p i - q i) (P - Q) := hp.sub hQ
  have hu : HasSum (fun i => c * q i) (c * Q) := hQ.mul_left c
  have hl : HasSum (fun i => -(c * q i)) (-(c * Q)) := hu.neg
  have mono {f g : ι → ℝ} {x y : ℝ} (hf : HasSum f x) (hg : HasSum g y)
      (hle : ∀ i, f i ≤ g i) : x ≤ y := hasSum_le hle hf hg
  exact ⟨Q, hQ, abs_le.mpr ⟨mono hl he (fun i => (abs_le.mp (hd i)).1),
    mono he hu (fun i => (abs_le.mp (hd i)).2)⟩⟩

end
end TwoSampleCount

-- from e13/library/l00
namespace LocalDiagonal

noncomputable def residual (X Y Z : ℂ) : ℂ :=
  (1 - X - Y + Z) * (1 - Z) / ((1 - X) * (1 - Y))

theorem residual_sub_one {X Y Z : ℂ} (hX : 1 - X ≠ 0) (hY : 1 - Y ≠ 0) :
    residual X Y Z - 1 = -((Z - X) * (Z - Y)) / ((1 - X) * (1 - Y)) := by
  unfold residual
  field_simp [hX, hY] <;> ring

end LocalDiagonal

-- from e14/library/l00
namespace PhaseProbe

open Set

private theorem odd_count_bound {T : ℝ} (hN : 0 < zeroCount T) (J : Finset ℂ)
    (hmem : ∀ z ∈ J, z ∈ nontrivialZerosUpTo T ∧ z.re = 1/2)
    (hodd : ∀ z ∈ J, ∃ m : ℕ, Odd m ∧ analyticOrderAt riemannZeta z = (m : ℕ∞)) :
    3 * J.card ≤ zeroCount T + 2 * simpleCriticalZeroCount T := by
  classical
  let f : ℂ → ℕ := (nontrivialZerosUpTo T).indicator zetaZeroOrder
  have hc : zeroCount T = ∑ᶠ z, f z := by simp only [zeroCount, finsum_mem_def, f]
  have hf : (Function.support f).Finite := by
    by_contra hi
    exact (ne_of_gt hN) (hc.trans (finsum_of_not_hasFiniteSupport hi))
  let S : Set ℂ := {z : ℂ | IsNontrivialZero z ∧ z.re = 1/2 ∧
    0 < z.im ∧ z.im ≤ T ∧ analyticOrderAt riemannZeta z = 1}
  have hS : S.Finite := hf.subset (by
    rintro z ⟨hz, _, hp, ht, ho⟩
    have hzt : z ∈ nontrivialZerosUpTo T := ⟨hz, hp, ht⟩
    change (nontrivialZerosUpTo T).indicator zetaZeroOrder z ≠ 0
    rw [Set.indicator_of_mem hzt]
    simp [zetaZeroOrder, ho])
  have hpoint (z : ℂ) (hj : z ∈ J) : 3 ≤ f z + (if z ∈ S then 2 else 0) := by
    obtain ⟨hz, hre⟩ := hmem z hj
    obtain ⟨m, ⟨k, hk⟩, he⟩ := hodd z hj
    have hfz : f z = m := by
      change (nontrivialZerosUpTo T).indicator zetaZeroOrder z = m
      rw [Set.indicator_of_mem hz, zetaZeroOrder, he, ENat.toNat_natCast]
    rw [hfz]
    by_cases h : m = 1
    · have hs : z ∈ S := ⟨hz.1, hre, hz.2.1, hz.2.2, by simpa [h] using he⟩
      norm_num [hs, h]
    · have h3 : 3 ≤ m := by omega
      split_ifs <;> omega
  have hw : (∑ z ∈ J, f z) ≤ zeroCount T := by
    rw [hc, finsum_eq_sum_of_support_subset f (s := J ∪ hf.toFinset) (by
      intro z hz
      exact Finset.mem_union.mpr (Or.inr (hf.mem_toFinset.mpr hz)))]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro z hz
      exact Finset.mem_union.mpr (Or.inl hz)
    · intro z _ _
      exact Nat.zero_le _
  have hs : (J.filter (fun z => z ∈ S)).card ≤ simpleCriticalZeroCount T := by
    change _ ≤ S.ncard
    rw [ncard_eq_toFinset_card S hS]
    apply Finset.card_le_card
    intro z hz
    exact hS.mem_toFinset.mpr (Finset.mem_filter.mp hz).2
  have hb : (∑ z ∈ J, if z ∈ S then (2 : ℕ) else 0) =
      2 * (J.filter (fun z => z ∈ S)).card := by
    calc
      _ = ∑ z ∈ J.filter (fun z => z ∈ S), (2 : ℕ) := by rw [Finset.sum_filter]
      _ = _ := by simp [nsmul_eq_mul, Nat.mul_comm]
  calc
    3 * J.card = ∑ z ∈ J, (3 : ℕ) := by simp [nsmul_eq_mul, Nat.mul_comm]
    _ ≤ ∑ z ∈ J, (f z + (if z ∈ S then 2 else 0)) := Finset.sum_le_sum hpoint
    _ = (∑ z ∈ J, f z) + 2 * (J.filter (fun z => z ∈ S)).card := by
      rw [Finset.sum_add_distrib, hb]
    _ ≤ _ := add_le_add hw (Nat.mul_le_mul_left 2 hs)

theorem finite_height_bound {T I : ℝ} (hN : 0 < zeroCount T)
    (J : Finset ℕ) (ρ : ℕ → ℂ) (hinj : Function.Injective ρ)
    (hi : |I| ≤ 2 * (J.card : ℝ))
    (hmem : ∀ j ∈ J, ρ j ∈ nontrivialZerosUpTo T ∧ (ρ j).re = 1/2)
    (hodd : ∀ j ∈ J, ∃ m : ℕ, Odd m ∧ analyticOrderAt riemannZeta (ρ j) = (m : ℕ∞)) :
    3 * |I| - 2 * (zeroCount T : ℝ) ≤ 4 * (simpleCriticalZeroCount T : ℝ) := by
  classical
  have hc := odd_count_bound hN (J.image ρ)
    (by intro z hz; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz; exact hmem j hj)
    (by intro z hz; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz; exact hodd j hj)
  rw [Finset.card_image_of_injective _ hinj] at hc
  have hr : 3 * (J.card : ℝ) ≤ (zeroCount T : ℝ) + 2 * (simpleCriticalZeroCount T : ℝ) := by
    exact_mod_cast hc
  linarith

end PhaseProbe

namespace PeriodFour

open Set Filter Topology MeasureTheory Metric

noncomputable section

def F (s : ℂ) (x : ℝ) : ℂ := (x : ℂ) ^ (-s)
def D (s : ℂ) (x : ℝ) : ℂ := (-s) * (x : ℂ) ^ (-s - 1)
def DD (s : ℂ) (x : ℝ) : ℂ :=
  (-s) * ((-s - 1) * (x : ℂ) ^ ((-s - 1) - 1))
def block (s : ℂ) (a : ℝ) : ℂ :=
  F s a - 2 * F s (a + 1) + F s (a + 2)
def G (s : ℂ) : ℂ := ∑' k : ℕ, block s (4 * (k : ℝ) + 1)
def center (n : ℝ) : ℂ := 2 + (n : ℂ) * Complex.I
def q (s : ℂ) : ℂ := (2 : ℂ)^(-s)
def multiplier (s : ℂ) : ℂ := (1-q s)*(1-2*q s)

private theorem power_slope (p : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ p) (p * (x : ℂ) ^ (p - 1)) x := by
  by_cases hp : p = 0
  · subst p
    simpa using (hasDerivAt_const x (1 : ℂ))
  · exact hasDerivAt_ofReal_cpow_const hx.ne' hp

private theorem F_slope (s : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (F s) (D s x) x := power_slope (-s) hx

private theorem D_slope (s : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (D s) (DD s x) x :=
  (power_slope (-s - 1) hx).const_mul (-s)

private theorem shift_slope {f : ℝ → ℂ} {x : ℝ} {d : ℂ}
    (hf : HasDerivAt f d (x + 1)) :
    HasDerivAt (fun y : ℝ => f (y + 1)) d x := by
  have hi : HasDerivAt (fun y : ℝ => y + 1) 1 x := (hasDerivAt_id x).add_const 1
  simpa [Function.comp_def] using hf.scomp x hi

private theorem step_bound {f g : ℝ → ℂ} {a M : ℝ}
    (hf : ∀ x ∈ uIcc a (a + 1), HasDerivAt f (g x) x)
    (hg : ContinuousOn g (uIcc a (a + 1)))
    (hb : ∀ x ∈ Icc a (a + 1), ‖g x‖ ≤ M) :
    ‖f (a + 1) - f a‖ ≤ M := by
  have ha : a ≤ a + 1 := by linarith
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hf hg.intervalIntegrable]
  calc
    _ ≤ ∫ x in a..a+1, ‖g x‖ := intervalIntegral.norm_integral_le_integral_norm ha
    _ ≤ ∫ _ in a..a+1, M :=
      intervalIntegral.integral_mono_on ha hg.norm.intervalIntegrable intervalIntegrable_const hb
    _ = M := by simp

theorem DD_bound (s : ℂ) {a x : ℝ} (ha : 0 < a) (hax : a ≤ x) (hs : -2 ≤ s.re) :
    ‖DD s x‖ ≤ ‖s‖ * ‖s + 1‖ * a ^ (-s.re - 2) := by
  have hx := ha.trans_le hax
  simp only [DD, norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hx,
    Complex.sub_re, Complex.neg_re, Complex.one_re]
  rw [show -s - 1 = -(s + 1) by ring, norm_neg,
    show -s.re - 1 - 1 = -s.re - 2 by ring, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos ha hax (by linarith)) (by positivity)

theorem block_bound {s : ℂ} {a : ℝ} (ha : 0 < a) (hs : -2 ≤ s.re) :
    ‖block s a‖ ≤ ‖s‖ * ‖s + 1‖ * a ^ (-s.re - 2) := by
  have hu (b x : ℝ) (hx : x ∈ uIcc b (b + 1)) : b ≤ x := by
    rw [uIcc_of_le (by linarith : b ≤ b + 1)] at hx
    exact hx.1
  have hD (x : ℝ) (hx : a ≤ x) :
      ‖D s (x + 1) - D s x‖ ≤ ‖s‖ * ‖s + 1‖ * a ^ (-s.re - 2) := by
    apply step_bound (g := DD s)
    · intro y hy
      exact D_slope s (ha.trans_le (hx.trans (hu x y hy)))
    · intro y hy
      have hy' := ha.trans_le (hx.trans (hu x y hy))
      exact (continuousAt_const.mul (continuousAt_const.mul
        (power_slope ((-s - 1) - 1) hy').continuousAt)).continuousWithinAt
    · intro y hy
      exact DD_bound s ha (hx.trans hy.1) hs
  have he : block s a =
      (F s (a + 1 + 1) - F s (a + 1)) - (F s (a + 1) - F s a) := by
    rw [block, show a + 1 + 1 = a + 2 by ring]
    ring
  rw [he]
  apply step_bound (f := fun x => F s (x + 1) - F s x)
    (g := fun x => D s (x + 1) - D s x)
  · intro x hx
    have hp := ha.trans_le (hu a x hx)
    exact (shift_slope (F_slope s (by linarith : 0 < x + 1))).sub (F_slope s hp)
  · intro x hx
    have hp := ha.trans_le (hu a x hx)
    exact ((shift_slope (D_slope s (by linarith : 0 < x + 1))).sub
      (D_slope s hp)).continuousAt.continuousWithinAt
  · intro x hx
    exact hD x hx.1

def W (x : ℝ) : ℝ := (4*x+1) ^ (-(3/2) : ℝ)
private def V (x : ℝ) : ℝ := (4*x+1) ^ (-(1/2) : ℝ)

theorem strip_block_bound {s : ℂ} (hs : -(1/2 : ℝ) ≤ s.re) (k : ℕ) :
    ‖block s (4 * (k : ℝ) + 1)‖ ≤ ‖s‖ * ‖s + 1‖ * W k := by
  apply (block_bound (by positivity) (by linarith : -2 ≤ s.re)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) k])
    (by linarith)

private theorem weight_step (k : ℕ) :
    2 * W ((k : ℝ)+1) ≤ V k - V ((k : ℝ)+1) := by
  have hd (x : ℝ) (hx : 0 ≤ x) : HasDerivAt V (-2 * W x) x := by
    have hi : HasDerivAt (fun y : ℝ => 4*y+1) 4 x := by
      simpa using ((hasDerivAt_id x).const_mul (4 : ℝ)).add_const 1
    have ho : HasDerivAt (fun y : ℝ => y ^ (-(1/2) : ℝ))
        ((-(1/2) : ℝ) * (4*x+1)^((-(1/2) : ℝ)-1)) (4*x+1) :=
      Real.hasDerivAt_rpow_const (Or.inl (by positivity))
    rw [show -2 * W x = ((-(1/2) : ℝ) * (4*x+1)^((-(1/2) : ℝ)-1))*4 by
      rw [show (-(1/2) : ℝ)-1 = -(3/2) by norm_num]
      unfold W
      ring]
    exact ho.comp x hi
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have hlt : (k : ℝ) < (k : ℝ)+1 := by linarith
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope V (fun y => -2 * W y) hlt
    (fun y hy => (hd y (hk.trans hy.1)).continuousAt.continuousWithinAt)
    (fun y hy => hd y (hk.trans hy.1.le))
  have hm : W ((k : ℝ)+1) ≤ W x := by
    unfold W
    exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) (by linarith [hx.2]) (by norm_num)
  rw [show (k : ℝ)+1-k = 1 by ring, div_one] at he
  linarith

private theorem weight_partial (n : ℕ) :
    2 * (∑ k ∈ Finset.range n, W ((k : ℝ)+1)) ≤ 1 - V n := by
  induction n with
  | zero => norm_num [V]
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    linarith [weight_step n]

theorem weight_mass : Summable (fun k : ℕ => W k) ∧ (∑' k : ℕ, W k) ≤ 3/2 := by
  have hn (k : ℕ) : 0 ≤ W k := Real.rpow_nonneg (by positivity) _
  have hb (n : ℕ) : (∑ k ∈ Finset.range n, W k) ≤ 3/2 := by
    cases n with
    | zero => norm_num
    | succ n =>
      have hV : 0 ≤ V n := Real.rpow_nonneg (by positivity) _
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_succ, Nat.cast_zero, show W 0 = 1 by norm_num [W]]
      linarith [weight_partial n]
  have hs : Summable (fun k : ℕ => W k) := summable_of_sum_range_le hn hb
  exact ⟨hs, le_of_tendsto hs.hasSum.tendsto_sum_nat (Eventually.of_forall hb)⟩

theorem series_bound {s : ℂ} (hs : -(1/2 : ℝ) ≤ s.re) :
    Summable (fun k : ℕ => ‖block s (4 * (k : ℝ)+1)‖) ∧
    ‖G s‖ ≤ (‖s‖ * ‖s + 1‖) * (3/2) := by
  have hmaj := weight_mass.1.mul_left (‖s‖ * ‖s+1‖)
  have hn := Summable.of_nonneg_of_le (fun k : ℕ => norm_nonneg (block s (4*(k:ℝ)+1)))
    (strip_block_bound hs) hmaj
  refine ⟨hn, ?_⟩
  calc
    ‖G s‖ ≤ ∑' k : ℕ, ‖block s (4*(k:ℝ)+1)‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' k : ℕ, (‖s‖ * ‖s+1‖) * W k := hn.tsum_le_tsum (strip_block_bound hs) hmaj
    _ = (‖s‖ * ‖s+1‖) * ∑' k : ℕ, W k := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left weight_mass.2 (by positivity)

private theorem disk_factors {n : ℝ} {s : ℂ} (hs : s ∈ closedBall (center n) (5/2)) :
    -(1/2 : ℝ) ≤ s.re ∧ ‖s‖ * ‖s+1‖ ≤ (|n|+6)^2 := by
  have hd : ‖s - center n‖ ≤ 5/2 := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hs
  have hr := (abs_le.mp ((Complex.abs_re_le_norm (s - center n)).trans hd)).1
  have hc : (center n).re = 2 := by simp [center]
  rw [Complex.sub_re, hc] at hr
  have hcN : ‖center n‖ ≤ 2 + |n| := by
    simpa [center, norm_mul, Real.norm_eq_abs] using norm_add_le (2 : ℂ) ((n : ℂ)*Complex.I)
  have hN : ‖s‖ ≤ |n|+9/2 := by
    have ht : ‖s‖ ≤ ‖s-center n‖+‖center n‖ := by
      simpa using norm_add_le (s-center n) (center n)
    linarith
  have hN' : ‖s+1‖ ≤ |n|+11/2 := by
    have ht : ‖s+1‖ ≤ ‖s‖+1 := by simpa using norm_add_le s 1
    linarith
  refine ⟨by linarith, ?_⟩
  rw [pow_two]
  exact mul_le_mul (by linarith) (by linarith) (norm_nonneg _) (by positivity)

theorem outer_disk_bound {n : ℝ} {s : ℂ} (hs : s ∈ closedBall (center n) (5/2)) :
    ‖G s‖ ≤ (3/2) * (|n|+6)^2 := by
  obtain ⟨ha, hb⟩ := disk_factors hs
  linarith only [(series_bound ha).2, hb]

theorem analytic_disk (t : ℝ) : AnalyticOnNhd ℂ G (ball (center t) (5/2)) := by
  let U := ball (center t) (5/2)
  have hu : IsOpen U := isOpen_ball
  have hpow (x : ℝ) (hx : 0 < x) : Differentiable ℂ (fun z : ℂ => F z x) := by
    simp only [F, Complex.cpow_def_of_ne_zero (show (x : ℂ) ≠ 0 by exact_mod_cast hx.ne')]
    fun_prop
  have hC : Differentiable ℂ (fun _ : ℂ => (2 : ℂ)) := by fun_prop
  have hd (k : ℕ) : DifferentiableOn ℂ (fun z => block z (4*(k:ℝ)+1)) U := by
    let x := 4*(k:ℝ)+1
    have hx : 0 < x := by dsimp [x]; positivity
    exact (((hpow x hx).sub (hC.mul (hpow (x+1) (by linarith)))).add
      (hpow (x+2) (by linarith))).differentiableOn
  have hdG : DifferentiableOn ℂ G U := by
    apply Complex.differentiableOn_tsum_of_summable_norm
      (weight_mass.1.mul_left ((|t|+6)^2)) hd hu
    intro k s hs
    obtain ⟨hr, hn⟩ := disk_factors (ball_subset_closedBall hs)
    exact (strip_block_bound hr k).trans (mul_le_mul_of_nonneg_right hn
      (Real.rpow_nonneg (by positivity) _))
  intro z hz
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  have hev : ∀ᶠ w in 𝓝 z, w ∈ U := hu.mem_nhds hz
  exact hev.mono (fun w hw => hdG.differentiableAt (hu.mem_nhds hw))

theorem finite_regroup (f : ℕ → ℂ) (N : ℕ) :
    (∑ j ∈ Finset.range (4*N), f (j+1)) -
        3*(∑ j ∈ Finset.range (2*N), f (2*(j+1))) +
        2*(∑ j ∈ Finset.range N, f (4*(j+1))) =
      ∑ k ∈ Finset.range N, (f (4*k+1) - 2*f (4*k+2) + f (4*k+3)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [show 4*(n+1) = 4*n+1+1+1+1 by omega, show 2*(n+1) = 2*n+1+1 by omega]
    simp only [Finset.sum_range_succ]
    rw [show 2*(2*n+1) = 4*n+2 by omega,
      show 2*(2*n+1+1) = 4*n+4 by omega, show 4*(n+1) = 4*n+4 by omega]
    linear_combination ih

private def f (s : ℂ) (n : ℕ) : ℂ := (n : ℂ)^(-s)

private theorem f_mul (s : ℂ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    f s (m*n) = f s m * f s n := by
  have H (k : ℕ) (hk : 0 < k) : f s k = Complex.exp (((Real.log (k : ℝ) : ℝ) : ℂ) * (-s)) := by
    rw [f, Complex.cpow_def_of_ne_zero (by exact_mod_cast hk.ne'),
      Complex.ofReal_log (Nat.cast_nonneg k)]
    simp
  rw [H _ (Nat.mul_pos hm hn), H _ hm, H _ hn, Nat.cast_mul,
    Real.log_mul (by exact_mod_cast hm.ne') (by exact_mod_cast hn.ne'),
    Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem stretch (c : ℕ) (hc : 0 < c) : Tendsto (fun n : ℕ => c*n) atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro b
  refine ⟨b, fun n hn => hn.trans ?_⟩
  simpa using Nat.mul_le_mul_right n (show 1 ≤ c from hc)

private theorem dirichlet_limit {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, f s (j+1)) atTop (𝓝 (riemannZeta s)) := by
  have hZ : HasSum (f s) (riemannZeta s) := by
    rw [zeta_eq_tsum_one_div_nat_cpow hs]
    change HasSum (fun n : ℕ => (n : ℂ)^(-s)) _
    simpa only [Complex.cpow_neg, one_div] using
      (Complex.summable_one_div_nat_cpow.mpr hs).hasSum
  have h0 : s ≠ 0 := by
    intro he
    norm_num [he] at hs
  have hf0 : f s 0 = 0 := by simp [f, h0]
  have hT : Tendsto (fun n : ℕ => n+1) atTop atTop :=
    tendsto_atTop_atTop.mpr (fun b => ⟨b, fun n hn => by omega⟩)
  apply (hZ.tendsto_sum_nat.comp hT).congr
  intro n
  simp [Finset.sum_range_succ', hf0]

theorem identity_right {s : ℂ} (hs : 1 < s.re) : G s = multiplier s * riemannZeta s := by
  let Z := riemannZeta s
  have hZ := dirichlet_limit hs
  have hB := (series_bound (by linarith : -(1/2 : ℝ) ≤ s.re)).1.of_norm
  let P := fun n : ℕ => ∑ j ∈ Finset.range n, f s (j+1)
  have he (n : ℕ) :
      ∑ k ∈ Finset.range n, block s (4*(k : ℝ)+1) =
        P (4*n) - 3*(q s * P (2*n)) + 2*((q s * q s)*P n) := by
    have h₁ (k : ℕ) : block s (4*(k : ℝ)+1) =
        f s (4*k+1) - 2*f s (4*k+2) + f s (4*k+3) := by
      unfold block F f
      push_cast
      congr 1 <;> congr 1 <;> first | rfl | ring_nf
    have h₂ (j : ℕ) : f s (2*(j+1)) = q s * f s (j+1) := by
      simpa [f, q] using f_mul s (m := 2) (n := j+1) (by decide) (by omega)
    have h₄ (j : ℕ) : f s (4*(j+1)) = (q s * q s) * f s (j+1) := by
      rw [show 4*(j+1) = 2*(2*(j+1)) by omega, f_mul s (by decide) (by omega), h₂]
      simp [q, f, mul_assoc]
    simp_rw [h₁]
    rw [← finite_regroup]
    simp_rw [h₂, h₄]
    simp only [P, Finset.mul_sum]
  have hL : Tendsto (fun n => P (4*n) - 3*(q s * P (2*n)) + 2*((q s*q s)*P n))
      atTop (𝓝 (Z - 3*(q s*Z) + 2*((q s*q s)*Z))) :=
    ((hZ.comp (stretch 4 (by decide))).sub
      (((hZ.comp (stretch 2 (by decide))).const_mul (q s)).const_mul 3)).add
        ((hZ.const_mul (q s*q s)).const_mul 2)
  have hL' := hL.congr (fun n => (he n).symm)
  calc
    G s = _ := tendsto_nhds_unique hB.hasSum.tendsto_sum_nat hL'
    _ = _ := by unfold multiplier Z; ring

private theorem inv_sq_step (k : ℕ) :
    (1 : ℝ)/((k:ℝ)+3)^2 ≤ 1/((k:ℝ)+2) - 1/((k:ℝ)+3) := by
  have ha : 0 < (k : ℝ)+2 := by positivity
  have hb : 0 < (k : ℝ)+3 := by positivity
  field_simp
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

private theorem norm_center_term (t : ℝ) {j : ℕ} (hj : 0 < j) :
    ‖f (center t) j‖ = 1/(j : ℝ)^2 := by
  have he : (center t).re = 2 := by simp [center]
  have h : ‖((j : ℝ) : ℂ)^(-(center t))‖ = (j : ℝ)^(-((center t).re)) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hj), Complex.neg_re]
  simpa [f, he, Real.rpow_neg (Nat.cast_nonneg j), one_div] using h

private theorem center_partial (t : ℝ) (n : ℕ) :
    ‖(∑ j ∈ Finset.range n, f (center t) (j+3))‖ ≤ 1/2 - 1/((n:ℝ)+2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    refine (norm_add_le _ _).trans ?_
    have hn := norm_center_term t (j := n+3) (by omega)
    push_cast at hn
    rw [hn, show (n : ℝ)+1+2 = (n:ℝ)+3 by ring]
    linarith [inv_sq_step n]

theorem zeta_center_lower (t : ℝ) : 1/4 ≤ ‖riemannZeta (center t)‖ := by
  have hZ := dirichlet_limit (show 1 < (center t).re by norm_num [center])
  let P := fun n : ℕ => ∑ j ∈ Finset.range n, f (center t) (j+1)
  have he (n : ℕ) : P (n+2) = 1 + f (center t) 2 +
      ∑ j ∈ Finset.range n, f (center t) (j+3) := by
    unfold P
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp [f]
    ring
  have hb (n : ℕ) : 1/4 ≤ ‖P (n+2)‖ := by
    have hz : (1 : ℂ) = P (n+2) - (f (center t) 2 +
        ∑ j ∈ Finset.range n, f (center t) (j+3)) := by rw [he]; ring
    have ht := norm_sub_le (P (n+2)) (f (center t) 2 +
        ∑ j ∈ Finset.range n, f (center t) (j+3))
    rw [← hz, norm_one] at ht
    have h₂ : ‖f (center t) 2‖ = 1/4 := by
      convert norm_center_term t (j := 2) (by decide) using 1 <;> norm_num
    have ht' := norm_add_le (f (center t) 2) (∑ j ∈ Finset.range n, f (center t) (j+3))
    linarith [center_partial t n, show 0 ≤ 1/((n:ℝ)+2) by positivity]
  have hT : Tendsto (fun n : ℕ => n+2) atTop atTop :=
    tendsto_atTop_atTop.mpr (fun b => ⟨b, fun n hn => by omega⟩)
  exact ge_of_tendsto (hZ.comp hT).norm (Eventually.of_forall hb)

theorem center_lower (t : ℝ) : 3/32 ≤ ‖G (center t)‖ := by
  have hq : ‖q (center t)‖ = 1/4 := by
    have h := norm_center_term t (j := 2) (by decide)
    norm_num [q, f] at h ⊢
    exact h
  have h₁ : 3/4 ≤ ‖1-q (center t)‖ := by
    have h := norm_add_le (1-q (center t)) (q (center t))
    rw [sub_add_cancel, norm_one, hq] at h
    linarith
  have h₂ : 1/2 ≤ ‖1-2*q (center t)‖ := by
    have h := norm_add_le (1-2*q (center t)) (2*q (center t))
    rw [sub_add_cancel, norm_one, norm_mul, hq] at h
    norm_num at h
    linarith
  rw [identity_right (show 1 < (center t).re by norm_num [center]), multiplier, norm_mul, norm_mul]
  calc
    (3/32 : ℝ) = (3/4)*(1/2)*(1/4) := by norm_num
    _ ≤ _ := mul_le_mul (mul_le_mul h₁ h₂ (by norm_num) (norm_nonneg _)) (zeta_center_lower t)
      (by norm_num) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

theorem analytic_multiplier (s : ℂ) : AnalyticAt ℂ multiplier s := by
  unfold multiplier q
  simp only [Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0)]
  fun_prop

theorem analytic_zeta {s : ℂ} (hs : s ≠ 1) : AnalyticAt ℂ riemannZeta s := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  have he : ∀ᶠ z : ℂ in 𝓝 s, z ∈ ({1} : Set ℂ)ᶜ :=
    isClosed_singleton.isOpen_compl.mem_nhds hs
  exact he.mono (fun z hz => differentiableAt_riemannZeta hz)

theorem disk_eq (t : ℝ) (ht : 3 ≤ t) :
    EqOn G (fun z => multiplier z * riemannZeta z) (ball (center t) (5/2)) := by
  have hzeta : AnalyticOnNhd ℂ riemannZeta (ball (center t) (5/2)) := by
    intro z hz
    apply analytic_zeta
    rintro rfl
    have hd : ‖1 - center t‖ < 5/2 := by simpa only [mem_ball, dist_eq_norm] using hz
    have h := (Complex.abs_im_le_norm (1-center t)).trans_lt hd
    simp [center, abs_of_nonneg (by linarith : 0 ≤ t)] at h
    linarith
  apply (analytic_disk t).eqOn_of_preconnected_of_eventuallyEq
    (fun z hz => (analytic_multiplier z).mul (hzeta z hz))
    isPreconnected_ball (mem_ball_self (by norm_num : (0 : ℝ) < 5/2))
  have hr : ∀ᶠ z : ℂ in 𝓝 (center t), 1 < z.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show 1 < (center t).re by norm_num [center])
  exact hr.mono (fun z hz => identity_right hz)

theorem multiplier_ne_zero {s : ℂ} (h₀ : 0 < s.re) (h₁ : s.re < 1) :
    multiplier s ≠ 0 := by
  have hn : ‖q s‖ = (2 : ℝ)^(-s.re) := by
    calc
      ‖q s‖ = ‖((2 : ℝ) : ℂ)^(-s)‖ := by norm_num [q]
      _ = _ := by rw [Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2),
        Complex.neg_re]
  have hh : ‖q s‖ < 1 := by
    rw [hn]
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (show -s.re < 0 by linarith)
  have hl : (1/2 : ℝ) < ‖q s‖ := by
    rw [hn]
    convert Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (show (-1 : ℝ) < -s.re by linarith) using 1 <;> norm_num
  apply mul_ne_zero
  · apply sub_ne_zero.mpr
    intro he
    rw [← he, norm_one] at hh
    exact lt_irrefl _ hh
  · apply sub_ne_zero.mpr
    intro he
    have he' := congrArg (fun z : ℂ => ‖z‖) he
    simp only [norm_one, norm_mul] at he'
    norm_num at he'
    linarith

theorem slab_in_inner {t : ℝ} {z : ℂ} (hz : IsNontrivialZero z)
    (hslab : |z.im - t| ≤ 1/2) : z ∈ closedBall (center t) (33/16) := by
  obtain ⟨_, h₀, h₁⟩ := hz
  have hRe : (z.re - 2)^2 ≤ 4 := by
    nlinarith [mul_nonneg h₀.le (show 0 ≤ 4-z.re by linarith)]
  have hIm : (z.im - t)^2 ≤ (1/2 : ℝ)^2 := by
    nlinarith only [sq_abs (z.im-t), mul_self_le_mul_self (abs_nonneg _) hslab]
  rw [mem_closedBall, dist_eq_norm]
  have hsq := Complex.sq_norm (z-center t)
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hsq
  have hr : (center t).re = 2 := by simp [center]
  have hi : (center t).im = t := by simp [center]
  rw [hr, hi] at hsq
  nlinarith only [hRe, hIm, hsq, norm_nonneg (z-center t)]

private theorem transfer_order {t : ℝ} (ht : 3 ≤ t) {z : ℂ}
    (hz : z ∈ ball (center t) (5/2)) (hzero : IsNontrivialZero z)
    {k : ℕ} (hk : analyticOrderAt G z = (k : ℕ∞)) :
    analyticOrderAt riemannZeta z = (k : ℕ∞) := by
  obtain ⟨g, hg, hg₀, he⟩ := ((analytic_disk t z hz).analyticOrderAt_eq_natCast).mp hk
  have hu := multiplier_ne_zero hzero.2.1 hzero.2.2
  have hn : z ≠ 1 := by
    intro h
    have := hzero.2.2
    simpa [h] using this
  apply (analytic_zeta hn).analyticOrderAt_eq_natCast.mpr
  refine ⟨fun w => g w / multiplier w, hg.div (analytic_multiplier z) hu,
    div_ne_zero hg₀ hu, ?_⟩
  have hU : ∀ᶠ w in 𝓝 z, w ∈ ball (center t) (5/2) := isOpen_ball.mem_nhds hz
  have hV : ∀ᶠ w in 𝓝 z, multiplier w ≠ 0 :=
    (analytic_multiplier z).continuousAt.eventually_ne hu
  filter_upwards [he, hU, hV] with w hew hw hw'
  have hid := disk_eq t ht hw
  change G w = multiplier w * riemannZeta w at hid
  simp only [smul_eq_mul] at hew ⊢
  calc
    riemannZeta w = G w / multiplier w := (eq_div_iff hw').mpr (by rw [hid]; ring)
    _ = _ := by rw [hew]; ring

theorem weighted_slab {t : ℝ} (ht : 3 ≤ t) (S : Finset ℂ)
    (hS : ∀ z ∈ S, IsNontrivialZero z ∧ |z.im-t| ≤ 1/2) :
    (∑ z ∈ S, (zetaZeroOrder z : ℝ)) * Real.log (6/5) ≤
      Real.log 16 + 2*Real.log (|t|+6) := by
  classical
  let c := center t
  let R : ℝ := 99/40
  let M : ℝ := (3/2)*(|t|+6)^2
  have hR : 0 ≤ R := by norm_num [R]
  have hU {z : ℂ} (hz : z ∈ closedBall c R) : z ∈ ball (center t) (5/2) :=
    lt_of_le_of_lt (mem_closedBall.mp hz) (by norm_num [R])
  have hf : AnalyticOnNhd ℂ G (closedBall c R) := fun z hz => analytic_disk t z (hU hz)
  have hcR : c ∈ closedBall c R := mem_closedBall_self hR
  have hc : G c ≠ 0 := by
    have h := center_lower t
    change 3/32 ≤ ‖G c‖ at h
    intro he
    norm_num [he] at h
  let d := MeromorphicOn.divisor G (closedBall c R)
  let w := fun z : ℂ => (d z : ℝ) * Real.log (R * ‖c-z‖⁻¹)
  have hfin := d.finiteSupport (isCompact_closedBall c R)
  let A := hfin.toFinset
  have hA (z : ℂ) : z ∈ A ↔ d z ≠ 0 := hfin.mem_toFinset
  have hb (z : ℂ) (hz : z ∈ A) : z ∈ closedBall c R :=
    d.supportWithinDomain ((hA z).mp hz)
  have hd {z : ℂ} {r : ℝ} (hz : z ∈ closedBall c r) : ‖c-z‖ ≤ r := by
    rw [← dist_eq_norm, dist_comm]
    exact hz
  have ratio {z : ℂ} (hz : z ≠ c) {L : ℝ} (h : L*‖c-z‖ ≤ R) :
      L ≤ R * ‖c-z‖⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hz.symm))).mpr h
  have hInner {z : ℂ} (hz : z ∈ S) : z ∈ closedBall c (33/16) :=
    slab_in_inner (hS z hz).1 (hS z hz).2
  have hOuter {z : ℂ} (hz : z ∈ S) : z ∈ closedBall c R :=
    closedBall_subset_closedBall (by norm_num [R] : (33/16 : ℝ) ≤ R) (hInner hz)
  have hroot {z : ℂ} (hz : z ∈ S) : G z = 0 := by
    have he := disk_eq t ht (hU (hOuter hz))
    simpa [(hS z hz).1.1] using he
  have hsub : S ⊆ A := by
    intro z hz
    obtain ⟨k, hk, hpos⟩ := EtaCrossings.divisor_nat_on_disk hf hcR hc (hOuter hz)
    apply (hA z).mpr
    change MeromorphicOn.divisor G (closedBall c R) z ≠ 0
    rw [hk]
    exact_mod_cast (show k ≠ 0 by have := hpos (hroot hz); omega)
  have heq {z : ℂ} (hz : z ∈ S) : (d z : ℝ) = (zetaZeroOrder z : ℝ) := by
    have hnt : analyticOrderAt G z ≠ ⊤ := by
      intro hh
      exact hc (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_closedBall (hOuter hz) (analyticOrderAt_eq_top.mp hh) hcR)
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℕ∞) = analyticOrderAt G z :=
      WithTop.ne_top_iff_exists.mp hnt
    have hd' : d z = (k : ℤ) := by
      change MeromorphicOn.divisor G (closedBall c R) z = _
      rw [hf.meromorphicOn.divisor_apply (hOuter hz),
        (hf z (hOuter hz)).meromorphicOrderAt_eq, ← hk]
      rfl
    have ho := transfer_order ht (hU (hOuter hz)) (hS z hz).1 hk.symm
    simp [hd', zetaZeroOrder, ho]
  have hlow (z : ℂ) (hz : z ∈ S) :
      (zetaZeroOrder z : ℝ)*Real.log (6/5) ≤ w z := by
    have hne : z ≠ c := fun he => hc (he ▸ hroot hz)
    have hrat : 6/5 ≤ R*‖c-z‖⁻¹ := ratio hne (by dsimp [R]; linarith [hd (hInner hz)])
    dsimp only [w]
    rw [heq hz]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hrat) (Nat.cast_nonneg _)
  have hnon (z : ℂ) (hz : z ∈ A) : 0 ≤ w z := by
    by_cases he : z = c
    · simp [w, he]
    obtain ⟨k, hk, _⟩ := EtaCrossings.divisor_nat_on_disk hf hcR hc (hb z hz)
    have hD : 0 ≤ d z := by change 0 ≤ MeromorphicOn.divisor _ _ _; rw [hk]; positivity
    exact mul_nonneg (by exact_mod_cast hD)
      (Real.log_nonneg (ratio he (by simpa using hd (hb z hz))))
  have hcount : (∑ z ∈ S, (zetaZeroOrder z : ℝ))*Real.log (6/5) ≤ ∑ᶠ z, w z := by
    rw [finsum_eq_sum_of_support_subset w (s := A) (by
      intro z hz
      apply (hA z).mpr
      intro he
      exact hz (by simp [w, he])), Finset.sum_mul]
    exact (Finset.sum_le_sum hlow).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun z hz _ => hnon z hz))
  have ha := abs_of_nonneg hR
  have hf' : AnalyticOnNhd ℂ G (closedBall c |R|) := by rwa [ha]
  have hj := hf'.circleAverage_log_norm (R := R) hc
  rw [ha] at hj
  change Real.circleAverage (fun z => Real.log ‖G z‖) c R =
    (∑ᶠ z, w z) + Real.log ‖G c‖ at hj
  have hi : CircleIntegrable (fun z => Real.log ‖G z‖) c R := by
    apply MeromorphicOn.circleIntegrable_log_norm
    rw [ha]
    intro z hz
    exact hf.meromorphicOn z (mem_sphere.mp hz).le
  have hM : 1 ≤ M := by
    dsimp [M]
    nlinarith [abs_nonneg t, sq_nonneg (|t|)]
  have hu : Real.circleAverage (fun z => Real.log ‖G z‖) c R ≤ Real.log M := by
    rw [← Real.circleAverage_const (Real.log M) c R]
    apply Real.circleAverage_mono hi (ContinuousOn.circleIntegrable hR continuousOn_const)
    intro z hz
    rw [ha] at hz
    by_cases he : G z = 0
    · simpa [he] using Real.log_nonneg hM
    · exact Real.log_le_log (norm_pos_iff.mpr he) (outer_disk_bound
        (ball_subset_closedBall (hU (mem_closedBall.mpr (mem_sphere.mp hz).le))))
  rw [hj] at hu
  have hl : Real.log (3/32) ≤ Real.log ‖G c‖ :=
    Real.log_le_log (by norm_num) (center_lower t)
  calc
    _ ≤ Real.log M - Real.log (3/32) := by linarith
    _ = _ := by
      rw [← Real.log_div (by linarith : M ≠ 0) (by norm_num),
        show M/(3/32) = 16*(|t|+6)^2 by dsimp [M]; ring,
        Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      norm_num

private theorem log_margin : 2 < 11 * Real.log (6/5) := by
  have h : Real.exp 1 < 27183/10000 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h' := mul_self_lt_mul_self (Real.exp_pos 1).le h
  have hp : (Real.exp 1)^2 < (6/5 : ℝ)^11 := by
    calc
      _ < (27183/10000 : ℝ)^2 := by simpa only [pow_two] using h'
      _ < _ := by norm_num
  have hh := Real.log_lt_log (by positivity) hp
  rw [Real.log_pow, Real.log_exp, Real.log_pow] at hh
  simpa using hh

private def mass (S : Finset ℂ) := ∑ z ∈ S, (zetaZeroOrder z : ℝ)

private theorem count_from_support {T : ℝ} (S : Finset ℂ)
    (hs : Function.support ((nontrivialZerosUpTo T).indicator zetaZeroOrder) ⊆ (S : Set ℂ))
    (hm : ∀ z ∈ S, z ∈ nontrivialZerosUpTo T) : (zeroCount T : ℝ) = mass S := by
  rw [zeroCount, finsum_mem_def, finsum_eq_sum_of_support_subset _ hs, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro z hz
  rw [Set.indicator_of_mem (hm z hz)]

theorem count_bound {T : ℝ} (hT : 12 ≤ T) :
    (zeroCount T : ℝ)*Real.log (6/5) ≤ (zeroCount 3 : ℝ)*Real.log (6/5) +
      T * (Real.log 16 + 2*Real.log 2 + 2*Real.log T) := by
  classical
  let L := Real.log (6/5)
  let B := Real.log 16 + 2*Real.log 2 + 2*Real.log T
  have hB : 0 ≤ B := by
    dsimp [B]
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 16),
      Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2), Real.log_nonneg (by linarith : 1 ≤ T)]
  have hL : 0 ≤ L := Real.log_nonneg (by norm_num)
  let g := (nontrivialZerosUpTo T).indicator zetaZeroOrder
  by_cases hf : (Function.support g).Finite
  · let A := hf.toFinset
    have hA (z : ℂ) : z ∈ A ↔ g z ≠ 0 := hf.mem_toFinset
    have hm (z : ℂ) (hz : z ∈ A) : z ∈ nontrivialZerosUpTo T := by
      by_contra he
      exact (hA z).mp hz (by simp [g, Set.indicator, he])
    have hN := count_from_support A (fun z hz => (hA z).mpr hz) hm
    let cut := fun n : ℕ => A.filter (fun z => z.im ≤ (n:ℝ)+3)
    let step := fun n : ℕ => A.filter (fun z => (n:ℝ)+3 < z.im ∧ z.im ≤ (n:ℝ)+1+3)
    have h₃ : (zeroCount 3 : ℝ) = mass (cut 0) := by
      apply count_from_support
      · intro z hz
        change (nontrivialZerosUpTo 3).indicator zetaZeroOrder z ≠ 0 at hz
        have hmem : z ∈ nontrivialZerosUpTo 3 := by
          by_contra he
          exact hz (by simp [Set.indicator, he])
        have hmemT : z ∈ nontrivialZerosUpTo T := ⟨hmem.1, hmem.2.1, by linarith [hmem.2.2]⟩
        have hgz : g z ≠ 0 := by simpa [g, Set.indicator, hmem, hmemT] using hz
        exact Finset.mem_filter.mpr ⟨(hA z).mpr hgz, by simpa using hmem.2.2⟩
      · intro z hz
        obtain ⟨hzA, hle⟩ := Finset.mem_filter.mp (show z ∈ A.filter _ from hz)
        exact ⟨(hm z hzA).1, (hm z hzA).2.1, by simpa using hle⟩
    have hpart (n : ℕ) : mass (cut (n+1)) = mass (cut n) + mass (step n) := by
      simp only [mass, cut, step, Finset.sum_filter, Nat.cast_succ, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : z.im ≤ (n:ℝ)+3
      · have hz' : z.im ≤ (n:ℝ)+1+3 := by linarith
        simp [hz, hz', not_lt.mpr hz]
      · simp [hz, lt_of_not_ge hz]
    have hstep (n : ℕ) (hn : (n:ℝ) ≤ T) : mass (step n)*L ≤ B := by
      let t := (n:ℝ)+7/2
      have ht : 3 ≤ t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hsl := weighted_slab ht (step n) (by
        intro z hz
        change z ∈ A.filter (fun z => (n:ℝ)+3 < z.im ∧ z.im ≤ (n:ℝ)+1+3) at hz
        obtain ⟨ha, hl, hr⟩ := Finset.mem_filter.mp hz
        refine ⟨(hm z ha).1, abs_le.mpr ⟨?_, ?_⟩⟩ <;> dsimp [t] <;> linarith)
      have hrat : |t|+6 ≤ 2*T := by rw [abs_of_nonneg (by linarith : 0 ≤ t)]; dsimp [t]; linarith
      have hlog := Real.log_le_log (by positivity) hrat
      rw [Real.log_mul (by norm_num) (by linarith : T ≠ 0)] at hlog
      change (∑ z ∈ step n, (zetaZeroOrder z : ℝ))*Real.log (6/5) ≤
        Real.log 16 + 2*Real.log 2 + 2*Real.log T
      linarith only [hsl, hlog]
    have hi (n : ℕ) (hn : (n:ℝ) ≤ T) :
        mass (cut n)*L ≤ mass (cut 0)*L + (n:ℝ)*B := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ] at hn ⊢
        have h := ih (by linarith)
        rw [hpart, add_mul]
        linarith only [h, hstep n (by linarith)]
    have hc : cut ⌊T⌋₊ = A := by
      ext z
      simp only [cut, Finset.mem_filter, and_iff_left_iff_imp]
      intro hz
      linarith [(hm z hz).2.2, Nat.lt_floor_add_one T]
    have hfin := hi ⌊T⌋₊ (Nat.floor_le (by linarith))
    rw [hc, ← hN, ← h₃] at hfin
    exact hfin.trans (add_le_add_left (mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith)) hB) _)
  · have hz : zeroCount T = 0 := by
      rw [zeroCount, finsum_mem_def]
      exact finsum_of_not_hasFiniteSupport hf
    change (zeroCount T : ℝ)*L ≤ (zeroCount 3 : ℝ)*L + T*B
    rw [hz, Nat.cast_zero, zero_mul]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hL) (mul_nonneg (by linarith) hB)

theorem eventual_denominator :
    ∀ᶠ T : ℝ in atTop, (zeroCount T : ℝ) ≤ 11*T*Real.log T := by
  let L := Real.log (6/5)
  let C := Real.log 16 + 2*Real.log 2
  let K := (zeroCount 3 : ℝ)*L + C
  have hδ : 0 < 11*L-2 := sub_pos.mpr log_margin
  have hL : 0 < L := Real.log_pos (by norm_num)
  have he := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (K/(11*L-2)))
  filter_upwards [he, eventually_ge_atTop (12 : ℝ)] with T ht hT
  have hK : K ≤ Real.log T * (11*L-2) := (div_le_iff₀ hδ).mp ht
  have ha : 0 ≤ (zeroCount 3 : ℝ)*L := mul_nonneg (Nat.cast_nonneg _) hL.le
  have hlow := mul_le_mul_of_nonneg_left (show 1 ≤ T by linarith) ha
  have hl := mul_le_mul_of_nonneg_left hK (show 0 ≤ T by linarith)
  have hc := count_bound hT
  change (zeroCount T : ℝ)*L ≤ (zeroCount 3 : ℝ)*L + T*(C + 2*Real.log T) at hc
  apply (le_of_mul_le_mul_right ?_ hL : (zeroCount T : ℝ) ≤ 11*T*Real.log T)
  dsimp only [K] at hl
  nlinarith only [hl, hlow, hc]

end
end PeriodFour



end Problem
