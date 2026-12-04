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

namespace GlobalCircle

open Complex Set Metric Filter Topology MeasureTheory

noncomputable section

def pairProduct (s : Finset ℂ) (m : ℂ → ℕ) (z : ℂ) : ℂ :=
  ∏ a ∈ s, (z^2 - a^2)^(m a)

private theorem analytic_product (s : Finset ℂ) (m : ℂ → ℕ) (z : ℂ) :
    AnalyticAt ℂ (pairProduct s m) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show pairProduct ∅ m = fun _ => 1 by funext w; simp [pairProduct]]
    exact analyticAt_const
  | insert a s ha ih =>
    have h : AnalyticAt ℂ (fun w : ℂ => (w^2-a^2)^(m a)) z :=
      (((analyticAt_id.pow 2).sub analyticAt_const).pow _)
    rw [show pairProduct (insert a s) m =
      (fun w : ℂ => (w^2-a^2)^(m a)) * pairProduct s m by
        funext w; simp [pairProduct, ha]]
    exact h.mul ih

theorem pairProduct_punctured (s : Finset ℂ) (m : ℂ → ℕ) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, pairProduct s m w ≠ 0 := by
  classical
  have avoid (a : ℂ) : ∀ᶠ w in 𝓝[≠] z, w ≠ a := by
    by_cases h : a = z
    · subst a
      exact self_mem_nhdsWithin
    · have h' : ∀ᶠ w in 𝓝 z, w ≠ a :=
        isOpen_compl_singleton.mem_nhds (show z ∈ ({a} : Set ℂ)ᶜ from Ne.symm h)
      exact h'.filter_mono nhdsWithin_le_nhds
  induction s using Finset.induction_on with
  | empty => simp [pairProduct]
  | insert a s ha ih =>
    filter_upwards [avoid a, avoid (-a), ih] with w h₁ h₂ hp
    rw [pairProduct, Finset.prod_insert ha]
    apply mul_ne_zero _ hp
    apply pow_ne_zero
    rw [show w^2 - a^2 = (w-a)*(w+a) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr h₁) (fun he => h₂ (by linear_combination he))

theorem global_quotient {X P : ℂ → ℂ}
    (hP : ∀ z, ∀ᶠ w in 𝓝[≠] z, P w ≠ 0)
    (hlocal : ∀ z, ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧
      ∀ᶠ w in 𝓝 z, X w = P w * g w) :
    ∃ G : ℂ → ℂ, (∀ z, AnalyticAt ℂ G z) ∧ ∀ z, X z = P z * G z := by
  classical
  choose g hg he using hlocal
  let G := fun z : ℂ => g z z
  have hval (z : ℂ) : X z = P z * G z := (he z).self_of_nhds
  refine ⟨G, ?_, hval⟩
  intro z
  apply (hg z).congr
  have hp : ∀ᶠ w in 𝓝[≠] z, g z w = G w := by
    filter_upwards [hP z, (he z).filter_mono nhdsWithin_le_nhds] with w hw hew
    exact mul_left_cancel₀ hw (hew.symm.trans (hval w))
  filter_upwards [eventually_nhdsWithin_iff.mp hp] with w hw
  by_cases h : w = z
  · subst w
    rfl
  · exact hw h

def HasFactor (F : ℂ → ℂ) (z : ℂ) (m : ℕ) : Prop :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ ∀ᶠ w in 𝓝 z, F w = (w-z)^m * g w

private theorem factor_reflect {F : ℂ → ℂ} {a : ℂ} {m : ℕ}
    (he : ∀ w, F (-w) = F w) (hf : HasFactor F a m) : HasFactor F (-a) m := by
  obtain ⟨g, hg, hfg⟩ := hf
  have hn : AnalyticAt ℂ (fun w : ℂ => -w) (-a) := analyticAt_id.neg
  have hg' : AnalyticAt ℂ g (-(-a)) := by simpa using hg
  have hc : AnalyticAt ℂ (fun w : ℂ => g (-w)) (-a) := hg'.comp hn
  refine ⟨fun w => (-1)^m * g (-w), analyticAt_const.mul hc, ?_⟩
  have ht : Tendsto (fun w : ℂ => -w) (𝓝 (-a)) (𝓝 a) := by
    simpa using hn.continuousAt.tendsto
  filter_upwards [ht.eventually hfg] with w hw
  change F (-w) = (-w-a)^m * g (-w) at hw
  rw [← he w, hw, show -w-a = (-1)*(w- -a) by ring, mul_pow]
  ring

private theorem eq_or_neg_of_sq {x y : ℂ} (h : x^2 = y^2) : x = y ∨ x = -y := by
  have hp : (x-y)*(x+y) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hp with he | he
  · exact Or.inl (sub_eq_zero.mp he)
  · exact Or.inr (by linear_combination he)

theorem divide_pairs (s : Finset ℂ) (m : ℂ → ℕ) {F : ℂ → ℂ}
    (hF : ∀ z, AnalyticAt ℂ F z) (he : ∀ z, F (-z) = F z)
    (hpos : ∀ a ∈ s, 0 < a.im) (hfac : ∀ a ∈ s, HasFactor F a (m a)) :
    ∃ G : ℂ → ℂ, (∀ z, AnalyticAt ℂ G z) ∧ ∀ z, F z = pairProduct s m z * G z := by
  classical
  apply global_quotient (pairProduct_punctured s m)
  intro z
  by_cases hex : ∃ a ∈ s, z^2 = a^2
  · obtain ⟨a, ha, hsq⟩ := hex
    have hor := eq_or_neg_of_sq hsq
    have hff : HasFactor F z (m a) := hor.elim
      (fun h => h ▸ hfac a ha) (fun h => h ▸ factor_reflect he (hfac a ha))
    obtain ⟨g, hg, hfg⟩ := hff
    let D : ℂ → ℂ := fun w => (w+z)^(m a) * pairProduct (s.erase a) m w
    have hd : AnalyticAt ℂ D z :=
      (((analyticAt_id.add analyticAt_const).pow _).mul (analytic_product _ _ _))
    have hz : z ≠ 0 := by
      intro h
      have hp := hpos a ha
      rcases hor with e | e <;> rw [h] at e <;>
        have hh := congrArg Complex.im e <;> simp at hh <;> linarith
    have hu : D z ≠ 0 := by
      apply mul_ne_zero (pow_ne_zero _ (fun h => hz (by linear_combination h / 2)))
      apply Finset.prod_ne_zero_iff.mpr
      intro b hb
      obtain ⟨hne, hbs⟩ := Finset.mem_erase.mp hb
      apply pow_ne_zero
      intro h
      have hba := eq_or_neg_of_sq ((sub_eq_zero.mp h).symm.trans hsq)
      rcases hba with e | e
      · exact hne e
      · have hbpos := hpos b hbs
        have hapos := hpos a ha
        rw [e, Complex.neg_im] at hbpos
        linarith
    have hid (w : ℂ) : pairProduct s m w = (w-z)^(m a)*D w := by
      have hp := Finset.mul_prod_erase s (fun b : ℂ => (w^2-b^2)^(m b)) ha
      change (∏ b ∈ s, (w^2-b^2)^(m b)) = _
      rw [← hp, ← hsq, show w^2-z^2 = (w-z)*(w+z) by ring, mul_pow]
      dsimp [D, pairProduct]
      ring
    refine ⟨fun w => g w / D w, hg.div hd hu, ?_⟩
    filter_upwards [hfg, hd.continuousAt.eventually_ne hu] with w hw hn
    rw [hw, hid]
    field_simp [hn]
  · have hn : pairProduct s m z ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro a ha
      exact pow_ne_zero _ (sub_ne_zero.mpr (fun h => hex ⟨a, ha, h⟩))
    have hp := analytic_product s m z
    refine ⟨fun w => F w / pairProduct s m w, (hF z).div hp hn, ?_⟩
    filter_upwards [hp.continuousAt.eventually_ne hn] with w hw
    field_simp [hw]

private theorem norm_pairProduct (s : Finset ℂ) (m : ℂ → ℕ) (z : ℂ) :
    ‖pairProduct s m z‖ = ∏ a ∈ s, ‖z^2 - a^2‖^(m a) := by
  classical
  unfold pairProduct
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp only [Finset.prod_insert ha, norm_mul, norm_pow, ih]

private theorem prod_const_pow (s : Finset ℂ) (m : ℂ → ℕ) (b : ℝ) :
    (∏ a ∈ s, b^(m a)) = b^(∑ a ∈ s, m a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp only [Finset.prod_insert ha, Finset.sum_insert ha, ih, pow_add]

private theorem prod_mono (s : Finset ℂ) (f g : ℂ → ℝ)
    (hf : ∀ a ∈ s, 0 ≤ f a) (hfg : ∀ a ∈ s, f a ≤ g a) :
    (∏ a ∈ s, f a) ≤ ∏ a ∈ s, g a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h₁ (x : ℂ) (hx : x ∈ s) := hf x (Finset.mem_insert_of_mem hx)
    have h₂ (x : ℂ) (hx : x ∈ s) := hfg x (Finset.mem_insert_of_mem hx)
    have h₃ := hfg a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul h₃ (ih h₁ h₂) (Finset.prod_nonneg h₁)
      ((hf a (Finset.mem_insert_self a s)).trans h₃)

private theorem norm_half : ‖(1/2 : ℂ)‖ = (1/2 : ℝ) := by norm_num [norm_div]

theorem boundary_lower (s : Finset ℂ) (m : ℂ → ℕ) {R : ℝ}
    (ha : ∀ a ∈ s, ‖a‖ ≤ R) {z : ℂ} (hz : ‖z‖ = 3*R) :
    (8*R^2)^(∑ a ∈ s, m a) ≤ ‖pairProduct s m z‖ := by
  rw [← prod_const_pow s m, norm_pairProduct]
  apply prod_mono
  · intro a _
    positivity
  · intro a has
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have ht := norm_sub_norm_le (z^2) (a^2)
    simp only [norm_pow, hz] at ht
    nlinarith only [ht, mul_self_le_mul_self (norm_nonneg a) (ha a has)]

theorem base_upper (s : Finset ℂ) (m : ℂ → ℕ) {R : ℝ}
    (ha : ∀ a ∈ s, ‖a‖ ≤ R) :
    ‖pairProduct s m (1/2)‖ ≤ (R^2 + 1/4)^(∑ a ∈ s, m a) := by
  rw [← prod_const_pow s m, norm_pairProduct]
  apply prod_mono
  · intro a _
    exact pow_nonneg (norm_nonneg _) _
  · intro a has
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
    have ht := norm_sub_le ((1/2 : ℂ)^2) (a^2)
    simp only [norm_pow, norm_half] at ht
    nlinarith only [ht, mul_self_le_mul_self (norm_nonneg a) (ha a has)]

private theorem bound_inside_circle {g : ℂ → ℂ} {r C : ℝ} {w : ℂ}
    (hg : ∀ z, AnalyticAt ℂ g z)
    (hb : ∀ z ∈ sphere (0 : ℂ) r, ‖g z‖ ≤ C)
    (hw : w ∈ ball (0 : ℂ) r) : ‖g w‖ ≤ C := by
  have hdiff : Differentiable ℂ g := fun z => (hg z).differentiableAt
  have hd : DiffContOnCl ℂ g (ball (0 : ℂ) r) :=
    ⟨hdiff.differentiableOn, hdiff.continuous.continuousOn⟩
  have hsub : closure (ball (0 : ℂ) r) ⊆ closedBall 0 r :=
    closure_minimal ball_subset_closedBall isClosed_closedBall
  apply norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd _ (subset_closure hw)
  intro z hz
  apply hb
  rw [frontier, isOpen_ball.interior_eq] at hz
  exact mem_sphere.mpr (le_antisymm (mem_closedBall.mp (hsub hz.1))
    (le_of_not_gt (fun h => hz.2 (mem_ball.mpr h))))

theorem paired_product_log_bound (s : Finset ℂ) (m : ℂ → ℕ)
    {X G : ℂ → ℂ} {R M : ℝ} (hR : 1 ≤ R)
    (ha : ∀ a ∈ s, ‖a‖ ≤ R) (hG : ∀ z, AnalyticAt ℂ G z)
    (hX : ∀ z, X z = pairProduct s m z * G z) (hbase : X (1/2) = 1)
    (hcirc : ∀ z ∈ sphere (0 : ℂ) (3*R), ‖X z‖ ≤ M) :
    ((∑ a ∈ s, m a : ℕ) : ℝ) * Real.log (8*R^2 / (R^2 + 1/4)) ≤ Real.log M := by
  let n : ℕ := ∑ a ∈ s, m a
  let L : ℝ := 8*R^2
  let U : ℝ := R^2 + 1/4
  have hL : 0 < L := by dsimp [L]; positivity
  have hU : 0 < U := by dsimp [U]; positivity
  have hcircle (z : ℂ) (hz : z ∈ sphere (0 : ℂ) (3*R)) : ‖G z‖ ≤ M/L^n := by
    apply (le_div_iff₀ (pow_pos hL n)).mpr
    have hn : ‖z‖ = 3*R := by simpa only [mem_sphere, dist_zero_right] using hz
    calc
      ‖G z‖ * L^n ≤ ‖G z‖ * ‖pairProduct s m z‖ :=
        mul_le_mul_of_nonneg_left (boundary_lower s m ha hn) (norm_nonneg _)
      _ = ‖X z‖ := by rw [hX z, norm_mul, mul_comm]
      _ ≤ M := hcirc z hz
  have hw : (1/2 : ℂ) ∈ ball (0 : ℂ) (3*R) := by
    rw [mem_ball, dist_zero_right, norm_half]
    linarith
  have hg := bound_inside_circle hG hcircle hw
  have hprod : 1 ≤ U^n * (M/L^n) := calc
    (1 : ℝ) = ‖X (1/2)‖ := by rw [hbase, norm_one]
    _ = ‖pairProduct s m (1/2)‖ * ‖G (1/2)‖ := by rw [hX (1/2), norm_mul]
    _ ≤ U^n * (M/L^n) :=
      mul_le_mul (base_upper s m ha) hg (norm_nonneg _) (pow_nonneg hU.le _)
  have hm : (L/U)^n ≤ M := by
    rw [div_pow, div_le_iff₀ (pow_pos hU n)]
    have h : 1 ≤ (U^n * M)/L^n := by simpa only [mul_div_assoc] using hprod
    simpa only [one_mul, mul_comm (U^n) M] using (le_div_iff₀ (pow_pos hL n)).mp h
  simpa only [Real.log_pow] using Real.log_le_log (pow_pos (div_pos hL hU) n) hm

def X (z : ℂ) : ℂ :=
  1 + ((1/2 + z) * (1/2 + z - 1)) * completedRiemannZeta₀ (1/2 + z)

theorem X_base : X (1/2) = 1 := by norm_num [X]

theorem X_analytic (z : ℂ) : AnalyticAt ℂ X z := by
  have hs : AnalyticAt ℂ (fun w : ℂ => 1/2+w) z := analyticAt_const.add analyticAt_id
  have hc : AnalyticAt ℂ (fun w : ℂ => completedRiemannZeta₀ (1/2+w)) z := by
    change AnalyticAt ℂ (completedRiemannZeta₀ ∘ (fun w : ℂ => 1/2+w)) z
    apply AnalyticAt.comp
    · exact Complex.analyticAt_iff_eventually_differentiableAt.mpr
        (Eventually.of_forall differentiable_completedZeta₀)
    · exact hs
  exact analyticAt_const.add ((hs.mul (hs.sub analyticAt_const)).mul hc)

theorem X_even (z : ℂ) : X (-z) = X z := by
  unfold X
  rw [show 1/2 + -z = 1 - (1/2 + z) by ring, completedRiemannZeta₀_one_sub]
  ring

private theorem analytic_hasFactor {f : ℂ → ℂ} {ρ : ℂ} (hf : AnalyticAt ℂ f ρ) :
    HasFactor f ρ (analyticOrderAt f ρ).toNat := by
  by_cases ht : analyticOrderAt f ρ = ⊤
  · exact ⟨f, hf, by simp [ht]⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℕ∞) = analyticOrderAt f ρ :=
    WithTop.ne_top_iff_exists.mp ht
  obtain ⟨g, hg, _, he⟩ := hf.analyticOrderAt_eq_natCast.mp hk.symm
  exact ⟨g, hg, by simpa only [← hk, ENat.toNat_natCast, smul_eq_mul] using he⟩

private theorem factor_shift_mul {F f U : ℂ → ℂ} {a : ℂ} {m : ℕ}
    (hf : HasFactor f (1/2+a) m) (hu : AnalyticAt ℂ U a)
    (he : ∀ᶠ w in 𝓝 a, F w = U w * f (1/2+w)) : HasFactor F a m := by
  obtain ⟨g, hg, hfg⟩ := hf
  have hs : AnalyticAt ℂ (fun w : ℂ => 1/2+w) a := analyticAt_const.add analyticAt_id
  have hc : AnalyticAt ℂ (fun w : ℂ => g (1/2+w)) a := hg.comp hs
  refine ⟨_, hu.mul hc, ?_⟩
  filter_upwards [he, hs.continuousAt.tendsto.eventually hfg] with w hw hw'
  change f (1/2+w) = (1/2+w-(1/2+a))^m*g (1/2+w) at hw'
  rw [hw, hw', show 1/2+w-(1/2+a) = w-a by ring]
  change _ = _ * (U w * g (1/2+w))
  ring

private theorem gammaR_analytic {s : ℂ} (hs : 0 < s.re) : AnalyticAt ℂ Gammaℝ s := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  have hev : ∀ᶠ y : ℂ in 𝓝 s, 0 < y.re :=
    Complex.continuous_re.continuousAt.tendsto.eventually (lt_mem_nhds hs)
  filter_upwards [hev] with y hy
  have hy2 : 0 < (y/2).re := by
    first | simpa using half_pos hy | norm_num [Complex.div_re, Complex.normSq_apply] <;> linarith
  have hn (n : ℕ) : y/2 ≠ -(n : ℂ) := by
    intro he
    rw [he] at hy2
    have hneg : (n : ℝ) < 0 := by simpa using hy2
    exact (not_lt_of_ge (Nat.cast_nonneg n)) hneg
  have hgamma : DifferentiableAt ℂ Gamma (y/2) := by
    first | exact differentiableAt_Gamma _ hn | exact differentiableAt_Gamma hn | exact?
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hsl : (Real.pi : ℂ) ∈ Complex.slitPlane := Or.inl Real.pi_pos
  unfold Complex.Gammaℝ
  apply DifferentiableAt.mul
  · first
    | fun_prop (disch := assumption)
    | simp only [Complex.cpow_def, if_neg hπ]; fun_prop
  · apply DifferentiableAt.comp y hgamma
    fun_prop

theorem X_eq_strip (w : ℂ) (h₀ : 0 < (1/2+w).re) (h₁ : (1/2+w).re < 1) :
    X w = (((1/2+w) * (1/2+w-1)) * Gammaℝ (1/2+w)) * riemannZeta (1/2+w) := by
  let s : ℂ := 1/2+w
  change 0 < s.re at h₀
  change s.re < 1 at h₁
  change 1 + (s*(s-1))*completedRiemannZeta₀ s =
    ((s*(s-1))*Gammaℝ s)*riemannZeta s
  have hs₀ : s ≠ 0 := by intro he; simp [he] at h₀
  have hs₁ : 1-s ≠ 0 := by intro he; simp [← sub_eq_zero.mp he] at h₁
  rw [riemannZeta_def_of_ne_zero hs₀, completedRiemannZeta_eq]
  field_simp [Gammaℝ_ne_zero_of_re_pos h₀, hs₀, hs₁] <;> ring

theorem X_factor (a : ℂ) (h₀ : 0 < (1/2+a).re) (h₁ : (1/2+a).re < 1) :
    HasFactor X a (zetaZeroOrder (1/2+a)) := by
  have hne : 1/2+a ≠ 1 := by
    intro he
    rw [he, Complex.one_re] at h₁
    exact lt_irrefl _ h₁
  have hev : ∀ᶠ y : ℂ in 𝓝 (1/2+a), y ≠ 1 :=
    isOpen_compl_singleton.mem_nhds (show 1/2+a ∈ ({1} : Set ℂ)ᶜ from hne)
  have hz : AnalyticAt ℂ riemannZeta (1/2+a) :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr
      (hev.mono (fun _ hy => differentiableAt_riemannZeta hy))
  have hs : AnalyticAt ℂ (fun w : ℂ => 1/2+w) a := analyticAt_const.add analyticAt_id
  have hg : AnalyticAt ℂ (fun w : ℂ => Gammaℝ (1/2+w)) a := (gammaR_analytic h₀).comp hs
  apply factor_shift_mul (analytic_hasFactor hz)
    (U := fun w => ((1/2+w)*(1/2+w-1))*Gammaℝ (1/2+w))
    ((hs.mul (hs.sub analyticAt_const)).mul hg)
  have ht : Tendsto (fun w : ℂ => (1/2+w).re) (𝓝 a) (𝓝 (1/2+a).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp hs.continuousAt.tendsto
  filter_upwards [ht.eventually (lt_mem_nhds h₀), ht.eventually (gt_mem_nhds h₁)] with w hw₀ hw₁
  exact X_eq_strip w hw₀ hw₁

private theorem count_finset (T : ℝ) :
    ∃ S : Finset ℂ, (∀ ρ ∈ S, ρ ∈ nontrivialZerosUpTo T) ∧
      zeroCount T = ∑ ρ ∈ S, zetaZeroOrder ρ := by
  classical
  let f := (nontrivialZerosUpTo T).indicator zetaZeroOrder
  have hc : zeroCount T = ∑ᶠ z, f z := by simp only [zeroCount, finsum_mem_def, f]
  by_cases hf : (Function.support f).Finite
  · have hs (ρ : ℂ) (hr : ρ ∈ hf.toFinset) : ρ ∈ nontrivialZerosUpTo T := by
      by_contra hn
      exact (show f ρ ≠ 0 from hf.mem_toFinset.mp hr) (by simp [f, hn])
    refine ⟨hf.toFinset, hs, ?_⟩
    rw [hc, finsum_eq_sum_of_support_subset f (s := hf.toFinset) (by simp)]
    exact Finset.sum_congr rfl fun ρ hr => Set.indicator_of_mem (hs ρ hr) _
  · exact ⟨∅, by simp, by simp [hc, finsum_of_not_hasFiniteSupport hf]⟩

private theorem shifted_norm {ρ : ℂ} {T : ℝ} (hρ : ρ ∈ nontrivialZerosUpTo T) :
    ‖ρ-1/2‖ ≤ T+1 := by
  obtain ⟨⟨_, hr₀, hr₁⟩, hi₀, hi₁⟩ := hρ
  have h (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := by
    calc
      ‖z‖ = ‖(z.re : ℂ) + (z.im : ℂ)*I‖ := by rw [Complex.re_add_im]
      _ ≤ _ := (norm_add_le _ _).trans_eq (by simp [Real.norm_eq_abs])
  have hb := h (ρ-1/2)
  have hre : (ρ-1/2).re = ρ.re-1/2 := by norm_num [Complex.sub_re]
  have him : (ρ-1/2).im = ρ.im := by norm_num [Complex.sub_im]
  rw [hre, him, abs_of_pos hi₀] at hb
  have ha : |ρ.re-1/2| ≤ 1/2 := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

theorem zeroCount_circle {T M : ℝ} (hT : 0 ≤ T)
    (hM : ∀ z ∈ sphere (0 : ℂ) (3*(T+1)), ‖X z‖ ≤ M) :
    (zeroCount T : ℝ) * Real.log (8*(T+1)^2 / ((T+1)^2 + 1/4)) ≤ Real.log M := by
  classical
  obtain ⟨S, hS, hcount⟩ := count_finset T
  let e : ℂ ↪ ℂ := ⟨fun ρ => ρ-1/2, fun x y h => by
    change x-1/2 = y-1/2 at h
    linear_combination h⟩
  let m := fun a : ℂ => zetaZeroOrder (1/2+a)
  have he (ρ : ℂ) : 1/2+e ρ = ρ := by change 1/2+(ρ-1/2) = ρ; ring
  have hs : (∑ a ∈ S.map e, m a) = zeroCount T := by
    rw [hcount, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro ρ _
    change zetaZeroOrder (1/2+e ρ) = zetaZeroOrder ρ
    rw [he]
  have hpos : ∀ a ∈ S.map e, 0 < a.im := by
    intro a ha
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_map.mp ha
    change 0 < (ρ-1/2).im
    simpa [Complex.sub_im] using (hS ρ hρ).2.1
  have hfac : ∀ a ∈ S.map e, HasFactor X a (m a) := by
    intro a ha
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_map.mp ha
    apply X_factor <;> rw [he]
    · exact (hS ρ hρ).1.2.1
    · exact (hS ρ hρ).1.2.2
  obtain ⟨G, hG, hX⟩ := divide_pairs _ _ X_analytic X_even hpos hfac
  have ha : ∀ a ∈ S.map e, ‖a‖ ≤ T+1 := by
    intro a ha
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_map.mp ha
    exact shifted_norm (hS ρ hρ)
  simpa only [hs] using
    paired_product_log_bound _ m (by linarith : 1 ≤ T+1) ha hG hX X_base hM

theorem zeroCount_circle_max {T : ℝ} (hT : 0 ≤ T) :
    ∃ z ∈ sphere (0 : ℂ) (3*(T+1)),
      (∀ w ∈ sphere (0 : ℂ) (3*(T+1)), ‖X w‖ ≤ ‖X z‖) ∧
      (zeroCount T : ℝ) * Real.log (8*(T+1)^2 / ((T+1)^2 + 1/4)) ≤
        Real.log ‖X z‖ := by
  let r : ℝ := 3*(T+1)
  have hr : 0 ≤ r := by dsimp [r]; linarith
  have hs : (sphere (0 : ℂ) r).Nonempty := by
    refine ⟨(r : ℂ), mem_sphere.mpr ?_⟩
    simp [Real.norm_eq_abs, abs_of_nonneg hr]
  have hc : Continuous X := (show Differentiable ℂ X from
    fun z => (X_analytic z).differentiableAt).continuous
  obtain ⟨z, hz, hm⟩ := (isCompact_sphere (0 : ℂ) r).exists_isMaxOn hs hc.norm.continuousOn
  have hb : ∀ w ∈ sphere (0 : ℂ) r, ‖X w‖ ≤ ‖X z‖ := by
    intro w hw
    first | exact hm hw | exact hm w hw | exact (isMaxOn_iff.mp hm) w hw
  exact ⟨z, hz, hb, zeroCount_circle hT hb⟩

theorem denominator_of_circle_growth (C : ℝ)
    (hg : ∀ᶠ T : ℝ in atTop, ∀ z ∈ sphere (0 : ℂ) (3*(T+1)),
      ‖X z‖ ≤ Real.exp ((3/2)*T*Real.log T + C*T)) :
    ∀ᶠ T : ℝ in atTop, (zeroCount T : ℝ) ≤ (3/4)*T*Real.log T := by
  let L : ℝ := Real.log (15/2)
  have he : Real.exp 2 < 15/2 := by
    have hu : Real.exp 1 < 273/100 := Real.exp_one_lt_d9.trans (by norm_num)
    have hv := mul_self_lt_mul_self (Real.exp_pos 1).le hu
    rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
    linarith only [hv]
  have hL : 2 < L := by simpa only [L, Real.log_exp] using Real.log_lt_log (Real.exp_pos 2) he
  let d : ℝ := (3/4)*L - 3/2
  have hd : 0 < d := by dsimp [d]; linarith
  have hel : ∀ᶠ T : ℝ in atTop, C/d ≤ Real.log T :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (C/d))
  filter_upwards [hg, hel, eventually_ge_atTop (1:ℝ)] with T hb ht hT
  have ht₀ : 0 ≤ T := by linarith
  have hr : 15/2 ≤ 8*(T+1)^2 / ((T+1)^2 + 1/4) := by
    apply (le_div_iff₀ (by positivity : 0 < (T+1)^2 + 1/4)).mpr
    nlinarith only [sq_nonneg (T-1), hT]
  have hl : L ≤ Real.log (8*(T+1)^2 / ((T+1)^2 + 1/4)) :=
    Real.log_le_log (by norm_num) hr
  have h := zeroCount_circle ht₀ hb
  rw [Real.log_exp] at h
  have hcmp : (zeroCount T : ℝ)*L ≤ ((3/4)*T*Real.log T)*L := calc
    _ ≤ _ := (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)).trans h
    _ ≤ (3/2)*T*Real.log T + (Real.log T*d)*T :=
      add_le_add_left (mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp ht) ht₀) _
    _ = _ := by dsimp [d]; ring
  by_contra! hn
  exact (not_lt_of_ge hcmp) (mul_lt_mul_of_pos_right hn (by linarith : 0 < L))

def thetaTail (x : ℝ) : ℝ :=
  ∑' n : ℕ, Real.exp (-Real.pi * ((n:ℝ)+1)^2 * x)

theorem thetaTail_le {x : ℝ} (hx : 1 ≤ x) :
    thetaTail x ≤ Real.exp (-x) * (1-Real.exp (-1))⁻¹ := by
  have hx₀ : 0 ≤ x := by linarith
  have hπ : 1 ≤ Real.pi := by linarith only [Real.pi_gt_three]
  have hpow (n : ℕ) : Real.exp (-(n:ℝ)) = (Real.exp (-1))^n := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, show -((k:ℝ)+1) = -(k:ℝ)+(-1) by ring, Real.exp_add, ih, pow_succ]
  have hterm (n : ℕ) : Real.exp (-Real.pi * ((n:ℝ)+1)^2 * x) ≤
      Real.exp (-x) * (Real.exp (-1))^n := by
    have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
    have hb : (n:ℝ)+1 ≤ ((n:ℝ)+1)^2 := by nlinarith only [sq_nonneg (n:ℝ), hn]
    have hx' : x+(n:ℝ) ≤ Real.pi*((n:ℝ)+1)^2*x := calc
      _ ≤ ((n:ℝ)+1)*x := by nlinarith only [mul_nonneg hn (sub_nonneg.mpr hx)]
      _ ≤ ((n:ℝ)+1)^2*x := mul_le_mul_of_nonneg_right hb hx₀
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (sq_nonneg _) hπ) hx₀
    rw [← hpow, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [hx']
  have hr : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have H := (hasSum_geometric_of_lt_one (Real.exp_pos (-1)).le hr).mul_left (Real.exp (-x))
  exact hasSum_le hterm
    (Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) hterm H.summable).hasSum H

theorem mellin_majorant {p x : ℝ} (hp : 0 < p) (hx : 0 < x) :
    Real.exp (-x) * x^p ≤ Real.exp (p*Real.log (2*p)) * Real.exp (-x/2) := by
  rw [Real.rpow_def_of_pos hx, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h₂ : 0 < 2*p := by positivity
  have hl := Real.log_le_sub_one_of_pos (div_pos hx h₂)
  rw [Real.log_div hx.ne' h₂.ne'] at hl
  have hm := mul_le_mul_of_nonneg_left hl hp.le
  rw [show p*(x/(2*p)-1) = x/2-p by field_simp [hp.ne'] <;> ring] at hm
  linarith only [hm, hp]

private theorem exp_half_mass :
    (∫ x : ℝ in Ioi 1, Real.exp (-x/2)) = 2*Real.exp (-1/2) := by
  let g := fun x : ℝ => (-2)*Real.exp (-x/2)
  have hc : Continuous g := by dsimp [g]; fun_prop
  have hd (x : ℝ) : HasDerivAt g (Real.exp (-x/2)) x := by
    have h₁ : HasDerivAt (fun y : ℝ => -y/2) (-(1:ℝ)/2) x :=
      (hasDerivAt_id x).neg.div_const 2
    convert h₁.exp.const_mul (-2:ℝ) using 1 <;> first | rfl | ring
  have h₁ : Tendsto (fun x : ℝ => x/2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have h₂ : Tendsto (fun x : ℝ => -(x/2)) atTop atBot := tendsto_neg_atTop_atBot.comp h₁
  have h₃ : Tendsto (fun x : ℝ => Real.exp (-x/2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_div] using Real.tendsto_exp_atBot.comp h₂
  have hlim : Tendsto g atTop (𝓝 0) := by simpa only [mul_zero, g] using h₃.const_mul (-2:ℝ)
  calc
    _ = 0 - g 1 := integral_Ioi_of_hasDerivAt_of_nonneg hc.continuousWithinAt
      (fun x _ => hd x) (fun x _ => (Real.exp_pos _).le) hlim
    _ = _ := by dsimp [g]; ring

theorem theta_mellin_le {p : ℝ} (hp : 0 < p) :
    (∫ x : ℝ in Ioi 1, thetaTail x*x^p) ≤
      ((1-Real.exp (-1))⁻¹ * Real.exp (p*Real.log (2*p))) * (2*Real.exp (-1/2)) := by
  let C : ℝ := (1-Real.exp (-1))⁻¹
  let D : ℝ := C*Real.exp (p*Real.log (2*p))
  have hC : 0 ≤ C := inv_nonneg.mpr (by
    have h : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith)
  have hmaj (x : ℝ) (hx : 1 < x) : thetaTail x*x^p ≤ D*Real.exp (-x/2) := calc
    _ ≤ (Real.exp (-x)*C)*x^p := mul_le_mul_of_nonneg_right (thetaTail_le hx.le)
      (Real.rpow_nonneg (by linarith) _)
    _ = C*(Real.exp (-x)*x^p) := by ring
    _ ≤ C*(Real.exp (p*Real.log (2*p))*Real.exp (-x/2)) :=
      mul_le_mul_of_nonneg_left (mellin_majorant hp (by linarith)) hC
    _ = _ := by dsimp [D]; ring
  have hI : IntegrableOn (fun x : ℝ => Real.exp (-x/2)) (Ioi 1) := by
    by_contra hn
    have he := exp_half_mass
    rw [integral_undef hn] at he
    linarith only [he, Real.exp_pos (-(1:ℝ)/2)]
  have hD : IntegrableOn (fun x : ℝ => D*Real.exp (-x/2)) (Ioi 1) :=
    hI.const_mul D
  by_cases h : IntegrableOn (fun x : ℝ => thetaTail x*x^p) (Ioi 1)
  · calc
      _ ≤ ∫ x : ℝ in Ioi 1, D*Real.exp (-x/2) :=
        setIntegral_mono_on h hD measurableSet_Ioi hmaj
      _ = _ := by rw [integral_const_mul, exp_half_mass]
  · rw [integral_undef h]
    change 0 ≤ (C*Real.exp _)*(2*Real.exp _)
    positivity

theorem answer (κ : ℝ) (hκ : κ = 0) : SimpleCriticalLowerDensityAtLeast κ :=
  density_of_nonpos (le_of_eq hκ)

end
end GlobalCircle


#check @answer
#print axioms answer

end Problem
