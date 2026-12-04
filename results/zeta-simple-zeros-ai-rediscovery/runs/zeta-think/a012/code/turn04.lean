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

-- library carried over from zeta-v3-r1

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

open Complex Filter Set Topology in
theorem hardy_realization_on_compact (K : Set ℝ) (hK : IsCompact K) :
    ∃ H : ℝ → ℝ,
      (∀ x : ℝ, |H x| = ‖riemannZeta ⟨1 / 2, x⟩‖) ∧
      ∀ t ∈ K, ∀ n : ℕ, ContDiffAt ℝ n H t := by
  classical
  let L (x : ℝ) : ℂ := ⟨1 / 2, x⟩
  let m (x : ℝ) := (analyticOrderAt riemannZeta (L x)).toNat
  have hLeq : L = fun x : ℝ => ((1 / 2 : ℝ) : ℂ) + (x : ℂ) * I := by
    funext x
    apply Complex.ext <;> simp [L, Complex.mul_re, Complex.mul_im]
  have hL (x : ℝ) (n : ℕ) : ContDiffAt ℝ n L x := by
    rw [hLeq]
    have hcast : ContDiffAt ℝ n (fun y : ℝ => (y : ℂ)) x :=
      Complex.ofRealCLM.contDiff.contDiffAt
    exact contDiffAt_const.add (hcast.mul contDiffAt_const)
  have hA (x : ℝ) : AnalyticAt ℂ riemannZeta (L x) := by
    have hn : L x ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      norm_num [L] at this
    have hd : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) := by
      intro z hz
      exact (differentiableAt_riemannZeta (by simpa using hz)).differentiableWithinAt
    exact hd.analyticAt (isOpen_compl_singleton.mem_nhds (by simpa using hn))
  have hm0 (x : ℝ) (hx : riemannZeta (L x) ≠ 0) : m x = 0 := by
    have ho : analyticOrderAt riemannZeta (L x) = ↑(0 : ℕ) :=
      (hA x).analyticOrderAt_eq_natCast.mpr
        ⟨riemannZeta, hA x, hx, by simp⟩
    simp [m, ho]
  have hdist (x t : ℝ) : ‖L x - L t‖ = |x - t| := by
    have he : L x - L t = ((x - t : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [L, Complex.mul_re, Complex.mul_im]
    rw [he, norm_mul]
    generalize x - t = u
    simp [Real.norm_eq_abs]
  have localData (t : ℝ) :
      (∀ᶠ x in 𝓝 t, m x ≠ 0 → x = t) ∧
      ∃ b : ℝ → ℝ, (∀ n : ℕ, ContDiffAt ℝ n b t) ∧
        ∀ᶠ x in 𝓝 t, ‖riemannZeta (L x)‖ = |x - t| ^ m t * b x := by
    have hLt := (hL t 1).continuousAt.tendsto
    cases ho : analyticOrderAt riemannZeta (L t) using ENat.recTopCoe with
    | top =>
      have hz : ∀ᶠ z in 𝓝 (L t), riemannZeta z = 0 := analyticOrderAt_eq_top.mp ho
      have hz' : ∀ᶠ z in 𝓝 (L t), ∀ᶠ w in 𝓝 z, riemannZeta w = 0 :=
        eventually_eventually_nhds.mpr hz
      constructor
      · filter_upwards [hLt.eventually hz'] with x hx
        have hox : analyticOrderAt riemannZeta (L x) = ⊤ := analyticOrderAt_eq_top.mpr hx
        simp [m, hox]
      · refine ⟨fun _ => 0, fun _ => contDiffAt_const, ?_⟩
        filter_upwards [hLt.eventually hz] with x hx
        simp [hx]
    | coe k =>
      obtain ⟨g, hg, hg₀, hfac⟩ := (hA t).analyticOrderAt_eq_natCast.mp ho
      have hnorm : ∀ᶠ x in 𝓝 t,
          ‖riemannZeta (L x)‖ = |x - t| ^ m t * ‖g (L x)‖ := by
        filter_upwards [hLt.eventually hfac] with x hx
        simpa [m, ho, norm_smul, norm_pow, hdist] using congrArg norm hx
      constructor
      · have hgne : ∀ᶠ x in 𝓝 t, g (L x) ≠ 0 :=
          (hg.continuousAt.comp (hL t 1).continuousAt).eventually_ne hg₀
        filter_upwards [hnorm, hgne] with x hx hgx hmx
        by_contra hxt
        have hp : |x - t| ^ m t * ‖g (L x)‖ ≠ 0 := mul_ne_zero
          (pow_ne_zero _ (abs_pos.mpr (sub_ne_zero.mpr hxt)).ne') (norm_ne_zero_iff.mpr hgx)
        exact hmx (hm0 x (fun h => hp (by simpa [h] using hx.symm)))
      · refine ⟨fun x => ‖g (L x)‖, ?_, hnorm⟩
        intro n
        have hc : ContDiffAt ℂ n g (L t) := hg.contDiffAt
        have hr : ContDiffAt ℝ n g (L t) := by
          first
          | exact hc.restrict_scalars ℝ
          | exact hc.restrict_scalars
          | have ha : AnalyticAt ℝ g (L t) := by
              first
              | exact hg.restrictScalars ℝ
              | exact hg.restrictScalars
              | exact hg.restrict_scalars ℝ
              | exact hg.restrict_scalars
              | obtain ⟨p, hp⟩ := hg
                first
                | exact ⟨_, hp.restrictScalars ℝ⟩
                | exact ⟨_, hp.restrictScalars⟩
                | obtain ⟨r, hpr⟩ := hp
                  exact ⟨_, r, hpr.restrictScalars ℝ⟩
            exact ha.contDiffAt
          | have hw : ContDiffWithinAt ℂ n g Set.univ (L t) := hc.contDiffWithinAt
            change ContDiffWithinAt ℝ n g Set.univ (L t)
            first
            | exact hw.restrictScalars ℝ
            | exact hw.restrict_scalars ℝ
            | exact hw.restrictScalars
            | exact hw.restrict_scalars
          | intro j hj
            obtain ⟨u, hu, p, hp⟩ := hc j hj
            first
            | exact ⟨u, hu, _, hp.restrictScalars ℝ⟩
            | exact ⟨u, hu, _, hp.restrict_scalars ℝ⟩
          | let s : Set ℂ := {z | AnalyticAt ℂ g z}
            have hs : s ∈ 𝓝 (L t) := hg.eventually_analyticAt
            have hcs : ContDiffOn ℂ n g s := fun z hz =>
              (show ContDiffAt ℂ n g z from
                (show AnalyticAt ℂ g z from hz).contDiffAt).contDiffWithinAt
            have hrs : ContDiffOn ℝ n g s := by
              first
              | exact hcs.restrict_scalars ℝ
              | exact hcs.restrictScalars ℝ
              | exact hcs.restrict_scalars
              | exact hcs.restrictScalars
              | exact?
            exact hrs.contDiffAt hs
          | exact?
        have hcomp : ContDiffAt ℝ n (fun x => g (L x)) t := hr.comp t (hL t n)
        first
        | exact hcomp.norm hg₀
        | exact hcomp.norm ℝ hg₀
        | fun_prop (disch := assumption)
  let U (t : ℝ) : Set ℝ := {x | m x ≠ 0 → x = t}
  have hcover : K ⊆ ⋃ t : ℝ, interior (U t) := by
    intro t _
    exact mem_iUnion.mpr ⟨t, mem_interior_iff_mem_nhds.mpr (localData t).1⟩
  obtain ⟨D, hD⟩ := hK.elim_finite_subcover (fun t => interior (U t))
    (fun _ => isOpen_interior) hcover
  have hmem {t : ℝ} (ht : t ∈ K) (hm : m t ≠ 0) : t ∈ D := by
    obtain ⟨c, hc, htc⟩ := mem_iUnion₂.mp (hD ht)
    have he : t = c := (show t ∈ U c from interior_subset htc) hm
    exact he ▸ hc
  let sgn (c x : ℝ) : ℝ := if x < c then (-1) ^ m c else 1
  let H (x : ℝ) := (∏ c ∈ D, sgn c x) * ‖riemannZeta (L x)‖
  refine ⟨H, ?_, ?_⟩
  · intro x
    have habs (s : Finset ℝ) : |∏ c ∈ s, sgn c x| = 1 := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert c s hcs ih =>
        by_cases h : x < c <;>
          simp [Finset.prod_insert hcs, abs_mul, ih, sgn, h, abs_pow]
    change |(∏ c ∈ D, sgn c x) * ‖riemannZeta (L x)‖| = _
    rw [abs_mul, habs, one_mul, abs_of_nonneg (norm_nonneg _)]
  · intro t ht n
    obtain ⟨b, hb, hnorm⟩ := (localData t).2
    have hfreeze (s : Finset ℝ) (hnt : t ∉ s) :
        ∀ᶠ x in 𝓝 t, (∏ c ∈ s, sgn c x) = ∏ c ∈ s, sgn c t := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert c s hcs ih =>
        have htc : t ≠ c := fun he => hnt (by simp [he])
        have hts : t ∉ s := fun hm => hnt (Finset.mem_insert_of_mem hm)
        have hs : ∀ᶠ x in 𝓝 t, sgn c x = sgn c t := by
          rcases lt_or_gt_of_ne htc with h | h
          · filter_upwards [gt_mem_nhds h] with x hx
            simp [sgn, hx, h]
          · filter_upwards [lt_mem_nhds h] with x hx
            simp [sgn, not_lt.mpr hx.le, not_lt.mpr h.le]
        filter_upwards [hs, ih hts] with x hx hxs
        simp only [Finset.prod_insert hcs, hx, hxs]
    have hsplit (x : ℝ) : (∏ c ∈ D, sgn c x) =
        sgn t x * ∏ c ∈ D.erase t, sgn c x := by
      by_cases h : t ∈ D
      · exact (Finset.mul_prod_erase D (fun c => sgn c x) h).symm
      · have hm : m t = 0 := by
          by_contra hh
          exact h (hmem ht hh)
        have he : D.erase t = D := by
          first | exact Finset.erase_eq_of_notMem h | exact Finset.erase_eq_of_not_mem h
        simp [he, sgn, hm]
    let C := ∏ c ∈ D.erase t, sgn c t
    have heq : H =ᶠ[𝓝 t] fun x => (x - t) ^ m t * (C * b x) := by
      filter_upwards [hnorm, hfreeze (D.erase t) (by simp)] with x hx hxf
      have hs : sgn t x * |x - t| ^ m t = (x - t) ^ m t := by
        by_cases h : x < t
        · simp only [sgn, if_pos h, abs_of_neg (sub_neg.mpr h), ← mul_pow]
          ring_nf
        · simp [sgn, h, abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt h))]
      change (∏ c ∈ D, sgn c x) * ‖riemannZeta (L x)‖ = _
      rw [hsplit, hxf, hx, ← hs]
      dsimp only [C]
      ring
    have hsm : ContDiffAt ℝ n (fun x : ℝ => (x - t) ^ m t * (C * b x)) t :=
      ((contDiffAt_id.sub contDiffAt_const).pow _).mul (contDiffAt_const.mul (hb n))
    first
    | exact hsm.congr_of_eventuallyEq heq
    | exact heq.contDiffAt_iff.mpr hsm



end Problem
