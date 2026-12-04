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

open Filter Complex Set
open scoped Topology BigOperators

theorem analytic_logDeriv_remainder_of_finite_divisor
    {f : ℂ → ℂ} {K : Set ℂ} (P : Finset ℂ) (m : ℂ → ℕ)
    (hf : ∀ p ∈ K, AnalyticAt ℂ f p)
    (hPK : ∀ p ∈ P, p ∈ K)
    (hcover : ∀ p ∈ K, f p = 0 → p ∈ P)
    (hm : ∀ p ∈ P, analyticOrderAt f p = m p) :
    ∃ R : ℂ → ℂ, (∀ p ∈ K, AnalyticAt ℂ R p) ∧
      ∀ z ∉ P, deriv f z / f z = (∑ p ∈ P, (m p : ℂ) / (z - p)) + R z := by
  classical
  let B (S : Finset ℂ) (z : ℂ) : ℂ := ∑ q ∈ S, (m q : ℂ) / (z - q)
  have hB (S : Finset ℂ) (p : ℂ) (hp : p ∉ S) : AnalyticAt ℂ (B S) p := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [B, Finset.sum_empty]
      first | exact analyticAt_const | fun_prop
    | @insert q S hq ih =>
      have hpq : p ≠ q := fun e => hp (Finset.mem_insert.mpr (Or.inl e))
      have hpS : p ∉ S := fun h => hp (Finset.mem_insert.mpr (Or.inr h))
      have hn : p - q ≠ 0 := sub_ne_zero.mpr hpq
      have hterm : AnalyticAt ℂ (fun z : ℂ => (m q : ℂ) / (z - q)) p := by
        first
        | exact analyticAt_const.div (analyticAt_id.sub analyticAt_const) hn
        | fun_prop (disch := assumption)
      simpa only [B, Finset.sum_insert hq] using hterm.add (ih hpS)
  have avoid (S : Finset ℂ) (p : ℂ) (hp : p ∉ S) :
      ∀ᶠ z in 𝓝 p, z ∉ S :=
    S.finite_toSet.isClosed.isOpen_compl.mem_nhds hp
  have part (p : ℂ) (hp : p ∈ P) : ∃ H : ℂ → ℂ, AnalyticAt ℂ H p ∧
      ∀ᶠ z in 𝓝 p, z ≠ p →
        deriv f z / f z = (m p : ℂ) / (z - p) + H z := by
    obtain ⟨g, hg, hg₀, hfg⟩ : ∃ g : ℂ → ℂ,
        AnalyticAt ℂ g p ∧ g p ≠ 0 ∧
          f =ᶠ[𝓝 p] (fun z => (z - p) ^ (m p) * g z) :=
      (hf p (hPK p hp)).analyticOrderAt_eq_natCast.mp (hm p hp)
    refine ⟨fun z => deriv g z / g z, hg.deriv.div hg hg₀, ?_⟩
    have hloc : ∀ᶠ z in 𝓝 p,
        f =ᶠ[𝓝 z] (fun w => (w - p) ^ (m p) * g w) := hfg.eventually_nhds
    filter_upwards [hloc, hg.eventually_analyticAt, hg.continuousAt.eventually_ne hg₀]
      with z heq hgz hnz
    intro hne
    have hz : z - p ≠ 0 := sub_ne_zero.mpr hne
    have hid : HasDerivAt (fun w : ℂ => w - p) 1 z := by
      simpa using (hasDerivAt_id z).sub_const p
    have hd : deriv (fun w => (w - p) ^ (m p) * g w) z =
        (m p : ℂ) * (z - p) ^ (m p - 1) * g z + (z - p) ^ (m p) * deriv g z := by
      have e : ((fun w : ℂ => w - p) ^ (m p)) * g =
          (fun w => (w - p) ^ (m p) * g w) := by
        funext w
        simp only [Pi.mul_apply, Pi.pow_apply]
      rw [← e]
      simpa [mul_comm, mul_left_comm, mul_assoc, add_comm] using
        ((hid.pow (m p)).mul hgz.differentiableAt.hasDerivAt).deriv
    have hv : f z = (z - p) ^ (m p) * g z := heq.self_of_nhds
    change deriv f z / f z = (m p : ℂ) / (z - p) + deriv g z / g z
    rw [heq.deriv_eq, hd, hv]
    cases m p with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_sub_one, pow_succ, Nat.cast_succ]
      field_simp [hz, hnz, pow_ne_zero k hz] <;> ring
  choose H hH hpart using (fun i : {p : ℂ // p ∈ P} => part i.1 i.2)
  let R (z : ℂ) : ℂ := if hz : z ∈ P then H ⟨z, hz⟩ z - B (P.erase z) z
    else deriv f z / f z - B P z
  refine ⟨R, ?_, ?_⟩
  · intro p hpK
    suffices hs : ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧ R =ᶠ[𝓝 p] g by
      obtain ⟨g, ha, he⟩ := hs
      first | exact ha.congr he.symm | exact ha.congr he | exact he.analyticAt_iff.mpr ha
    by_cases hp : p ∈ P
    · let i : {q : ℂ // q ∈ P} := ⟨p, hp⟩
      refine ⟨fun z => H i z - B (P.erase p) z,
        (hH i).sub (hB (P.erase p) p (by simp)), ?_⟩
      filter_upwards [avoid (P.erase p) p (by simp), hpart i] with z haway he
      by_cases e : z = p
      · subst z
        simp [R, hp, i]
      · have hz : z ∉ P := fun h => haway (Finset.mem_erase.mpr ⟨e, h⟩)
        have es : B P z = B (P.erase p) z + (m p : ℂ) / (z - p) := by
          dsimp only [B]
          exact (Finset.sum_erase_add _ _ hp).symm
        have ev : deriv f z / f z = (m p : ℂ) / (z - p) + H i z := he e
        simp only [R, dif_neg hz]
        rw [ev, es]
        ring
    · have hn : f p ≠ 0 := fun he => hp (hcover p hpK he)
      refine ⟨fun z => deriv f z / f z - B P z,
        ((hf p hpK).deriv.div (hf p hpK) hn).sub (hB P p hp), ?_⟩
      filter_upwards [avoid P p hp] with z hz
      simp only [R, dif_neg hz]
  · intro z hz
    change deriv f z / f z = B P z + R z
    simp only [R, dif_neg hz]
    ring



end Problem
