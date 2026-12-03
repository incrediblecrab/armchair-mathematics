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

open Complex Set Filter
open scoped Topology Filter

set_option maxHeartbeats 4000000 in
theorem simpleCriticalZeroCount_step_of_zeroCount_step {a b : ℝ} (hab : a ≤ b)
    (hstep : zeroCount b = zeroCount a + 1) :
    simpleCriticalZeroCount b = simpleCriticalZeroCount a + 1 := by
  classical
  have hpos (z : ℂ) (hz : IsNontrivialZero z) : 0 < zetaZeroOrder z := by
    let U : Set ℂ := {w | w.re < 1}
    have hU : IsOpen U := isOpen_lt Complex.continuous_re continuous_const
    have hc : Convex ℝ U := by
      change Convex ℝ (Complex.reCLM.toLinearMap ⁻¹' Set.Iio (1 : ℝ))
      exact (convex_Iio _).linear_preimage _
    have hA : AnalyticOnNhd ℂ riemannZeta U := by
      apply DifferentiableOn.analyticOnNhd _ hU
      intro w hw
      apply DifferentiableAt.differentiableWithinAt
      apply differentiableAt_riemannZeta
      rintro rfl
      norm_num [U] at hw
    have hzU : z ∈ U := hz.2.2
    have ha := hA z hzU
    have hnt : analyticOrderAt riemannZeta z ≠ ⊤ := by
      intro e
      have hv : riemannZeta =ᶠ[𝓝 z] (fun _ => 0) := by
        first
        | exact analyticOrderAt_eq_top.mp e
        | exact (analyticOrderAt_eq_top ha).mp e
        | exact ha.analyticOrderAt_eq_top.mp e
        | have H : analyticOrderAt riemannZeta z = ⊤ ↔
                riemannZeta =ᶠ[𝓝 z] (fun _ => 0) := by exact?
          exact H.mp e
      have he := hA.eqOn_of_preconnected_of_eventuallyEq
        (show AnalyticOnNhd ℂ (fun _ : ℂ => (0 : ℂ)) U from analyticOnNhd_const)
        hc.isPreconnected hzU hv
      have hbad : riemannZeta 0 = 0 := he (by norm_num [U] : (0 : ℂ) ∈ U)
      norm_num [riemannZeta_zero] at hbad
    have hnz : analyticOrderAt riemannZeta z ≠ 0 := by
      intro e
      first
      | exact (ha.analyticOrderAt_eq_zero.mp e) hz.1
      | exact ((analyticOrderAt_eq_zero ha).mp e) hz.1
      | have h : riemannZeta z ≠ 0 := by simpa [analyticOrderAt_eq_zero, ha] using e
        exact h hz.1
      | have H : analyticOrderAt riemannZeta z = 0 ↔ riemannZeta z ≠ 0 := by exact?
        exact (H.mp e) hz.1
      | have H : analyticOrderAt riemannZeta z ≠ 0 ↔ riemannZeta z = 0 := by exact?
        exact (H.mpr hz.1) e
      | have H : 0 < analyticOrderAt riemannZeta z ↔ riemannZeta z = 0 := by exact?
        exact (H.mpr hz.1).ne' e
    unfold zetaZeroOrder
    generalize hm : analyticOrderAt riemannZeta z = m at hnz hnt ⊢
    first | cases m using ENat.recTopCoe | cases m using WithTop.recTopCoe
    all_goals first
      | contradiction
      | simpa [Nat.pos_iff_ne_zero] using hnz
      | rename_i n
        have hn : n ≠ 0 := by rintro rfl; exact hnz rfl
        simpa using Nat.pos_of_ne_zero hn

  have hsub : nontrivialZerosUpTo a ⊆ nontrivialZerosUpTo b := by
    intro z hz
    exact ⟨hz.1, hz.2.1, hz.2.2.trans hab⟩
  have hfb : (nontrivialZerosUpTo b).Finite := by
    have hN : 0 < zeroCount b := by omega
    rw [zeroCount, finsum_mem_def] at hN
    have hf : (Function.support ((nontrivialZerosUpTo b).indicator zetaZeroOrder)).Finite := by
      by_contra hinf
      exact (ne_of_gt hN) (finsum_of_not_hasFiniteSupport hinf)
    apply hf.subset
    intro z hz
    change (nontrivialZerosUpTo b).indicator zetaZeroOrder z ≠ 0
    rw [Set.indicator_of_mem hz]
    exact (hpos z hz.1).ne'
  let A := (hfb.subset hsub).toFinset
  let B := hfb.toFinset
  have hA (z : ℂ) : z ∈ A ↔ z ∈ nontrivialZerosUpTo a := by simp [A]
  have hB (z : ℂ) : z ∈ B ↔ z ∈ nontrivialZerosUpTo b := by simp [B]
  have hAB : A ⊆ B := by
    intro z hz
    exact (hB z).2 (hsub ((hA z).1 hz))
  have hsum (t : ℝ) (F : Finset ℂ) (hF : (F : Set ℂ) = nontrivialZerosUpTo t) :
      zeroCount t = ∑ z ∈ F, zetaZeroOrder z := by
    rw [zeroCount, ← hF]
    first | exact finsum_mem_coe_finset .. | simpa | exact?
  have hsA := hsum a A (Set.ext fun z => hA z)
  have hsB := hsum b B (Set.ext fun z => hB z)
  let D := B \ A
  have hadd : (∑ z ∈ D, zetaZeroOrder z) + (∑ z ∈ A, zetaZeroOrder z) =
      ∑ z ∈ B, zetaZeroOrder z := by
    first
    | exact Finset.sum_sdiff hAB
    | rw [add_comm]; exact Finset.sum_sdiff hAB
  have hsD : (∑ z ∈ D, zetaZeroOrder z) = 1 := by omega
  have hle : D.card ≤ ∑ z ∈ D, zetaZeroOrder z := by
    calc
      D.card = ∑ _z ∈ D, (1 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum (by
        intro z hz
        have hzB : z ∈ B := (Finset.mem_sdiff.mp hz).1
        exact hpos z ((hB z).1 hzB).1)
  have hcard : D.card = 1 := by
    by_cases h : D = ∅
    · simp [h] at hsD
    · have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h)
      omega
  obtain ⟨ρ, hsing⟩ := Finset.card_eq_one.mp hcard
  have hρD : ρ ∈ D := by simp [hsing]
  have hρb := (hB ρ).1 (Finset.mem_sdiff.mp hρD).1
  have hρa : ¬ ρ.im ≤ a := by
    intro h
    exact (Finset.mem_sdiff.mp hρD).2 ((hA ρ).2 ⟨hρb.1, hρb.2.1, h⟩)
  have hord : analyticOrderAt riemannZeta ρ = 1 := by
    have hw : (analyticOrderAt riemannZeta ρ).toNat = 1 := by
      simpa only [hsing, Finset.sum_singleton, zetaZeroOrder] using hsD
    generalize hm : analyticOrderAt riemannZeta ρ = m at hw ⊢
    first | cases m using ENat.recTopCoe | cases m using WithTop.recTopCoe
    all_goals first
      | simpa using hw
      | exact False.elim (by simpa using hw)
      | rename_i n
        have hn : n = 1 := by simpa using hw
        simp [hn]

  let r : ℂ := 1 - (starRingEnd ℂ) ρ
  have hrb : r ∈ nontrivialZerosUpTo b := by
    obtain ⟨⟨hzρ, hr, hr'⟩, hi, hi'⟩ := hρb
    have hc : riemannZeta ((starRingEnd ℂ) ρ) = 0 := by
      simpa using congrArg (starRingEnd ℂ) hzρ
    have hn (n : ℕ) : (starRingEnd ℂ) ρ ≠ -(n : ℂ) := by
      intro en
      have er := congrArg Complex.re en
      simp at er
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have h1 : (starRingEnd ℂ) ρ ≠ 1 := by
      intro en
      have er := congrArg Complex.re en
      simp at er
      linarith
    have hz : riemannZeta (1 - (starRingEnd ℂ) ρ) = 0 := by
      rw [riemannZeta_one_sub]
      · simp [hc]
      all_goals first | exact hn | exact h1
    change 1 - (starRingEnd ℂ) ρ ∈ nontrivialZerosUpTo b
    refine ⟨⟨hz, ?_, ?_⟩, ?_, ?_⟩
    · simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]
      linarith
    · simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]
      linarith
    · simpa using hi
    · simpa using hi'
  have hrD : r ∈ D := by
    apply Finset.mem_sdiff.mpr
    refine ⟨(hB r).2 hrb, ?_⟩
    intro h
    exact hρa (by simpa [r] using ((hA r).1 h).2.2)
  have hfix : r = ρ := by simpa only [hsing, Finset.mem_singleton] using hrD
  have hre : ρ.re = 1 / 2 := by
    have he := congrArg Complex.re hfix
    simp [r] at he
    linarith

  let S (t : ℝ) : Set ℂ := {z | IsNontrivialZero z ∧ z.re = 1 / 2 ∧
    0 < z.im ∧ z.im ≤ t ∧ analyticOrderAt riemannZeta z = 1}
  have subS {t : ℝ} {z : ℂ} (h : z ∈ S t) : z ∈ nontrivialZerosUpTo t :=
    ⟨h.1, h.2.2.1, h.2.2.2.1⟩
  have hfin : (S a).Finite := (hfb.subset hsub).subset (by
    intro z hz
    exact subS hz)
  have hnot : ρ ∉ S a := fun h => hρa (subS h).2.2
  have heq : S b = insert ρ (S a) := by
    ext z
    change z ∈ S b ↔ z = ρ ∨ z ∈ S a
    constructor
    · intro hz
      by_cases h : z.im ≤ a
      · exact Or.inr ⟨hz.1, hz.2.1, hz.2.2.1, h, hz.2.2.2.2⟩
      · have hzD : z ∈ D := Finset.mem_sdiff.mpr
          ⟨(hB z).2 (subS hz), fun e => h ((hA z).1 e).2.2⟩
        exact Or.inl (by simpa only [hsing, Finset.mem_singleton] using hzD)
    · rintro (rfl | hz)
      · exact ⟨hρb.1, hre, hρb.2.1, hρb.2.2, hord⟩
      · exact ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1.trans hab, hz.2.2.2.2⟩
  change (S b).ncard = (S a).ncard + 1
  rw [heq]
  first
  | exact Set.ncard_insert_of_notMem hnot hfin
  | exact Set.ncard_insert_of_not_mem hnot hfin
  | simpa [hfin, hnot]
  | exact?



end Problem
