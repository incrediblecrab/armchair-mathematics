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

open Filter in
theorem compact_analytic_zero_list_and_gap
    {U K : Set ℂ} {f : ℂ → ℂ} {w : ℂ}
    (hU : IsPreconnected U) (hf : AnalyticOnNhd ℂ f U)
    (hw : w ∈ U) (hnw : f w ≠ 0) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (D : Finset ℂ) (Z : Multiset ℂ),
      (∀ z, z ∈ D ↔ z ∈ K ∧ f z = 0) ∧
      (∀ z, Z.count z = if z ∈ D then (analyticOrderAt f z).toNat else 0) ∧
      ∀ c : ℝ, ∃ η : ℝ, 0 < η ∧ ∀ z ∈ D, c < z.re → c + η < z.re := by
  classical
  have nb (p : K) : ∃ V : Set ℂ, IsOpen V ∧ (p : ℂ) ∈ V ∧
      ∀ z ∈ V, f z = 0 → z = (p : ℂ) := by
    have hp : (p : ℂ) ∈ U := hKU p.property
    have ha := hf (p : ℂ) hp
    have hd : (∀ᶠ z in nhds (p : ℂ), f z = 0) ∨
        ∀ᶠ z in nhdsWithin (p : ℂ) ({(p : ℂ)}ᶜ : Set ℂ), f z ≠ 0 := by
      first | exact ha.eventually_eq_zero_or_eventually_ne_zero | exact?
    rcases hd with hflat | hiso
    · have hzero : AnalyticOnNhd ℂ (fun _ : ℂ => (0 : ℂ)) U :=
        fun _ _ => analyticAt_const
      have he : f =ᶠ[nhds (p : ℂ)] (fun _ : ℂ => (0 : ℂ)) := hflat
      have hid : Set.EqOn f (fun _ : ℂ => (0 : ℂ)) U := by
        first
        | exact hf.eqOn_of_preconnected_of_eventuallyEq hzero hU hp he
        | exact?
      exact (hnw (hid hw)).elim
    · have hev : ∀ᶠ z in nhds (p : ℂ), z ≠ (p : ℂ) → f z ≠ 0 :=
        eventually_nhdsWithin_iff.mp hiso
      obtain ⟨V, hV, hVo, hpV⟩ := mem_nhds_iff.mp hev
      refine ⟨V, hVo, hpV, ?_⟩
      intro z hz hfz
      by_contra hzp
      exact hV hz hzp hfz
  choose V hopen hmem hiso using nb
  have hcover : K ⊆ ⋃ p : K, V p := by
    intro z hz
    exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hmem ⟨z, hz⟩⟩
  obtain ⟨I, hI⟩ := hK.elim_finite_subcover V hopen hcover
  let D := (I.image (fun p : K => (p : ℂ))).filter (fun z => f z = 0)
  have hD (z : ℂ) : z ∈ D ↔ z ∈ K ∧ f z = 0 := by
    constructor
    · intro hz
      obtain ⟨him, hfz⟩ := Finset.mem_filter.mp hz
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp him
      exact ⟨p.property, hfz⟩
    · rintro ⟨hz, hfz⟩
      obtain ⟨p, h⟩ := Set.mem_iUnion.mp (hI hz)
      obtain ⟨hp, hzV⟩ := Set.mem_iUnion.mp h
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨p, hp, (hiso p z hzV hfz).symm⟩, hfz⟩
  let m (z : ℂ) := (analyticOrderAt f z).toNat
  have hcount (A : Finset ℂ) (z : ℂ) :
      (∑ p ∈ A, Multiset.replicate (m p) p).count z = if z ∈ A then m z else 0 := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert p A hp ih =>
        by_cases he : z = p
        · subst z
          simp [Finset.sum_insert, hp, ih]
        · simp [Finset.sum_insert, hp, ih, he]
          first
          | exact fun hz => he (Multiset.eq_of_mem_replicate hz)
          | exact fun hz => he (Multiset.eq_of_mem_replicate hz).symm
          | have hn (n : ℕ) : z ∉ Multiset.replicate n p := by
              induction n with
              | zero => simp
              | succ n ihn => simp [Multiset.replicate_succ, he, Ne.symm he, ihn]
            exact hn _
  refine ⟨D, ∑ p ∈ D, Multiset.replicate (m p) p, hD, hcount D, ?_⟩
  intro c
  have gap (A : Finset ℂ) :
      ∃ η : ℝ, 0 < η ∧ ∀ z ∈ A, c < z.re → c + η < z.re := by
    induction A using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert p A _ ih =>
        obtain ⟨e, he, hgap⟩ := ih
        by_cases hcp : c < p.re
        · refine ⟨min e ((p.re - c) / 2), lt_min he (by linarith), ?_⟩
          intro z hz hcz
          rcases Finset.mem_insert.mp hz with heq | hzA
          · rw [heq]
            linarith [min_le_right e ((p.re - c) / 2)]
          · linarith [min_le_left e ((p.re - c) / 2), hgap z hzA hcz]
        · refine ⟨e, he, ?_⟩
          intro z hz hcz
          rcases Finset.mem_insert.mp hz with heq | hzA
          · exact (hcp (heq ▸ hcz)).elim
          · exact hgap z hzA hcz
  exact gap D



end Problem
