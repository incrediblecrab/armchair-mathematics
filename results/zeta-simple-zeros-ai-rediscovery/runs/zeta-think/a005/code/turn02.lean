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
theorem finite_principal_part_remainder
    {U : Set ℂ} (P : Finset ℂ) (L a : ℂ → ℂ)
    (hregular : ∀ p ∈ U, p ∉ P → AnalyticAt ℂ L p)
    (hpole : ∀ p ∈ P, ∃ H : ℂ → ℂ, AnalyticAt ℂ H p ∧
      ∀ᶠ z in nhdsWithin p ({p}ᶜ : Set ℂ), L z = a p / (z - p) + H z) :
    ∃ R : ℂ → ℂ, AnalyticOnNhd ℂ R U ∧
      ∀ z ∉ P, L z = (∑ p ∈ P, a p / (z - p)) + R z := by
  classical
  choose H hH hlocal using
    (fun p : {p : ℂ // p ∈ P} => hpole p.val p.property)
  let pp (D : Finset ℂ) (z : ℂ) : ℂ := ∑ q ∈ D, a q / (z - q)
  have avoid (D : Finset ℂ) {p : ℂ} (hp : p ∉ D) :
      ∀ᶠ z in nhds p, z ∉ D :=
    D.finite_toSet.isClosed.isOpen_compl.mem_nhds hp
  have reg (D : Finset ℂ) (p : ℂ) : p ∉ D → AnalyticAt ℂ (pp D) p := by
    induction D using Finset.induction_on with
    | empty =>
        intro _
        simpa [pp] using
          (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) p)
    | @insert q D hq ih =>
        intro hp
        have hpq : p ≠ q := by
          rintro rfl
          exact hp (Finset.mem_insert_self _ _)
        have hpD : p ∉ D := fun h => hp (Finset.mem_insert.mpr (Or.inr h))
        have hc : AnalyticAt ℂ (fun _ : ℂ => a q) p := analyticAt_const
        have hd : AnalyticAt ℂ (fun z : ℂ => z - q) p :=
          analyticAt_id.sub analyticAt_const
        have hsplit : pp (insert q D) =
            ((fun _ : ℂ => a q) / (fun z : ℂ => z - q)) + pp D := by
          funext z
          change (∑ r ∈ insert q D, a r / (z - r)) =
            a q / (z - q) + ∑ r ∈ D, a r / (z - r)
          rw [Finset.sum_insert hq]
        rw [hsplit]
        exact (hc.div hd (sub_ne_zero.mpr hpq)).add (ih hpD)
  have transfer {p : ℂ} {g h : ℂ → ℂ}
      (hg : AnalyticAt ℂ g p) (he : g =ᶠ[nhds p] h) : AnalyticAt ℂ h p := by
    first
    | exact hg.congr he
    | exact hg.congr he.symm
    | exact he.analyticAt_iff.mp hg
    | obtain ⟨s, hs⟩ := hg
      exact ⟨s, hs.congr he⟩
    | exact?
  let R (z : ℂ) : ℂ :=
    if hz : z ∈ P then H ⟨z, hz⟩ z - pp (P.erase z) z else L z - pp P z
  refine ⟨R, ?_, ?_⟩
  · intro p hU
    by_cases hp : p ∈ P
    · have hr : AnalyticAt ℂ (fun z => H ⟨p, hp⟩ z - pp (P.erase p) z) p :=
        (hH ⟨p, hp⟩).sub (reg (P.erase p) p (by simp))
      apply transfer hr
      have he : ∀ᶠ z in nhds p, z ∈ ({p}ᶜ : Set ℂ) →
          L z = a p / (z - p) + H ⟨p, hp⟩ z :=
        eventually_nhdsWithin_iff.mp (hlocal ⟨p, hp⟩)
      filter_upwards [avoid (P.erase p) (p := p) (by simp), he] with z hz hez
      by_cases hzp : z = p
      · subst z
        simp [R, hp]
      · have hzP : z ∉ P := fun h => hz (Finset.mem_erase.mpr ⟨hzp, h⟩)
        have hsplit : pp P z = a p / (z - p) + pp (P.erase p) z := by
          exact (Finset.add_sum_erase P (fun q => a q / (z - q)) hp).symm
        change H ⟨p, hp⟩ z - pp (P.erase p) z = R z
        rw [show R z = L z - pp P z by simp [R, hzP],
          hez (by simpa using hzp), hsplit]
        ring
    · apply transfer ((hregular p hU hp).sub (reg P p hp))
      filter_upwards [avoid P hp] with z hz
      simp [R, hz, Pi.sub_apply]
  · intro z hz
    change L z = pp P z + R z
    simp [R, hz] <;> ring



end Problem
