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

open Filter Set Complex
open scoped Topology

theorem exists_uniform_slit_strip_of_boundary_residues
    (Q : ℂ → ℂ) (c b t : ℝ)
    (hboundary : ∀ y ∈ Icc b t,
      (ContinuousAt Q (⟨c, y⟩ : ℂ) ∧ Q ⟨c, y⟩ ∈ Complex.slitPlane) ∨
      ∃ r : ℂ, 0 < r.re ∧
        Tendsto (fun z : ℂ => (z - (⟨c, y⟩ : ℂ)) * Q z)
          (nhdsWithin (⟨c, y⟩ : ℂ) {z : ℂ | c < z.re}) (𝓝 r)) :
    ∃ η : ℝ, 0 < η ∧ ∀ z : ℂ, c < z.re → z.re ≤ c + η →
      z.im ∈ Icc b t → Q z ∈ Complex.slitPlane := by
  classical
  by_contra hno
  let d (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hd (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  have hcounter (n : ℕ) : ∃ z : ℂ, c < z.re ∧ z.re ≤ c + d n ∧
      z.im ∈ Icc b t ∧ Q z ∉ Complex.slitPlane := by
    by_contra hn
    apply hno
    refine ⟨d n, hd n, ?_⟩
    intro z h₁ h₂ h₃
    by_contra h₄
    exact hn ⟨z, h₁, h₂, h₃, h₄⟩
  choose z hleft hright him hout using hcounter
  obtain ⟨y, hy, φ, hφ, hφy⟩ :=
    (isCompact_Icc : IsCompact (Icc b t)).tendsto_subseq him
  let p : ℂ := ⟨c, y⟩
  have hdlim : Tendsto d atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0)
    first | exact tendsto_one_div_add_atTop_nhds_zero_nat | exact?
  have hc : Tendsto (fun _ : ℕ => c) atTop (𝓝 c) := tendsto_const_nhds
  have hu : Tendsto (fun n => c + d n) atTop (𝓝 c) := by
    simpa only [add_zero] using hc.add hdlim
  have hre : Tendsto (fun n => (z n).re) atTop (𝓝 c) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hc hu (fun n => (hleft n).le) hright
  have hsubRe : Tendsto (fun n => (z (φ n)).re) atTop (𝓝 p.re) :=
    hre.comp hφ.tendsto_atTop
  have hsubIm : Tendsto (fun n => (z (φ n)).im) atTop (𝓝 p.im) := hφy
  have hlim : Tendsto (fun n => z (φ n)) atTop (𝓝 p) := by
    have hR : Tendsto (fun n => ((z (φ n)).re : ℂ)) atTop (𝓝 (p.re : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hsubRe
    have hI : Tendsto (fun n => ((z (φ n)).im : ℂ)) atTop (𝓝 (p.im : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hsubIm
    have hRI : Tendsto (fun n => ((z (φ n)).re : ℂ) + ((z (φ n)).im : ℂ) * I)
        atTop (𝓝 ((p.re : ℂ) + (p.im : ℂ) * I)) :=
      hR.add (hI.mul_const I)
    simpa only [Complex.re_add_im] using hRI
  have hwithin : Tendsto (fun n => z (φ n)) atTop
      (nhdsWithin p {w : ℂ | c < w.re}) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall (fun n => hleft (φ n))⟩
  rcases hboundary y hy with ⟨hQ, hmem⟩ | ⟨r, hr, hres⟩
  · have ho : IsOpen Complex.slitPlane := by
      first | exact Complex.isOpen_slitPlane | exact?
    have hev : ∀ᶠ n : ℕ in atTop, Q (z (φ n)) ∈ Complex.slitPlane :=
      (hQ.tendsto.comp hlim).eventually (ho.mem_nhds hmem)
    obtain ⟨n, hn⟩ := hev.exists
    exact hout (φ n) hn
  · have hres' : Tendsto (fun n => ((z (φ n) - p) * Q (z (φ n))).re)
        atTop (𝓝 r.re) :=
      Complex.continuous_re.continuousAt.tendsto.comp (hres.comp hwithin)
    have hev : ∀ᶠ n : ℕ in atTop, 0 < ((z (φ n) - p) * Q (z (φ n))).re :=
      hres'.eventually (Ioi_mem_nhds hr)
    obtain ⟨n, hn⟩ := hev.exists
    let w := z (φ n)
    have hslit : Q w ∈ Complex.slitPlane ↔ 0 < (Q w).re ∨ (Q w).im ≠ 0 := by
      first | rfl | exact?
    have hnot : ¬ (0 < (Q w).re ∨ (Q w).im ≠ 0) :=
      fun h => hout (φ n) (hslit.mpr h)
    push_neg at hnot
    have hl : 0 ≤ w.re - p.re := sub_nonneg.mpr (hleft (φ n)).le
    change 0 < ((w - p) * Q w).re at hn
    rw [Complex.mul_re, Complex.sub_re, hnot.2, mul_zero, sub_zero] at hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hl hnot.1)) hn



end Problem
