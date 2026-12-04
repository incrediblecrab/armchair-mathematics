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

noncomputable def ordinatePhase (a x : ℝ) : ℂ :=
  Complex.exp ((a : ℂ) * (x : ℂ) * Complex.I)

private theorem ordinatePhase_sub_arg (a x y : ℝ) :
    ordinatePhase a (x - y) =
      ordinatePhase a x * (starRingEnd ℂ) (ordinatePhase a y) := by
  unfold ordinatePhase
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [Complex.ofReal_sub, map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

private theorem ordinatePhase_sub_freq (a b x : ℝ) :
    ordinatePhase (a - b) x =
      ordinatePhase a x * (starRingEnd ℂ) (ordinatePhase b x) := by
  unfold ordinatePhase
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [Complex.ofReal_sub, map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

private theorem ordinatePhase_neg_freq (a x : ℝ) :
    ordinatePhase (-a) x = (starRingEnd ℂ) (ordinatePhase a x) := by
  simpa [ordinatePhase] using ordinatePhase_sub_freq 0 a x

noncomputable def ordinateFejer (L : ℕ) (τ x : ℝ) : ℝ :=
  ((L : ℝ) ^ 2)⁻¹ *
    Complex.normSq (∑ r : Fin L, ordinatePhase ((r.val : ℝ) * τ) x)

theorem ordinateFejer_nonneg (L : ℕ) (τ x : ℝ) : 0 ≤ ordinateFejer L τ x :=
  mul_nonneg (by positivity) (Complex.normSq_nonneg _)

theorem ordinateFejer_at_zero {L : ℕ} (hL : 0 < L) (τ : ℝ) :
    ordinateFejer L τ 0 = 1 := by
  have hn : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  simp [ordinateFejer, ordinatePhase, Complex.normSq_apply, pow_two]
  field_simp [hn]

private theorem ordinate_four_sum_swap {ι α : Type*} [Fintype ι] [Fintype α]
    (p : ι → ι → α → α → ℂ) :
    (∑ i, ∑ j, ∑ r, ∑ s, p i j r s) = ∑ r, ∑ s, ∑ i, ∑ j, p i j r s := by
  calc
    _ = ∑ i, ∑ r, ∑ s, ∑ j, p i j r s := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm (f := fun j r => ∑ s, p i j r s)]
      exact Finset.sum_congr rfl (fun r _ => Finset.sum_comm)
    _ = _ := by
      rw [Finset.sum_comm (f := fun i r => ∑ s, ∑ j, p i j r s)]
      exact Finset.sum_congr rfl (fun r _ => Finset.sum_comm)

theorem ordinate_gram_identity {ι α : Type*} [Fintype ι] [Fintype α] (A : α → ι → ℂ) :
    (∑ i, ∑ j, Complex.normSq (∑ r, A r i * (starRingEnd ℂ) (A r j))) =
      ∑ r, ∑ s, Complex.normSq (∑ i, A r i * (starRingEnd ℂ) (A s i)) := by
  classical
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, ← Complex.mul_conj, map_sum, map_mul]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [ordinate_four_sum_swap]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem ordinateFejer_expansion {ι : Type*} [Fintype ι] (g : ι → ℝ) (L : ℕ) (τ : ℝ) :
    (∑ i, ∑ j, ordinateFejer L τ (g i - g j)) =
      ((L : ℝ) ^ 2)⁻¹ * ∑ r : Fin L, ∑ s : Fin L,
        Complex.normSq (∑ i, ordinatePhase (((r.val : ℝ) - (s.val : ℝ)) * τ) (g i)) := by
  unfold ordinateFejer
  simp_rw [← Finset.mul_sum]
  simp_rw [sub_mul, ordinatePhase_sub_freq, ordinatePhase_sub_arg]
  exact congrArg (fun u : ℝ => ((L : ℝ) ^ 2)⁻¹ * u)
    (ordinate_gram_identity (fun (r : Fin L) (i : ι) => ordinatePhase ((r.val : ℝ) * τ) (g i)))

private theorem ordinate_triangular_sum (A : ℕ → ℕ → ℝ)
    (hs : ∀ i j, A i j = A j i) (ht : ∀ i j, A (i+1) (j+1) = A i j) (L : ℕ) :
    (∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L, A i j) =
      (L : ℝ) * A 0 0 + 2 * ∑ d ∈ Finset.range L,
        ((L : ℝ) - ((d : ℝ) + 1)) * A (d+1) 0 := by
  have step (n : ℕ) :
      (∑ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n+1), A i j) =
        (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, A i j) + A 0 0 +
        2 * ∑ d ∈ Finset.range n, A (d+1) 0 := by
    have hr (d : ℕ) : A 0 (d+1) = A (d+1) 0 := hs _ _
    simp only [Finset.sum_range_succ', ht, hr, Finset.sum_add_distrib]
    ring
  induction L with
  | zero => simp
  | succ n ih =>
    have hw :
        (∑ d ∈ Finset.range (n+1), (((n+1 : ℕ) : ℝ) - ((d : ℝ)+1)) * A (d+1) 0) =
          (∑ d ∈ Finset.range n, ((n : ℝ) - ((d : ℝ)+1)) * A (d+1) 0) +
          ∑ d ∈ Finset.range n, A (d+1) 0 := by
      rw [Finset.sum_range_succ]
      simp only [Nat.cast_succ, sub_self, zero_mul, add_zero]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro d _
      ring
    rw [step, ih, hw, Nat.cast_succ]
    ring

theorem ordinateFejer_triangular_expansion {ι : Type*} [Fintype ι]
    (g : ι → ℝ) (L : ℕ) (τ : ℝ) :
    (∑ i, ∑ j, ordinateFejer L τ (g i - g j)) =
      ((L : ℝ)^2)⁻¹ * ((L : ℝ) * (Fintype.card ι : ℝ)^2 +
        2 * ∑ d ∈ Finset.range L, ((L : ℝ) - ((d : ℝ)+1)) *
          Complex.normSq (∑ i, ordinatePhase (((d : ℝ)+1)*τ) (g i))) := by
  let H (u : ℝ) := Complex.normSq (∑ i, ordinatePhase (u * τ) (g i))
  have hneg (u : ℝ) : H (-u) = H u := by
    simp only [H, neg_mul, ordinatePhase_neg_freq, ← map_sum, Complex.normSq_conj]
  let A (r s : ℕ) := H ((r : ℝ) - (s : ℝ))
  have hs (r s : ℕ) : A r s = A s r := by
    dsimp only [A]
    rw [← hneg ((s : ℝ) - (r : ℝ)), neg_sub]
  have ht (r s : ℕ) : A (r+1) (s+1) = A r s := by simp [A]
  have h00 : A 0 0 = (Fintype.card ι : ℝ)^2 := by
    simp [A, H, ordinatePhase, Complex.normSq_apply, pow_two]
  have hc (d : ℕ) : A (d+1) 0 = H ((d : ℝ)+1) := by simp [A]
  rw [ordinateFejer_expansion]
  apply congrArg (fun u : ℝ => ((L : ℝ)^2)⁻¹ * u)
  change (∑ r : Fin L, ∑ s : Fin L, A r.val s.val) = _
  simp_rw [Fin.sum_univ_eq_sum_range]
  let B (r : ℕ) := ∑ s ∈ Finset.range L, A r s
  change (∑ r : Fin L, B r.val) = _
  have hb : (∑ r : Fin L, B r.val) = ∑ r ∈ Finset.range L, B r := by
    apply Fin.sum_univ_eq_sum_range
  rw [hb]
  change (∑ r ∈ Finset.range L, ∑ s ∈ Finset.range L, A r s) = _
  simpa only [h00, hc, H] using ordinate_triangular_sum A hs ht L

theorem ordinateFejer_energy_floor {ι : Type*} [Fintype ι]
    (g : ι → ℝ) {L : ℕ} (hL : 0 < L) (τ : ℝ) :
    (Fintype.card ι : ℝ)^2 / (L : ℝ) ≤ ∑ i, ∑ j, ordinateFejer L τ (g i - g j) := by
  have hn : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  calc
    (Fintype.card ι : ℝ)^2 / (L : ℝ) =
        ((L : ℝ)^2)⁻¹ * ((L : ℝ) * (Fintype.card ι : ℝ)^2) := by
      field_simp [hn] <;> ring
    _ ≤ _ := by
      rw [ordinateFejer_triangular_expansion]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply le_add_of_nonneg_right
      apply mul_nonneg (by norm_num)
      apply Finset.sum_nonneg
      intro d hd
      apply mul_nonneg _ (Complex.normSq_nonneg _)
      apply sub_nonneg.mpr
      have hd' : d + 1 ≤ L := Finset.mem_range.mp hd
      exact_mod_cast hd'

theorem ordinateFejer_length_necessary {ι : Type*} [Fintype ι]
    (g : ι → ℝ) {L : ℕ} (hL : 0 < L) (τ : ℝ) (hN : 0 < Fintype.card ι)
    (he : (∑ i, ∑ j, ordinateFejer L τ (g i - g j)) ≤ 19 / 10 * (Fintype.card ι : ℝ)) :
    10 * (Fintype.card ι : ℝ) ≤ 19 * (L : ℝ) := by
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hNR : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  have hm := (div_le_iff₀ hLR).mp ((ordinateFejer_energy_floor g hL τ).trans he)
  by_contra! hlt
  nlinarith [mul_pos (sub_pos.mpr hlt) hNR]



end Problem
