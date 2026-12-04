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

set_option maxHeartbeats 1600000 in
theorem selberg_mollifier_lcm_diagonal (M : ℕ) (hM : 1 ≤ M) :
    ∃ w : ℕ → ℝ, w 1 = 1 ∧
      (∑ d ∈ Finset.Icc 1 M, ∑ e ∈ Finset.Icc 1 M,
        w d * w e / (Nat.lcm d e : ℝ)) =
      (∑ r ∈ Finset.Icc 1 M,
        (ArithmeticFunction.moebius r : ℝ) ^ 2 / (Nat.totient r : ℝ))⁻¹ := by
  classical
  let I := Finset.Icc 1 M
  let u (r : ℕ) : ℝ := ArithmeticFunction.moebius r
  let ph (r : ℕ) : ℝ := Nat.totient r
  let G := ∑ r ∈ I, u r ^ 2 / ph r
  have hmu (n : ℕ) : (∑ r ∈ n.divisors, u r) = if n = 1 then 1 else 0 := by
    have hz : (∑ r ∈ n.divisors, ArithmeticFunction.moebius r) =
        if n = 1 then (1 : ℤ) else 0 := by
      first
      | exact ArithmeticFunction.sum_moebius_eq n
      | exact ArithmeticFunction.sum_moebius n
      | calc
          _ = (ArithmeticFunction.moebius *
                (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n := by
              symm
              first | apply ArithmeticFunction.mul_coe_zeta_apply | exact?
          _ = _ := by
              have hh : ArithmeticFunction.moebius *
                  (ArithmeticFunction.zeta : ArithmeticFunction ℤ) = 1 := by
                first | exact ArithmeticFunction.moebius_mul_coe_zeta | exact?
              rw [hh]
              first | rfl | simp [ArithmeticFunction.one_apply]
      | exact?
    calc
      _ = ((∑ r ∈ n.divisors, ArithmeticFunction.moebius r : ℤ) : ℝ) := by simp [u]
      _ = _ := by rw [hz]; by_cases h : n = 1 <;> simp [h]
  have h1 : 1 ∈ I := Finset.mem_Icc.mpr ⟨le_rfl, hM⟩
  have hu1 : u 1 = 1 := by simpa using hmu 1
  have hG : 1 ≤ G := by
    have hh := Finset.single_le_sum (s := I) (f := fun r => u r ^ 2 / ph r)
      (fun r _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg (Nat.totient r))) h1
    simpa [G, hu1, ph] using hh
  have hG0 : G ≠ 0 := by linarith
  have hph (r : ℕ) (hr : r ∈ I) : ph r ≠ 0 := by
    have hp : 0 < r := (Finset.mem_Icc.mp hr).1
    have ht : 0 < Nat.totient r := by
      first | exact Nat.totient_pos.mpr hp | exact Nat.totient_pos hp | exact?
    change (Nat.totient r : ℝ) ≠ 0
    exact_mod_cast ht.ne'
  let y (r : ℕ) := (u r / ph r) / G
  -- Invert the upper divisibility sums, adjoining the largest index last.
  have solveCoords (K : ℕ) (b : ℕ → ℝ) :
      ∃ v : ℕ → ℝ, ∀ r ∈ Finset.Icc 1 K,
        (∑ d ∈ Finset.Icc 1 K, if r ∣ d then v d else 0) = b r := by
    induction K generalizing b with
    | zero => exact ⟨b, by simp⟩
    | succ k ih =>
      have hstep : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext d
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hout : k + 1 ∉ Finset.Icc 1 k := by simp
      obtain ⟨v, hv⟩ := ih (fun r => b r - (if r ∣ k + 1 then b (k + 1) else 0))
      let w (d : ℕ) := if d = k + 1 then b (k + 1) else v d
      refine ⟨w, ?_⟩
      intro r hr
      rw [hstep, Finset.sum_insert hout]
      have hs : (∑ d ∈ Finset.Icc 1 k, if r ∣ d then w d else 0) =
          ∑ d ∈ Finset.Icc 1 k, if r ∣ d then v d else 0 := by
        apply Finset.sum_congr rfl
        intro d hd
        have hle := (Finset.mem_Icc.mp hd).2
        have hne : d ≠ k + 1 := by omega
        simp [w, hne]
      rw [hs]
      by_cases heq : r = k + 1
      · subst r
        have hz : (∑ d ∈ Finset.Icc 1 k, if k + 1 ∣ d then v d else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro d hd
          obtain ⟨hpos, hle⟩ := Finset.mem_Icc.mp hd
          have hn : ¬ k + 1 ∣ d := by
            intro hh
            have := Nat.le_of_dvd hpos hh
            omega
          simp [hn]
        simp [w, hz]
      · obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hr
        have hr' : r ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hlo, by omega⟩
        rw [hv r hr']
        simp only [w, if_pos rfl] <;> ring
  obtain ⟨v, hv⟩ := solveCoords M y
  let V (r d : ℕ) := if r ∣ d then v d else 0
  have hy (r : ℕ) (hr : r ∈ I) : (∑ d ∈ I, V r d) = y r := hv r hr
  have expandDiv (n : ℕ) (hn : n ∈ I) (a : ℕ → ℝ) :
      (∑ r ∈ n.divisors, a r) = ∑ r ∈ I, if r ∣ n then a r else 0 := by
    obtain ⟨hnp, hnm⟩ := Finset.mem_Icc.mp hn
    have heq : n.divisors = I.filter (fun r => r ∣ n) := by
      ext r
      simp only [Nat.mem_divisors, Finset.mem_filter]
      constructor
      · rintro ⟨hd, _⟩
        exact ⟨Finset.mem_Icc.mpr
          ⟨Nat.pos_of_dvd_of_pos hd hnp, (Nat.le_of_dvd hnp hd).trans hnm⟩, hd⟩
      · exact fun h => ⟨h.2, by omega⟩
    rw [heq, Finset.sum_filter]
  refine ⟨fun d => (d : ℝ) * v d, ?_, ?_⟩
  · simp only [Nat.cast_one, one_mul]
    calc
      v 1 = ∑ d ∈ I, v d * (∑ r ∈ d.divisors, u r) := by
        simp [hmu, mul_ite, h1]
      _ = ∑ d ∈ I, ∑ r ∈ I, u r * V r d := by
        apply Finset.sum_congr rfl
        intro d hd
        rw [expandDiv d hd u, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        by_cases h : r ∣ d <;> simp [V, h, mul_comm]
      _ = ∑ r ∈ I, ∑ d ∈ I, u r * V r d := Finset.sum_comm
      _ = ∑ r ∈ I, u r * y r := by
        apply Finset.sum_congr rfl
        intro r hr
        rw [← Finset.mul_sum, hy r hr]
      _ = (∑ r ∈ I, u r ^ 2 / ph r) / G := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro r _
        dsimp only [y]
        ring
      _ = 1 := div_self hG0
  · have hpair (d e : ℕ) (hd : d ∈ I) (he : e ∈ I) :
        (d : ℝ) * v d * ((e : ℝ) * v e) / (Nat.lcm d e : ℝ) =
        ∑ r ∈ I, ph r * V r d * V r e := by
      have hdpos : 0 < d := (Finset.mem_Icc.mp hd).1
      have hepos : 0 < e := (Finset.mem_Icc.mp he).1
      have hgc : (Nat.gcd d e : ℝ) * (Nat.lcm d e : ℝ) = (d : ℝ) * e := by
        exact_mod_cast Nat.gcd_mul_lcm d e
      have hde : (0 : ℝ) < (d : ℝ) * e :=
        mul_pos (by exact_mod_cast hdpos) (by exact_mod_cast hepos)
      have hl : (Nat.lcm d e : ℝ) ≠ 0 := by
        intro hz
        rw [hz, mul_zero] at hgc
        linarith
      have hgI : Nat.gcd d e ∈ I := Finset.mem_Icc.mpr
        ⟨Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left d e) hdpos,
         (Nat.le_of_dvd hdpos (Nat.gcd_dvd_left d e)).trans (Finset.mem_Icc.mp hd).2⟩
      have ht : (∑ r ∈ (Nat.gcd d e).divisors, ph r) = (Nat.gcd d e : ℝ) := by
        dsimp only [ph]
        exact_mod_cast Nat.sum_totient (Nat.gcd d e)
      calc
        _ = (Nat.gcd d e : ℝ) * (v d * v e) := by
          first | apply (div_eq_iff hl).2 | apply (div_eq_iff₀ hl).2
          calc
            _ = ((d : ℝ) * e) * (v d * v e) := by ring
            _ = _ := by rw [← hgc]; ring
        _ = (∑ r ∈ I, if r ∣ Nat.gcd d e then ph r else 0) * (v d * v e) := by
          rw [← expandDiv _ hgI ph, ht]
        _ = _ := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro r _
          have hh : r ∣ Nat.gcd d e ↔ r ∣ d ∧ r ∣ e :=
            ⟨fun h => ⟨dvd_trans h (Nat.gcd_dvd_left d e),
                        dvd_trans h (Nat.gcd_dvd_right d e)⟩,
             fun h => Nat.dvd_gcd h.1 h.2⟩
          by_cases hrd : r ∣ d <;> by_cases hre : r ∣ e <;>
            simp [V, hh, hrd, hre, mul_assoc]
    calc
      _ = ∑ d ∈ I, ∑ e ∈ I, ∑ r ∈ I, ph r * V r d * V r e :=
        Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun e he => hpair d e hd he
      _ = ∑ d ∈ I, ∑ r ∈ I, ∑ e ∈ I, ph r * V r d * V r e :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ r ∈ I, ∑ d ∈ I, ∑ e ∈ I, ph r * V r d * V r e := Finset.sum_comm
      _ = ∑ r ∈ I, ph r * y r ^ 2 := by
        apply Finset.sum_congr rfl
        intro r hr
        calc
          _ = ∑ d ∈ I, (ph r * V r d) * y r := by
            apply Finset.sum_congr rfl
            intro d _
            rw [← Finset.mul_sum, hy r hr]
          _ = (ph r * (∑ d ∈ I, V r d)) * y r := by
            rw [Finset.mul_sum, Finset.sum_mul]
          _ = _ := by rw [hy r hr]; ring
      _ = G / G ^ 2 := by
        change _ = (∑ r ∈ I, u r ^ 2 / ph r) / G ^ 2
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro r hr
        dsimp only [y]
        field_simp [hph r hr, hG0] <;> ring
      _ = G⁻¹ := by field_simp [hG0] <;> ring



end Problem
