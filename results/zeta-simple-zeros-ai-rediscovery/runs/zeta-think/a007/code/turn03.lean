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

set_option maxHeartbeats 2400000 in
theorem harmonic_le_selberg_normalizer (M : ℕ) :
    (∑ n ∈ Finset.Icc 1 M, (n : ℝ)⁻¹) ≤
      ∑ r ∈ Finset.Icc 1 M,
        (ArithmeticFunction.moebius r : ℝ) ^ 2 / (Nat.totient r : ℝ) := by
  classical
  have peel (n : ℕ) (hn : 0 < n) (hne : n ≠ 1) :
      ∃ p k : ℕ, p.Prime ∧ n = p * k ∧ 0 < k ∧ k < n := by
    obtain ⟨p, hp, k, he⟩ := Nat.exists_prime_and_dvd hne
    have hk : 0 < k := by
      by_contra! hz
      have : k = 0 := by omega
      simp [this] at he
      omega
    refine ⟨p, k, hp, he, hk, ?_⟩
    simpa [he] using Nat.mul_lt_mul_of_pos_right hp.one_lt hk
  have powMono (a : ℕ) {i j : ℕ} (h : i ≤ j) : a ^ i ∣ a ^ j := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add]
    exact dvd_mul_right _ _
  have rep (n : ℕ) : 0 < n →
      ∃ r : ℕ, Squarefree r ∧ r ∣ n ∧ n ∣ r ^ n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      by_cases h1 : n = 1
      · subst n
        exact ⟨1, by simp, by simp, by simp⟩
      obtain ⟨p, k, hp, he, hk, hkn⟩ := peel n hn h1
      obtain ⟨r, hr, hrk, hkr⟩ := ih k hkn hk
      have aux (s : ℕ) (hs : Squarefree s) (hsn : s ∣ n) (hps : p ∣ s)
          (hrs : r ∣ s) : ∃ a : ℕ, Squarefree a ∧ a ∣ n ∧ n ∣ a ^ n := by
        refine ⟨s, hs, hsn, ?_⟩
        have hks : k ∣ s ^ k := hkr.trans (pow_dvd_pow_of_dvd hrs k)
        have hh : n ∣ s ^ (k + 1) := by
          simpa [he, pow_succ, Nat.mul_comm] using Nat.mul_dvd_mul hps hks
        exact hh.trans (powMono s (by omega))
      by_cases hpr : p ∣ r
      · refine aux r hr ?_ hpr dvd_rfl
        rw [he]
        exact hrk.trans (dvd_mul_left _ _)
      · have hc : p.Coprime r := hp.coprime_iff_not_dvd.mpr hpr
        have hsp : Squarefree p := by
          first | exact hp.squarefree | exact (Nat.prime_iff.mp hp).squarefree | exact?
        have hs : Squarefree (p * r) := by
          first
          | exact Nat.squarefree_mul.mpr ⟨hc, hsp, hr⟩
          | exact (Nat.squarefree_mul hc).mpr ⟨hsp, hr⟩
          | exact Nat.squarefree_mul_iff.mpr ⟨hc, hsp, hr⟩
          | simpa [Nat.squarefree_mul, hc, hsp, hr]
          | exact (squarefree_mul hc.isRelPrime).mpr ⟨hsp, hr⟩
          | exact?
        refine aux (p * r) hs ?_ (dvd_mul_right _ _) (dvd_mul_left _ _)
        rw [he]
        exact Nat.mul_dvd_mul dvd_rfl hrk
  have totSmooth (k : ℕ) : 0 < k → ∀ r : ℕ,
      (∀ p : ℕ, p.Prime → p ∣ k → p ∣ r) →
      (r * k).totient = k * r.totient := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk r hall
      by_cases h1 : k = 1
      · simp [h1]
      obtain ⟨p, m, hp, he, hm, hmk⟩ := peel k hk h1
      have hpk : p ∣ k := ⟨m, he⟩
      have hmd : m ∣ k := by rw [he]; exact dvd_mul_left _ _
      have hpr := hall p hp hpk
      have hprm : p ∣ r * m := hpr.trans (dvd_mul_right _ _)
      have hrec := ih m hmk hm r (fun q hq hqm => hall q hq (hqm.trans hmd))
      have hstep : (p * (r * m)).totient = p * (r * m).totient := by
        first
        | exact Nat.totient_mul_of_prime_of_dvd hp hprm
        | simpa only [Nat.mul_comm] using Nat.totient_mul_of_prime_of_dvd hp hprm
        | exact?
        | rw [Nat.mul_comm p (r * m), Nat.mul_comm p (r * m).totient]
          exact?
      calc
        (r * k).totient = (p * (r * m)).totient := by rw [he]; congr 1 <;> ring
        _ = p * (r * m).totient := hstep
        _ = k * r.totient := by rw [hrec, he]; ring
  let I := Finset.Icc 1 M
  let R (n : ℕ) := if hn : 0 < n then (rep n hn).choose else 1
  have hR (n : ℕ) (hn : 0 < n) :
      Squarefree (R n) ∧ R n ∣ n ∧ n ∣ R n ^ n := by
    simpa [R, hn] using (rep n hn).choose_spec
  have hRI (n : ℕ) (hn : n ∈ I) : R n ∈ I := by
    obtain ⟨hnp, hnm⟩ := Finset.mem_Icc.mp hn
    have hd := (hR n hnp).2.1
    exact Finset.mem_Icc.mpr
      ⟨Nat.pos_of_dvd_of_pos hd hnp, (Nat.le_of_dvd hnp hd).trans hnm⟩
  calc
    _ = ∑ r ∈ I, ∑ n ∈ I.filter (fun n => R n = r), (n : ℝ)⁻¹ := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro n hn
      simp [hRI n hn]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro r hr
      let A := I.filter (fun n => R n = r)
      change (∑ n ∈ A, (n : ℝ)⁻¹) ≤ _
      rcases A.eq_empty_or_nonempty with ha | ha
      · rw [ha, Finset.sum_empty]
        positivity
      have hrpos : 0 < r := (Finset.mem_Icc.mp hr).1
      have hs : Squarefree r := by
        obtain ⟨n, hn⟩ := ha
        obtain ⟨hnI, he⟩ := Finset.mem_filter.mp hn
        exact he ▸ (hR n (Finset.mem_Icc.mp hnI).1).1
      have hmu : (ArithmeticFunction.moebius r : ℝ) ^ 2 = 1 := by
        have hh : (ArithmeticFunction.moebius r) ^ 2 = (1 : ℤ) := by
          change (if Squarefree r then (-1 : ℤ) ^ _ else 0) ^ 2 = 1
          rw [if_pos hs, ← pow_mul, Nat.mul_comm, pow_mul]
          norm_num
        exact_mod_cast hh
      let X := r ^ M
      have hX : 0 < X := pow_pos hrpos _
      have hinfo (n : ℕ) (hn : n ∈ A) : 0 < n ∧ r ∣ n ∧ n ∣ X := by
        obtain ⟨hnI, he⟩ := Finset.mem_filter.mp hn
        obtain ⟨hnp, hnm⟩ := Finset.mem_Icc.mp hnI
        obtain ⟨_, hd, hpow⟩ := hR n hnp
        rw [he] at hd hpow
        exact ⟨hnp, hd, hpow.trans (powMono r hnm)⟩
      have hquot (n : ℕ) (hn : n ∈ A) : 0 < X / n :=
        Nat.div_pos (Nat.le_of_dvd hX (hinfo n hn).2.2) (hinfo n hn).1
      let f (n : ℕ) := r * (X / n)
      have hfd (n : ℕ) (hn : n ∈ A) : f n ∣ X := by
        obtain ⟨_, ⟨j, hj⟩, hd⟩ := hinfo n hn
        refine ⟨j, ?_⟩
        calc
          X = (X / n) * n := (Nat.div_mul_cancel hd).symm
          _ = f n * j := by dsimp only [f]; rw [hj]; ring
      have hinj : Set.InjOn f (↑A : Set ℕ) := by
        intro n hn m hm he
        have heq : X / n = X / m := Nat.eq_of_mul_eq_mul_left hrpos he
        have hh : (X / n) * n = (X / n) * m := by
          rw [Nat.div_mul_cancel (hinfo n hn).2.2, heq,
            Nat.div_mul_cancel (hinfo m hm).2.2]
        exact Nat.eq_of_mul_eq_mul_left (hquot n hn) hh
      have hsum : (∑ n ∈ A, (f n).totient) ≤ X := calc
        _ = ∑ t ∈ A.image f, t.totient := (Finset.sum_image hinj).symm
        _ ≤ ∑ t ∈ X.divisors, t.totient := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro t ht
            obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ht
            exact Nat.mem_divisors.mpr ⟨hfd n hn, hX.ne'⟩
          · intros; omega
        _ = X := Nat.sum_totient X
      have hfphi (n : ℕ) (hn : n ∈ A) : (f n).totient = (X / n) * r.totient := by
        apply totSmooth (X / n) (hquot n hn) r
        intro p hp hd
        have hh : X / n ∣ X := ⟨n, (Nat.div_mul_cancel (hinfo n hn).2.2).symm⟩
        exact hp.dvd_of_dvd_pow (show p ∣ r ^ M from hd.trans hh)
      have hscale : (∑ n ∈ A, (n : ℝ)⁻¹) * ((X : ℝ) * (r.totient : ℝ)) ≤ X := by
        rw [Finset.sum_mul]
        calc
          _ = ∑ n ∈ A, ((f n).totient : ℝ) := by
            apply Finset.sum_congr rfl
            intro n hn
            have hh : ((X / n : ℕ) : ℝ) * (n : ℝ) = (X : ℝ) := by
              exact_mod_cast Nat.div_mul_cancel (hinfo n hn).2.2
            have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (hinfo n hn).1.ne'
            rw [hfphi n hn, Nat.cast_mul, ← hh]
            field_simp [hn0] <;> ring
          _ ≤ _ := by exact_mod_cast hsum
      have ht : 0 < (r.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hrpos
      have hx : 0 < (X : ℝ) := by exact_mod_cast hX
      rw [hmu, le_div_iff₀ ht]
      by_contra! hbad
      have hh := mul_lt_mul_of_pos_right hbad hx
      nlinarith only [hh, hscale]



end Problem
