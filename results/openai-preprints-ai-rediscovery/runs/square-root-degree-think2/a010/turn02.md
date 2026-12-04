```lean
namespace SignedNewton

private noncomputable def mass {ι : Type*} (s : Finset ι) : ℝ :=
  (2 : ℝ)⁻¹ ^ s.card

private noncomputable def hit {ι : Type*} (s : Finset ι) (z : ι) (x : Cube ι) : ℤ := by
  classical
  exact if packHit s (fun _ => true) z x then 1 else 0

private theorem hit_union {ι : Type*} [DecidableEq ι]
    (s t : Finset ι) (z : ι) (x : Cube ι) :
    hit (s ∪ t) z x = hit s z x * hit t z x := by
  classical
  have hh : packHit (s ∪ t) (fun _ => true) z x ↔
      packHit s (fun _ => true) z x ∧ packHit t (fun _ => true) z x := by
    constructor
    · intro h
      exact ⟨fun i hi => h i (Finset.mem_union.mpr (Or.inl hi)),
        fun i hi => h i (Finset.mem_union.mpr (Or.inr hi))⟩
    · rintro ⟨hs,ht⟩ i hi
      rcases Finset.mem_union.mp hi with h | h
      · exact hs i h
      · exact ht i h
  by_cases hs : packHit s (fun _ => true) z x <;>
    by_cases ht : packHit t (fun _ => true) z x <;> simp [hit, hh, hs, ht]

private theorem term_eq {ι : Type*} (s : Finset ι) (z : ι) (x : Cube ι) :
    packTerm s (fun _ => true) z x = (hit s z x : ℝ) * sign (x z) := by
  classical
  by_cases h : packHit s (fun _ => true) z x <;> simp [packTerm, hit, h]

private theorem mean_hit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (z : ι) (hz : z ∉ s) :
    average (fun x => (hit s z x : ℝ)) = mass s := by
  have h := pack_term_singleton z s hz (fun _ => true) z
  rw [coeffAvg (inferInstance : Fintype (Cube ι))] at h
  simpa [character, term_eq, mul_assoc, pack_sign_sq, mass] using h

theorem signed_newton_seed {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (z : ι) (s : κ → Finset ι) (c : κ → ℤ) (k : ℕ) (hk : Odd k)
    (hz : ∀ a, z ∉ s a) (hw : ∀ a, (s a).card ≤ k)
    (energy :
      (∑ a, ∑ b, ((c a : ℝ) * (c b : ℝ)) * mass (s a ∪ s b)) ≤
        ∑ a, (c a : ℝ) * mass (s a)) :
    ∃ f : Cube ι → ℝ, IsBoolean f ∧ average f = 0 ∧ fourierDegree f ≤ k ∧
      singletonSum f = 1 + 2 * ∑ a, (c a : ℝ) * mass (s a) * ((s a).card - 1 : ℝ) := by
  classical
  let v (x : Cube ι) : ℤ := ∑ a, c a * hit (s a) z x
  let T (a : κ) := packTerm (s a) (fun _ => true) z
  let f (x : Cube ι) := sign (x z) - 2 * ∑ a, (c a : ℝ) * T a x
  have hu (a b : κ) : z ∉ s a ∪ s b := by simp [hz]
  have av : average (fun x => (v x : ℝ)) = ∑ a, (c a : ℝ) * mass (s a) := by
    simp only [v, Int.cast_sum, Int.cast_mul]
    rw [cut_avg_sum Finset.univ (fun a x => (c a : ℝ) * (hit (s a) z x : ℝ))]
    simp_rw [cut_avg_scale, mean_hit _ z (hz _)]
  have vv (x : Cube ι) : (v x : ℝ) * (v x : ℝ) =
      ∑ a, ∑ b, ((c a : ℝ) * (c b : ℝ)) * (hit (s a ∪ s b) z x : ℝ) := by
    simp only [v, Int.cast_sum, Int.cast_mul, Finset.sum_mul, Finset.mul_sum, hit_union]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  have avv : average (fun x => (v x : ℝ) * (v x : ℝ)) =
      ∑ a, ∑ b, ((c a : ℝ) * (c b : ℝ)) * mass (s a ∪ s b) := by
    simp_rw [vv]
    rw [cut_avg_sum Finset.univ (fun a x =>
      ∑ b, ((c a : ℝ) * (c b : ℝ)) * (hit (s a ∪ s b) z x : ℝ))]
    apply Finset.sum_congr rfl
    intro a _
    rw [cut_avg_sum Finset.univ (fun b x =>
      ((c a : ℝ) * (c b : ℝ)) * (hit (s a ∪ s b) z x : ℝ))]
    exact Finset.sum_congr rfl fun b _ => by rw [cut_avg_scale, mean_hit _ z (hu a b)]
  let gap (x : Cube ι) : ℝ := (v x : ℝ) * (v x : ℝ) - (v x : ℝ)
  have nonneg (x : Cube ι) : 0 ≤ gap x := by
    have h : 0 ≤ v x * (v x - 1) := by
      by_cases h : v x ≤ 0
      · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
      · exact mul_nonneg (by omega) (by omega)
    have h' : (0 : ℝ) ≤ (v x : ℝ) * ((v x : ℝ) - 1) := by exact_mod_cast h
    dsimp [gap]
    linarith
  have ag : average gap ≤ 0 := by
    have e : average gap = average (fun x => (v x : ℝ) * (v x : ℝ)) -
        average (fun x => (v x : ℝ)) := by
      simp only [average, gap, Finset.sum_sub_distrib, mul_sub]
    rw [e, avv, av]
    exact sub_nonpos.mpr energy
  have sg : (∑ x, gap x) ≤ 0 := by
    by_contra! h
    exact (not_lt_of_ge ag) (show 0 < average gap from mul_pos (by positivity) h)
  have bits (x : Cube ι) : (v x : ℝ) = 0 ∨ (v x : ℝ) = 1 := by
    have h : gap x ≤ 0 :=
      (Finset.single_le_sum (f := gap) (fun y _ => nonneg y) (Finset.mem_univ x)).trans sg
    have e := le_antisymm h (nonneg x)
    change (v x : ℝ) * (v x : ℝ) - (v x : ℝ) = 0 at e
    have ez : (v x : ℝ) * ((v x : ℝ) - 1) = 0 := by linarith
    rcases mul_eq_zero.mp ez with h₀ | h₁
    · exact Or.inl h₀
    · exact Or.inr (sub_eq_zero.mp h₁)
  have form (x : Cube ι) : f x = sign (x z) * (1 - 2 * (v x : ℝ)) := by
    dsimp only [f, T, v]
    simp only [term_eq, Int.cast_sum, Int.cast_mul, ← mul_assoc, ← Finset.sum_mul]
    ring
  have coeff (S : Finset ι) : fourierCoeff f S =
      (if ({z} : Finset ι) = S then 1 else 0) -
        2 * ∑ a, (c a : ℝ) * fourierCoeff (T a) S := by
    have sub (u w : Cube ι → ℝ) : fourierCoeff (fun x => u x - w x) S =
        fourierCoeff u S - fourierCoeff w S := by
      simp only [coeffAvg (inferInstance : Fintype (Cube ι)), average, sub_mul,
        Finset.sum_sub_distrib, mul_sub]
    have idz : (fun x : Cube ι => sign (x z)) = character {z} := by
      funext x; simp [character]
    dsimp only [f]
    rw [sub, idz, pack_coeff_ch, pack_coeff_scale, pack_coeff_sum]
    simp_rw [pack_coeff_scale]
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [form]
    rcases bits x with h | h <;> cases b : x z <;> norm_num [h, sign]
  · have zeroT (a : κ) : fourierCoeff (T a) ∅ = 0 := by
      rw [show T a = packTerm (s a) (fun _ => true) z from rfl, pack_coeff_at z _ (hz a)]
      simp [packLift]
    have e : fourierCoeff f ∅ = 0 := by simp [coeff, zeroT]
    rw [coeffAvg (inferInstance : Fintype (Cube ι))] at e
    simpa [character] using e
  · apply Finset.sup_le
    intro S hm
    by_contra! hbig
    obtain ⟨j,hj⟩ := hk
    have hn : ({z} : Finset ι) ≠ S := by
      rintro rfl
      simp only [Finset.card_singleton] at hbig
      omega
    have zh (a : κ) : fourierCoeff (T a) S = 0 := by
      rw [show T a = packTerm (s a) (fun _ => true) z from rfl, pack_coeff_at z _ (hz a)]
      apply if_neg
      rintro ⟨hsub,heq⟩
      have hc := (Finset.card_le_card hsub).trans (hw a)
      by_cases he : Even (S.erase z).card
      · rw [packLift, if_pos he] at heq
        have h := congrArg Finset.card heq
        rw [Finset.card_insert_of_notMem (Finset.notMem_erase z S)] at h
        obtain ⟨u,hu'⟩ := he
        omega
      · rw [packLift, if_neg he] at heq
        have h := congrArg Finset.card heq
        omega
    exact (Finset.mem_filter.mp hm).2 (by simp [coeff, hn, zh])
  · have row (a : κ) : (∑ i, fourierCoeff (T a) {i}) =
        mass (s a) * (1 - ((s a).card : ℝ)) := by
      simp_rw [T, pack_term_singleton z (s a) (hz a)]
      rw [← Finset.mul_sum]
      apply congrArg ((2 : ℝ)⁻¹ ^ (s a).card * ·)
      have split (i : ι) :
          (if i = z then (1 : ℝ) else if i ∈ s a then sign true else 0) =
            (if i = z then 1 else 0) - (if i ∈ s a then 1 else 0) := by
        by_cases hi : i = z
        · subst i; simp [hz]
        · by_cases hi' : i ∈ s a <;> simp [hi, hi', sign]
      simp_rw [split]
      simp [Finset.sum_sub_distrib]
    unfold singletonSum
    simp_rw [coeff]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm]
    simp_rw [← Finset.mul_sum, row]
    have opp (a : κ) : (c a : ℝ) * (mass (s a) * (1 - ((s a).card : ℝ))) =
        -((c a : ℝ) * mass (s a) * (((s a).card : ℝ) - 1)) := by ring
    simp [opp, Finset.sum_neg_distrib]

end SignedNewton

namespace ParityCompletion

noncomputable def part {ι : Type*} [Fintype ι] (h : Cube ι → ℝ)
    (U : Finset (Finset ι)) (x : Cube ι) : ℝ :=
  ∑ s ∈ U, fourierCoeff h s * character s x

/-- An integrality test for Boolean completion. In particular, take `U` to be
the masks of size at most seven on fourteen coordinates. Switching the signs
of all other coefficients then gives the missing parity slice. -/
theorem integral_projection {ι : Type*} [Fintype ι] (h : Cube ι → ℝ)
    (hb : IsBoolean h) (U : Finset (Finset ι))
    (hi : ∀ x, ∃ z : ℤ, part h U x = (z : ℝ)) :
    ∀ x, part h U x = 0 ∨ part h U x = h x := by
  classical
  let p := part h U
  have pair (g : Cube ι → ℝ) : average (fun x => p x * g x) =
      ∑ s ∈ U, fourierCoeff h s * fourierCoeff g s := by
    calc
      _ = average (fun x => ∑ s ∈ U, fourierCoeff h s * (g x * character s x)) := by
        apply congrArg average
        funext x
        dsimp only [p, part]
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
        rw [cut_avg_sum U (fun s x => fourierCoeff h s * (g x * character s x))]
        exact Finset.sum_congr rfl fun s _ => by
          rw [cut_avg_scale, coeffAvg (inferInstance : Fintype (Cube ι)) g s]
  have proj (s : Finset ι) (hs : s ∈ U) : fourierCoeff p s = fourierCoeff h s := by
    dsimp only [p, part]
    rw [pack_coeff_sum]
    simp [pack_coeff_scale, pack_coeff_ch, mul_ite, hs]
  let D (x : Cube ι) := p x * p x - p x * h x
  have E : average D = 0 := by
    have e : average D = average (fun x => p x * p x) - average (fun x => p x * h x) := by
      simp only [D, average, Finset.sum_sub_distrib, mul_sub]
    rw [e, pair p, pair h]
    exact sub_eq_zero.mpr (Finset.sum_congr rfl fun s hs => by rw [proj s hs])
  have NN (z : ℤ) : (0 : ℝ) ≤ (z : ℝ) * ((z : ℝ) - 1) := by
    have hn : 0 ≤ z * (z-1) := by
      by_cases hz : z ≤ 0
      · exact mul_nonneg_of_nonpos_of_nonpos hz (by omega)
      · exact mul_nonneg (by omega) (by omega)
    exact_mod_cast hn
  have nn (x : Cube ι) : 0 ≤ D x := by
    obtain ⟨z,hz⟩ := hi x
    change p x = (z : ℝ) at hz
    dsimp only [D]
    rcases hb x with e | e
    · rw [hz,e]
      have hn := NN (-z)
      push_cast at hn
      nlinarith only [hn]
    · rw [hz,e]
      nlinarith only [NN z]
  unfold average at E
  have Z : ∑ x, D x = 0 := (mul_eq_zero.mp E).resolve_left (by positivity)
  intro x
  have Zx : D x = 0 := le_antisymm
    ((Finset.single_le_sum (f := D) (fun y _ => nn y) (Finset.mem_univ x)).trans Z.le) (nn x)
  have prod0 : p x * (p x - h x) = 0 := by rw [mul_sub]; exact Zx
  exact (mul_eq_zero.mp prod0).imp_right sub_eq_zero.mp

end ParityCompletion
```
