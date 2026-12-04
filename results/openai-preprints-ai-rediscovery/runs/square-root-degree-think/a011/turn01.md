```lean
namespace SignedSeptic

-- Integer weights allow overlapping patterns. Booleanity will be checked by
-- one quadratic inequality involving only cardinalities of pairwise unions.
def mass {ι : Type*} (s : Finset ι) : ℚ := (2 : ℚ)⁻¹ ^ s.card

private noncomputable def hit {ι : Type*} (z : ι) (s : Finset ι)
    (x : Cube ι) : ℝ := by
  classical
  exact if packHit s (fun _ => true) z x then 1 else 0

private theorem hit_mean {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι) (s : Finset ι) (hz : z ∉ s) :
    average (hit z s) = (mass s : ℝ) := by
  have H := pack_term_singleton z s hz (fun _ => true) z
  rw [coeffAvg (inferInstance : Fintype (Cube ι))] at H
  have he (x : Cube ι) :
      packTerm s (fun _ => true) z x * character {z} x = hit z s x := by
    by_cases h : packHit s (fun _ => true) z x <;>
      simp [hit, packTerm, character, h, pack_sign_sq]
  simp_rw [he] at H
  simpa [mass] using H

private theorem hit_product {ι : Type*} [DecidableEq ι]
    (z : ι) (s t : Finset ι) (x : Cube ι) :
    hit z s x * hit z t x = hit z (s ∪ t) x := by
  have he : packHit (s ∪ t) (fun _ => true) z x ↔
      packHit s (fun _ => true) z x ∧ packHit t (fun _ => true) z x := by
    constructor
    · intro h
      exact ⟨fun i hi => h i (Finset.mem_union_left _ hi),
        fun i hi => h i (Finset.mem_union_right _ hi)⟩
    · rintro ⟨hs,ht⟩ i hi
      exact (Finset.mem_union.mp hi).elim (hs i) (ht i)
  by_cases hs : packHit s (fun _ => true) z x <;>
    by_cases ht : packHit t (fun _ => true) z x <;>
    simp [hit, he, hs, ht]

private theorem integer_count_bits {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (z : ι) (s : κ → Finset ι) (w : κ → ℤ)
    (hz : ∀ a, z ∉ s a)
    (budget : (∑ a, ∑ b, (w a : ℚ) * w b * mass (s a ∪ s b)) ≤
      ∑ a, (w a : ℚ) * mass (s a)) :
    ∀ x : Cube ι, (∑ a, (w a : ℝ) * hit z (s a) x) = 0 ∨
      (∑ a, (w a : ℝ) * hit z (s a) x) = 1 := by
  classical
  let C (x : Cube ι) : ℝ := ∑ a, (w a : ℝ) * hit z (s a) x
  let Z (x : Cube ι) : ℤ :=
    ∑ a, if packHit (s a) (fun _ => true) z x then w a else 0
  have hint (x : Cube ι) : C x = (Z x : ℝ) := by
    simp only [C, Z, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : packHit (s a) (fun _ => true) z x <;> simp [hit,h]
  have hn (x : Cube ι) : 0 ≤ C x * C x - C x := by
    have hz' : 0 ≤ Z x * Z x - Z x := by
      rcases le_or_gt (Z x) 0 with h | h
      · nlinarith only [mul_nonneg_of_nonpos_of_nonpos h
          (show Z x - 1 ≤ 0 by omega)]
      · nlinarith only [mul_nonneg (show 0 ≤ Z x by omega)
          (show 0 ≤ Z x - 1 by omega)]
    rw [hint]
    exact_mod_cast hz'
  have first : average C = ∑ a, (w a : ℝ) * (mass (s a) : ℝ) := by
    dsimp only [C]
    rw [cut_avg_sum Finset.univ (fun a x => (w a : ℝ) * hit z (s a) x)]
    exact Finset.sum_congr rfl fun a _ => by rw [cut_avg_scale, hit_mean z _ (hz a)]
  have expand (x : Cube ι) : C x * C x =
      ∑ a, ∑ b, ((w a : ℝ) * w b) * hit z (s a ∪ s b) x := by
    dsimp only [C]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [← hit_product]; ring
  have second : average (fun x => C x * C x) =
      ∑ a, ∑ b, (w a : ℝ) * w b * (mass (s a ∪ s b) : ℝ) := by
    simp_rw [expand]
    rw [cut_avg_sum Finset.univ (fun a x =>
      ∑ b, ((w a : ℝ) * w b) * hit z (s a ∪ s b) x)]
    apply Finset.sum_congr rfl
    intro a _
    rw [cut_avg_sum Finset.univ (fun b x =>
      ((w a : ℝ) * w b) * hit z (s a ∪ s b) x)]
    apply Finset.sum_congr rfl
    intro b _
    rw [cut_avg_scale, hit_mean z _ (by simp [hz a, hz b])]
  have hb : (∑ a, ∑ b, (w a : ℝ) * w b * (mass (s a ∪ s b) : ℝ)) ≤
      ∑ a, (w a : ℝ) * (mass (s a) : ℝ) := by exact_mod_cast budget
  rw [← first, ← second] at hb
  unfold average at hb
  have hp : (0 : ℝ) < (Fintype.card (Cube ι) : ℝ)⁻¹ := by positivity
  have hs : (∑ x, (C x * C x - C x)) ≤ 0 := by
    rw [Finset.sum_sub_distrib]
    exact sub_nonpos.mpr ((mul_le_mul_iff_of_pos_left hp).mp hb)
  intro x
  change C x = 0 ∨ C x = 1
  have hl : C x * C x - C x ≤ 0 :=
    (Finset.single_le_sum (f := fun y => C y * C y - C y)
      (fun y _ => hn y) (Finset.mem_univ x)).trans hs
  have he : C x * (C x - 1) = 0 := by nlinarith only [hn x, hl]
  rcases mul_eq_zero.mp he with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith only [h])

theorem signed_pattern_seed {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (z : ι) (s : κ → Finset ι) (w : κ → ℤ)
    (k : ℕ) (hk : Odd k) (hz : ∀ a, z ∉ s a) (hw : ∀ a, (s a).card ≤ k)
    (budget : (∑ a, ∑ b, (w a : ℚ) * w b * mass (s a ∪ s b)) ≤
      ∑ a, (w a : ℚ) * mass (s a)) :
    ∃ f : Cube ι → ℝ, IsBoolean f ∧ average f = 0 ∧ fourierDegree f ≤ k ∧
      singletonSum f = 1 + 2 * ∑ a, (w a : ℝ) * (mass (s a) : ℝ) *
        (((s a).card : ℝ) - 1) := by
  classical
  let G (a : κ) := packGate z (fun _ : Unit => s a) (fun _ _ => true)
  have spec (a : κ) : average (G a) = 0 ∧ fourierDegree (G a) ≤ k ∧
      singletonSum (G a) = 1 + 2 * (mass (s a) : ℝ) * (((s a).card : ℝ) - 1) := by
    obtain ⟨_,hm,hd,hL⟩ := pack_gate_spec z (fun _ : Unit => s a)
      (fun _ _ => true) k hk (fun _ => hz a) (fun _ => hw a)
      (fun u v h => (h (Subsingleton.elim u v)).elim)
    refine ⟨hm,hd,?_⟩
    dsimp only [G]
    rw [hL]
    simp [sign, mass, nsmul_eq_mul] <;> ring
  let W : ℝ := ∑ a, (w a : ℝ)
  let F (x : Cube ι) :=
    (1-W) * character {z} x + ∑ a, (w a : ℝ) * G a x
  have point (x : Cube ι) : F x =
      (1 - 2 * ∑ a, (w a : ℝ) * hit z (s a) x) * sign (x z) := by
    have hG (a : κ) : G a x =
        sign (x z) - 2 * (hit z (s a) x * sign (x z)) := by
      by_cases h : packHit (s a) (fun _ => true) z x <;>
        simp [G, packGate, packTerm, hit, h]
    have he (a : κ) : (w a : ℝ) * G a x =
        (w a : ℝ) * sign (x z) -
          2 * (((w a : ℝ) * hit z (s a) x) * sign (x z)) := by rw [hG]; ring
    simp only [F, W, character, Finset.prod_singleton, he, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have coeff (S : Finset ι) : fourierCoeff F S =
      (1-W) * (if ({z} : Finset ι) = S then 1 else 0) +
        ∑ a, (w a : ℝ) * fourierCoeff (G a) S := by
    have addC (f g : Cube ι → ℝ) :
        fourierCoeff (fun x => f x + g x) S = fourierCoeff f S + fourierCoeff g S := by
      simp only [coeffAvg (inferInstance : Fintype (Cube ι)), average, add_mul,
        Finset.sum_add_distrib, mul_add]
    dsimp only [F]
    rw [addC, pack_coeff_scale, pack_coeff_ch, pack_coeff_sum]
    simp only [pack_coeff_scale]
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro x
    rcases integer_count_bits z s w hz budget x with h | h <;>
      cases b : x z <;> norm_num [point, h, b, sign]
  · have hG (a : κ) : fourierCoeff (G a) ∅ = 0 := by
      rw [coeffAvg (inferInstance : Fintype (Cube ι))]
      simpa [character] using (spec a).1
    have hF : fourierCoeff F ∅ = 0 := by simp [coeff,hG]
    rw [coeffAvg (inferInstance : Fintype (Cube ι))] at hF
    simpa [character] using hF
  · apply Finset.sup_le
    intro S hm
    by_contra! hbig
    have hid : ({z} : Finset ι) ≠ S := by
      rintro rfl
      obtain ⟨u,hu⟩ := hk
      simp only [Finset.card_singleton] at hbig
      omega
    have hG (a : κ) : fourierCoeff (G a) S = 0 := by
      by_contra hn
      have hh : S.card ≤ fourierDegree (G a) :=
        Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
      exact (Nat.not_le_of_lt hbig) (hh.trans (spec a).2.1)
    exact (Finset.mem_filter.mp hm).2 (by simp [coeff, hid, hG])
  · have swap : (∑ i : ι, ∑ a, (w a : ℝ) * fourierCoeff (G a) {i}) =
        ∑ a, (w a : ℝ) * singletonSum (G a) := calc
      _ = ∑ a, ∑ i : ι, (w a : ℝ) * fourierCoeff (G a) {i} := Finset.sum_comm
      _ = _ := by simp only [singletonSum, Finset.mul_sum]
    have he (a : κ) : (w a : ℝ) * singletonSum (G a) =
        (w a : ℝ) + 2 * ((w a : ℝ) * (mass (s a) : ℝ) * (((s a).card : ℝ)-1)) := by
      rw [(spec a).2.2]
      ring
    unfold singletonSum
    simp_rw [coeff]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, swap]
    simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [W] <;> ring

-- A search certificate on fifteen peripheral coordinates. All tests on the
-- proposed pattern family are rational; no cube evaluations are required.
theorem septic_of_gram_certificate {κ : Type*} [Fintype κ]
    (s : κ → Finset (Fin 16)) (w : κ → ℤ)
    (hz : ∀ a, (15 : Fin 16) ∉ s a) (hw : ∀ a, (s a).card ≤ 7)
    (budget : (∑ a, ∑ b, (w a : ℚ) * w b * mass (s a ∪ s b)) ≤
      ∑ a, (w a : ℚ) * mass (s a))
    (gain : (53 : ℚ)/64 ≤ ∑ a, (w a : ℚ) * mass (s a) * (((s a).card : ℚ)-1)) :
    ∃ f : Cube (Fin 16) → ℝ, IsBoolean f ∧ average f = 0 ∧
      fourierDegree f ≤ 7 ∧ Real.sqrt (fourierDegree f) < singletonSum f := by
  obtain ⟨f,hb,hm,hd,hL⟩ := signed_pattern_seed (15 : Fin 16) s w 7
    (by decide) hz hw budget
  have hg : (53 : ℝ)/64 ≤ ∑ a, (w a : ℝ) * (mass (s a) : ℝ) *
      (((s a).card : ℝ)-1) := by exact_mod_cast gain
  have hd' : (fourierDegree f : ℝ) ≤ 7 := by exact_mod_cast hd
  refine ⟨f,hb,hm,hd,?_⟩
  have hstrict : Real.sqrt (fourierDegree f) < 85/32 := by
    nlinarith only [Real.sq_sqrt (Nat.cast_nonneg (fourierDegree f) :
      (0 : ℝ) ≤ fourierDegree f), hd',
      sq_nonneg (Real.sqrt (fourierDegree f) - 85/32)]
  linarith only [hstrict,hL,hg]

end SignedSeptic
```
