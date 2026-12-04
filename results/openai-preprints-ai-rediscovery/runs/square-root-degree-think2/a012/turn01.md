```lean
namespace SignedPacking

private def hitInt {ι : Type*} (s : Finset ι) (m : Cube ι) (z : ι)
    (x : Cube ι) : ℤ := by
  classical
  exact if packHit s m z x then 1 else 0

def compatible {ι : Type*} (s t : Finset ι) (a b : Cube ι) : Prop :=
  ∀ i ∈ s, i ∈ t → a i = b i

noncomputable def overlap {ι : Type*} [DecidableEq ι] (s t : Finset ι)
    (a b : Cube ι) : ℝ := by
  classical
  exact if compatible s t a b then (2 : ℝ)⁻¹ ^ (s ∪ t).card else 0

private theorem hit_mass {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι) (s : Finset ι) (hz : z ∉ s) (m : Cube ι) :
    average (fun x => (hitInt s m z x : ℝ)) = (2 : ℝ)⁻¹ ^ s.card := by
  have h := pack_term_singleton z s hz m z
  rw [coeffAvg (inferInstance : Fintype (Cube ι))] at h
  have e (x : Cube ι) :
      packTerm s m z x * character {z} x = (hitInt s m z x : ℝ) := by
    by_cases q : packHit s m z x <;>
      simp [packTerm, hitInt, character, q, pack_sign_sq]
  simpa only [e, if_pos rfl, mul_one] using h

private theorem hit_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι) (s t : Finset ι) (hs : z ∉ s) (ht : z ∉ t) (a b : Cube ι) :
    average (fun x => (hitInt s a z x : ℝ) * (hitInt t b z x : ℝ)) =
      overlap s t a b := by
  classical
  by_cases hab : compatible s t a b
  · let m : Cube ι := fun i => if i ∈ s then a i else b i
    have ma {i : ι} (hi : i ∈ s) : m i = a i := if_pos hi
    have mb {i : ι} (hi : i ∈ t) : m i = b i := by
      by_cases h : i ∈ s
      · exact (ma h).trans (hab i h hi)
      · exact if_neg h
    have eh (x : Cube ι) :
        packHit (s ∪ t) m z x ↔ packHit s a z x ∧ packHit t b z x := by
      constructor
      · intro h
        exact ⟨fun i hi => by
          simpa only [ma hi] using h i (Finset.mem_union_left t hi),
          fun i hi => by
          simpa only [mb hi] using h i (Finset.mem_union_right s hi)⟩
      · rintro ⟨ha,hb⟩ i hi
        rcases Finset.mem_union.mp hi with h | h
        · rw [ma h]; exact ha i h
        · rw [mb h]; exact hb i h
    have e (x : Cube ι) :
        (hitInt s a z x : ℝ) * (hitInt t b z x : ℝ) =
          (hitInt (s ∪ t) m z x : ℝ) := by
      by_cases h : packHit s a z x <;> by_cases j : packHit t b z x <;>
        simp [hitInt, eh, h, j]
    simp_rw [e]
    simpa [overlap, hab] using hit_mass z (s ∪ t) (by simp [hs, ht]) m
  · have e (x : Cube ι) :
        (hitInt s a z x : ℝ) * (hitInt t b z x : ℝ) = 0 := by
      by_cases h : packHit s a z x
      · have j : ¬ packHit t b z x := fun j => hab
          (fun i hi hj => pack_bit_unique _ _ _ _ (h i hi) (j i hj))
        simp [hitInt, j]
      · simp [hitInt, h]
    simp [e, average, overlap, hab]

/-- A signed, possibly overlapping family of cylinders synthesizes a balanced gate.
The quadratic overlap test replaces all pointwise Booleanity checks. -/
theorem signed_cylinder_seed {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (z : ι) (s : κ → Finset ι) (m : κ → Cube ι) (c : κ → ℤ)
    (k : ℕ) (hk : Odd k) (hz : ∀ a, z ∉ s a) (hw : ∀ a, (s a).card ≤ k)
    (hGram : (∑ a, (c a : ℝ) * ∑ b, (c b : ℝ) * overlap (s a) (s b) (m a) (m b))
      ≤ ∑ a, (c a : ℝ) * (2 : ℝ)⁻¹ ^ (s a).card) :
    ∃ f : Cube ι → ℝ, IsBoolean f ∧ average f = 0 ∧ fourierDegree f ≤ k ∧
      singletonSum f =
        1 - 2 * ∑ a, (c a : ℝ) * ((2 : ℝ)⁻¹ ^ (s a).card *
          (1 + ∑ i ∈ s a, sign (m a i))) := by
  classical
  let B (a : κ) (x : Cube ι) : ℝ := hitInt (s a) (m a) z x
  let N (x : Cube ι) : ℤ := ∑ a, c a * hitInt (s a) (m a) z x
  let R (x : Cube ι) : ℝ := N x
  have form (x : Cube ι) : R x = ∑ a, (c a : ℝ) * B a x := by
    simp [R, N, B]
  have expand (g : Cube ι → ℝ) :
      average (fun x => R x * g x) =
        ∑ a, (c a : ℝ) * average (fun x => g x * B a x) := by
    calc
      _ = average (fun x => ∑ a, (c a : ℝ) * (g x * B a x)) := by
        apply congrArg average
        funext x
        rw [form, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => by ring
      _ = _ := by
        rw [cut_avg_sum Finset.univ (fun a x => (c a : ℝ) * (g x * B a x))]
        exact Finset.sum_congr rfl fun a _ => cut_avg_scale _ _
  have bm (a : κ) : average (B a) = (2 : ℝ)⁻¹ ^ (s a).card :=
    hit_mass z (s a) (hz a) (m a)
  have bp (a b : κ) : average (fun x => B a x * B b x) =
      overlap (s a) (s b) (m a) (m b) :=
    hit_pair z (s a) (s b) (hz a) (hz b) (m a) (m b)
  have lin : average R = ∑ a, (c a : ℝ) * (2 : ℝ)⁻¹ ^ (s a).card := by
    simpa only [mul_one, one_mul, bm] using expand (fun _ => 1)
  have quad : average (fun x => R x * R x) =
      ∑ a, (c a : ℝ) * ∑ b, (c b : ℝ) * overlap (s a) (s b) (m a) (m b) := by
    rw [expand R]
    simp_rw [expand (B _), bp]
  have nonneg (x : Cube ι) : 0 ≤ R x * R x - R x := by
    by_cases h : N x ≤ 0
    · have h' : R x ≤ 0 := by dsimp [R]; exact_mod_cast h
      nlinarith only [h', sq_nonneg (R x)]
    · have h' : (1 : ℤ) ≤ N x := by omega
      have h₁ : 1 ≤ R x := by dsimp [R]; exact_mod_cast h'
      nlinarith only [mul_nonneg (show 0 ≤ R x by linarith) (sub_nonneg.mpr h₁)]
  have av : average (fun x => R x * R x - R x) ≤ 0 := by
    have e : average (fun x => R x * R x - R x) =
        average (fun x => R x * R x) - average R := by
      simp only [average, Finset.sum_sub_distrib, mul_sub]
    rw [e, quad, lin]
    exact sub_nonpos.mpr hGram
  have total : (∑ x, (R x * R x - R x)) = 0 := by
    apply le_antisymm _ (Finset.sum_nonneg fun x _ => nonneg x)
    by_contra! h
    exact (not_lt_of_ge av) (mul_pos (by positivity : 0 < (Fintype.card (Cube ι) : ℝ)⁻¹) h)
  have binary (x : Cube ι) : R x = 0 ∨ R x = 1 := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => nonneg x)).mp total
      x (Finset.mem_univ x)
    have h' : R x * (R x - 1) = 0 := by linarith only [h]
    rcases mul_eq_zero.mp h' with q | q
    · exact Or.inl q
    · exact Or.inr (sub_eq_zero.mp q)
  let F (x : Cube ι) := sign (x z) -
    2 * ∑ a, (c a : ℝ) * packTerm (s a) (m a) z x
  have pt (a : κ) (x : Cube ι) :
      packTerm (s a) (m a) z x = B a x * sign (x z) := by
    by_cases h : packHit (s a) (m a) z x <;> simp [packTerm, B, hitInt, h]
  have fval (x : Cube ι) : F x = sign (x z) * (1 - 2 * R x) := by
    dsimp only [F]
    simp_rw [pt, ← mul_assoc, ← Finset.sum_mul]
    rw [form]
    ring
  have fc (S : Finset ι) : fourierCoeff F S =
      (if ({z} : Finset ι) = S then 1 else 0) -
        2 * ∑ a, (c a : ℝ) * fourierCoeff (packTerm (s a) (m a) z) S := by
    have sub (f g : Cube ι → ℝ) :
        fourierCoeff (fun x => f x - g x) S = fourierCoeff f S - fourierCoeff g S := by
      simp only [coeffAvg (inferInstance : Fintype (Cube ι)), average, sub_mul,
        Finset.sum_sub_distrib, mul_sub]
    have hid : (fun x : Cube ι => sign (x z)) = character {z} := by
      funext x; simp [character]
    unfold F
    rw [sub, hid, pack_coeff_ch, pack_coeff_scale, pack_coeff_sum]
    simp_rw [pack_coeff_scale]
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [fval]
    rcases binary x with h | h <;> cases j : x z <;> norm_num [h, sign, j]
  · have h0 (a : κ) : fourierCoeff (packTerm (s a) (m a) z) ∅ = 0 := by
      rw [pack_coeff_at z (s a) (hz a)]
      simp [packLift]
    have h : fourierCoeff F ∅ = 0 := by simp [fc, h0]
    rw [coeffAvg (inferInstance : Fintype (Cube ι))] at h
    simpa [character] using h
  · apply Finset.sup_le
    intro S hS
    by_contra! hbig
    obtain ⟨v,hv⟩ := hk
    have hne : ({z} : Finset ι) ≠ S := by
      rintro rfl
      simp only [Finset.card_singleton] at hbig
      omega
    have h0 (a : κ) : fourierCoeff (packTerm (s a) (m a) z) S = 0 := by
      rw [pack_coeff_at z (s a) (hz a)]
      apply if_neg
      rintro ⟨hsub,heq⟩
      have hcard := (Finset.card_le_card hsub).trans (hw a)
      by_cases he : Even (S.erase z).card
      · rw [packLift, if_pos he] at heq
        have hh := congrArg Finset.card heq
        rw [Finset.card_insert_of_notMem (Finset.notMem_erase z S)] at hh
        obtain ⟨u,hu⟩ := he
        omega
      · rw [packLift, if_neg he] at heq
        have hh := congrArg Finset.card heq
        omega
    exact (Finset.mem_filter.mp hS).2 (by simp [fc, hne, h0])
  · have selfsum (a : κ) :
        (∑ i : ι, fourierCoeff (packTerm (s a) (m a) z) {i}) =
          (2 : ℝ)⁻¹ ^ (s a).card * (1 + ∑ i ∈ s a, sign (m a i)) := by
      simp_rw [pack_term_singleton z (s a) (hz a) (m a)]
      rw [← Finset.mul_sum]
      congr 1
      have split (i : ι) :
          (if i = z then 1 else if i ∈ s a then sign (m a i) else 0) =
          (if i = z then 1 else 0) + (if i ∈ s a then sign (m a i) else 0) := by
        by_cases h : i = z <;> simp [h, hz a]
      simp_rw [split]
      rw [Finset.sum_add_distrib]
      have hfilter : Finset.univ.filter (fun i => i ∈ s a) = s a := by ext; simp
      simp [← Finset.sum_filter, hfilter]
    unfold singletonSum
    simp_rw [fc]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm]
    simp_rw [← Finset.mul_sum, selfsum]
    simp

end SignedPacking
```
