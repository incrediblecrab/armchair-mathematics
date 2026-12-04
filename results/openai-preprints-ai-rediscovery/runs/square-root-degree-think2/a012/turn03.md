```lean
namespace SignedPacking

private noncomputable def hitInt {ι : Type*} (s : Finset ι) (m : Cube ι) (z : ι)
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
  simpa [e] using h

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

def pairWeight {ι : Type*} [DecidableEq ι] (s t : Finset ι) (a b : Cube ι) : ℤ :=
  if ∀ i ∈ s ∩ t, a i = b i then (2 : ℤ) ^ (s ∩ t).card else 0

def gain7 {ι : Type*} (s : Finset ι) (m : Cube ι) : ℤ :=
  3 - ((s.filter (fun i => m i = false)).card : ℤ)

private theorem pairWeight_seven {ι : Type*} [DecidableEq ι]
    (s t : Finset ι) (a b : Cube ι) (hs : s.card = 7) (ht : t.card = 7) :
    (pairWeight s t a b : ℝ) = 16384 * overlap s t a b := by
  classical
  have iffC : (∀ i ∈ s ∩ t, a i = b i) ↔ compatible s t a b :=
    ⟨fun h i hi hj => h i (Finset.mem_inter.mpr ⟨hi,hj⟩),
     fun h i hi => h i (Finset.mem_inter.mp hi).1 (Finset.mem_inter.mp hi).2⟩
  by_cases ok : compatible s t a b
  · have card := Finset.card_union_add_card_inter s t
    have hh : (s ∪ t).card + (s ∩ t).card = 14 := by omega
    have p : (2:ℝ)^(s ∪ t).card * (2:ℝ)^(s ∩ t).card = 16384 := by
      rw [← pow_add, hh]
      norm_num
    rw [pairWeight, if_pos (iffC.mpr ok), overlap, if_pos ok, inv_pow, ← p]
    push_cast <;> field_simp <;> ring
  · have hn : ¬ (∀ i ∈ s ∩ t, a i = b i) := fun h => ok (iffC.mp h)
    rw [pairWeight, if_neg hn, overlap, if_neg ok] <;> norm_num

theorem signed_septic_test {n : ℕ} {κ : Type*} [Fintype κ]
    (z : Fin n) (s : κ → Finset (Fin n)) (m : κ → Cube (Fin n)) (c : κ → ℤ)
    (hz : ∀ a, z ∉ s a) (hw : ∀ a, (s a).card = 7)
    (gram : (∑ a, c a * ∑ b, c b * pairWeight (s a) (s b) (m a) (m b)) ≤
      128 * ∑ a, c a)
    (score : 53 ≤ ∑ a, c a * gain7 (s a) (m a)) :
    ∃ f : Cube (Fin n) → ℝ, IsBoolean f ∧ average f = 0 ∧
      fourierDegree f ≤ 7 ∧ Real.sqrt 7 < singletonSum f := by
  classical
  have gr : (∑ a, (c a:ℝ) * ∑ b, (c b:ℝ) *
      (pairWeight (s a) (s b) (m a) (m b) : ℝ)) ≤ 128 * ∑ a, (c a:ℝ) := by
    exact_mod_cast gram
  have row (a : κ) : (c a:ℝ) * (∑ b, (c b:ℝ) *
      (pairWeight (s a) (s b) (m a) (m b) : ℝ)) =
      16384 * ((c a:ℝ) * ∑ b, (c b:ℝ) * overlap (s a) (s b) (m a) (m b)) := by
    have term (b : κ) : (c b:ℝ) * (pairWeight (s a) (s b) (m a) (m b):ℝ) =
        16384 * ((c b:ℝ) * overlap (s a) (s b) (m a) (m b)) := by
      rw [pairWeight_seven _ _ _ _ (hw a) (hw b)]
      ring
    simp_rw [term]
    rw [← Finset.mul_sum]
    ring
  simp_rw [row] at gr
  rw [← Finset.mul_sum] at gr
  have hG : (∑ a, (c a:ℝ) * ∑ b, (c b:ℝ) * overlap (s a) (s b) (m a) (m b)) ≤
      ∑ a, (c a:ℝ) * (2:ℝ)⁻¹ ^ (s a).card := by
    simp only [hw, ← Finset.sum_mul]
    norm_num
    linarith only [gr]
  obtain ⟨f, hb, hm, hd, hL⟩ := signed_cylinder_seed z s m c 7 (by decide)
    hz (fun a => (hw a).le) hG
  have sg (a : κ) : 1 + (∑ i ∈ s a, sign (m a i)) = -2 * (gain7 (s a) (m a):ℝ) := by
    have pt (i : Fin n) : sign (m a i) =
        (if m a i = false then (2:ℝ) else 0) - 1 := by
      cases m a i <;> norm_num [sign]
    simp_rw [pt]
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter]
    simp [gain7, hw, nsmul_eq_mul] <;> ring
  have term (a : κ) : (c a:ℝ) * ((2:ℝ)⁻¹ ^ (s a).card *
      (1 + ∑ i ∈ s a, sign (m a i))) =
      (-1/64:ℝ) * ((c a:ℝ) * (gain7 (s a) (m a):ℝ)) := by
    rw [sg, hw]
    norm_num <;> ring
  simp_rw [term] at hL
  rw [← Finset.mul_sum] at hL
  have sc : (53:ℝ) ≤ ∑ a, (c a:ℝ) * (gain7 (s a) (m a):ℝ) := by exact_mod_cast score
  refine ⟨f, hb, hm, hd, lt_of_lt_of_le ?_ (show 85/32 ≤ singletonSum f by linarith)⟩
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7),
    sq_nonneg (Real.sqrt 7 - 85/32), Real.sqrt_nonneg 7,
    (show (0:ℝ) < 85/32 by norm_num)]

/-- Subtract this many copies of a repair cylinder. Here `h` is its
weighted overlap with the original family and `g` its singleton gain. -/
def repairShift (h g : ℤ) : ℤ :=
  if h % 128 = 0 ∧ 0 < g then h / 128 - 1 else h / 128

def repairDebt (h q : ℤ) : ℤ := 128*q*(q+1) - 2*h*q

/-- Among all integer shifts, minimize the change in Gram defect, then
maximize the change in singleton score. Disjoint repair cylinders have
no cross terms, so their shifts can be chosen independently. -/
theorem optimal_repair_shift (h g q : ℤ) :
    repairDebt h (repairShift h g) ≤ repairDebt h q ∧
      (repairDebt h (repairShift h g) = repairDebt h q →
        -q*g ≤ -(repairShift h g)*g) := by
  let u := h / 128
  let r := h % 128
  have hr : 0 ≤ r := Int.emod_nonneg _ (by decide)
  have hr' : r < 128 := Int.emod_lt_of_pos _ (by decide)
  have hh : h = 128*u + r := by dsimp [u,r]; omega
  have diff (a : ℤ) : repairDebt h a - repairDebt h u =
      (a-u)*(128*(a-u+1)-2*r) := by
    unfold repairDebt
    linear_combination (-2*(a-u))*hh
  have gap (a : ℤ) (ha : a < u-1 ∨ u < a) : repairDebt h u < repairDebt h a := by
    apply sub_pos.mp
    rw [diff]
    rcases ha with ha | ha
    · exact mul_pos_of_neg_of_neg (by omega) (by omega)
    · exact mul_pos (by omega) (by omega)
  have prev : repairDebt h (u-1) = repairDebt h u + 2*r := by
    linarith only [diff (u-1)]
  change repairDebt h (if r = 0 ∧ 0 < g then u-1 else u) ≤ repairDebt h q ∧ _
  by_cases take : r = 0 ∧ 0 < g
  · have es : repairShift h g = u-1 := if_pos take
    have eqd : repairDebt h (u-1) = repairDebt h u := by rw [prev, take.1]; ring
    rw [if_pos take, es, eqd]
    by_cases a : q = u-1
    · subst q; rw [eqd]; simp
    by_cases b : q = u
    · subst q
      refine ⟨le_rfl, fun _ => ?_⟩
      linarith only [take.2]
    · have lt := gap q (by omega)
      exact ⟨lt.le, fun e => (lt.ne e).elim⟩
  · have es : repairShift h g = u := if_neg take
    rw [if_neg take, es]
    by_cases a : q = u
    · subst q; simp
    by_cases b : q = u-1
    · subst q
      rw [prev]
      refine ⟨by omega, fun e => ?_⟩
      have rz : r = 0 := by omega
      have hg : g ≤ 0 := by by_contra! hp; exact take ⟨rz,hp⟩
      linarith only [hg]
    · have lt := gap q (by omega)
      exact ⟨lt.le, fun e => (lt.ne e).elim⟩

end SignedPacking
```
