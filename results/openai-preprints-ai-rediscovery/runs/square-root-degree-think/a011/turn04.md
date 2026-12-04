```lean
namespace SignedSeptic

set_option maxRecDepth 8192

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
  have liftRat (x y : ℚ) (h : x ≤ y) : (x : ℝ) ≤ (y : ℝ) := by exact_mod_cast h
  have hg := liftRat _ _ gain
  push_cast at hg
  have hd' : (fourierDegree f : ℝ) ≤ 7 := by exact_mod_cast hd
  have hs : Real.sqrt (7 : ℝ) < 85/32 := by
    by_contra! h
    have hh := mul_self_le_mul_self (show (0 : ℝ) ≤ 85/32 by norm_num) h
    nlinarith only [hh, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)]
  refine ⟨f,hb,hm,hd,?_⟩
  calc
    Real.sqrt (fourierDegree f) ≤ Real.sqrt 7 := Real.sqrt_le_sqrt hd'
    _ < 85/32 := hs
    _ = 1 + 2 * (53/64) := by norm_num
    _ ≤ 1 + 2 * ∑ a, (w a : ℝ) * (mass (s a) : ℝ) * (((s a).card : ℝ)-1) :=
      add_le_add (le_refl (1 : ℝ))
        (mul_le_mul_of_nonneg_left hg (by norm_num : (0 : ℝ) ≤ 2))
    _ = singletonSum f := hL.symm

private theorem sparse_zeta {ι κ : Type*} [DecidableEq ι] [Fintype κ]
    (p : κ → Finset ι) (c : κ → ℚ)
    (h : ∀ a, (∑ i, if p i ⊆ p a then c i else 0) = 0)
    (g : Finset ι → ℚ) : (∑ i, c i * g (p i)) = 0 := by
  classical
  let U := Finset.univ.image p
  let R (u : Finset ι) := ∑ i, if p i = u then c i else 0
  have regroup (v : Finset ι → ℚ) :
      (∑ i, c i * v (p i)) = ∑ u ∈ U, R u * v u := by
    symm
    simp only [R, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    have hi : p i ∈ U := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rw [Finset.sum_eq_single (p i)]
    · simp
    · intro u _ hne
      simp [Ne.symm hne]
    · exact fun hn => (hn hi).elim
  have vanish (k : ℕ) : ∀ u ∈ U, u.card = k → R u = 0 := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro u hu huk
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hu
      have hc : (∑ v ∈ U, R v * (if v ⊆ u then 1 else 0)) = 0 := by
        rw [← regroup (fun v => if v ⊆ u then 1 else 0)]
        simpa [mul_ite, hi] using h i
      rw [Finset.sum_eq_single u] at hc
      · simpa using hc
      · intro v hv hne
        by_cases hsub : v ⊆ u
        · have hlt : v.card < k := calc
            v.card < u.card := Finset.card_lt_card (lt_of_le_of_ne hsub hne)
            _ = k := huk
          simp [ih v.card hlt v hv rfl]
        · simp [hsub]
      · exact fun hn => (hn hu).elim
  rw [regroup]
  exact Finset.sum_eq_zero fun u hu => by rw [vanish u.card u hu rfl, zero_mul]

theorem gram_of_pair_union_tests {ι κ : Type*} [DecidableEq ι] [Fintype κ]
    (s : κ → Finset ι) (w : κ → ℤ)
    (binary : ∀ a b, let v := ∑ j, if s j ⊆ s a ∪ s b then w j else 0
      0 ≤ v ∧ v ≤ 1) :
    (∑ a, ∑ b, (w a : ℚ) * w b * mass (s a ∪ s b)) =
      ∑ a, (w a : ℚ) * mass (s a) := by
  classical
  let p (i : κ × κ) := s i.1 ∪ s i.2
  let c (i : κ × κ) : ℚ :=
    (w i.1 : ℚ) * w i.2 - (if i.2 = i.1 then (w i.1 : ℚ) else 0)
  let B (a : κ) (t : Finset ι) : ℚ := if s a ⊆ t then w a else 0
  let V (t : Finset ι) := ∑ a, B a t
  have bits (a b : κ) : V (s a ∪ s b) = 0 ∨ V (s a ∪ s b) = 1 := by
    let t := s a ∪ s b
    let v : ℤ := ∑ j, if s j ⊆ t then w j else 0
    have hv : 0 ≤ v ∧ v ≤ 1 := binary a b
    have he : (v : ℚ) = V t := by
      simp only [v, V, Int.cast_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : s j ⊆ t <;> simp [B,hj]
    change V t = 0 ∨ V t = 1
    rcases (show v = 0 ∨ v = 1 by omega) with h | h
    · left; simpa [h] using he.symm
    · right; simpa [h] using he.symm
  have term (t : Finset ι) (a b : κ) :
      (if p (a,b) ⊆ t then c (a,b) else 0) =
        B a t * B b t - (if b = a then B a t else 0) := by
    have sub : s a ∪ s b ⊆ t ↔ s a ⊆ t ∧ s b ⊆ t := by
      constructor
      · intro h
        exact ⟨fun j hj => h (Finset.mem_union_left _ hj),
          fun j hj => h (Finset.mem_union_right _ hj)⟩
      · rintro ⟨ha,hb⟩ j hj
        exact (Finset.mem_union.mp hj).elim (@ha j) (@hb j)
    by_cases hba : b = a
    · subst b
      by_cases ha : s a ⊆ t <;> simp [p,c,B,ha]
    · by_cases ha : s a ⊆ t <;> by_cases hb : s b ⊆ t <;> simp [p,c,B,sub,ha,hb,hba]
  have rows (i : κ × κ) : (∑ j, if p j ⊆ p i then c j else 0) = 0 := by
    have he : (∑ j, if p j ⊆ p i then c j else 0) =
        V (p i) * V (p i) - V (p i) := by
      rw [Fintype.sum_prod_type]
      simp_rw [term]
      simp [V, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [he]
    rcases bits i.1 i.2 with h | h <;> change V (p i) = _ at h <;> simp [h]
  have hh := sparse_zeta p c rows mass
  rw [Fintype.sum_prod_type] at hh
  simp [c, p, sub_mul, ite_mul, Finset.sum_sub_distrib] at hh
  exact sub_eq_zero.mp hh

theorem septic_of_pair_union_tests {κ : Type*} [Fintype κ]
    (s : κ → Finset (Fin 16)) (w : κ → ℤ)
    (hz : ∀ a, (15 : Fin 16) ∉ s a) (hw : ∀ a, (s a).card ≤ 7)
    (binary : ∀ a b, let v := ∑ j, if s j ⊆ s a ∪ s b then w j else 0
      0 ≤ v ∧ v ≤ 1)
    (gain : (53 : ℚ)/64 ≤ ∑ a, (w a : ℚ) * mass (s a) * (((s a).card : ℚ)-1)) :
    ∃ f : Cube (Fin 16) → ℝ, IsBoolean f ∧ average f = 0 ∧
      fourierDegree f ≤ 7 ∧ Real.sqrt (fourierDegree f) < singletonSum f :=
  septic_of_gram_certificate s w hz hw (gram_of_pair_union_tests s w binary).le gain

-- On a fixed dictionary there is just one binary variable per support:
-- its containment sum, not its generally signed Möbius coefficient.
def valAt {ι κ : Type*} [DecidableEq ι] [Fintype κ]
    (s : κ → Finset ι) (v : κ → ℤ) (t : Finset ι) : ℤ :=
  ∑ j, if s j ⊆ t then v j else 0

def lowerSum {ι κ : Type*} [DecidableEq ι] [Fintype κ]
    (s : κ → Finset ι) (v : κ → ℤ) (a : κ) : ℤ :=
  ∑ j, if s j < s a then v j else 0

private theorem valAt_split {ι κ : Type*} [DecidableEq ι] [Fintype κ]
    (s : κ → Finset ι) (inj : Function.Injective s) (v : κ → ℤ) (a : κ) :
    valAt s v (s a) = lowerSum s v a + v a := by
  classical
  have term (j : κ) : (if s j ⊆ s a then v j else 0) =
      (if s j < s a then v j else 0) + (if j = a then v a else 0) := by
    by_cases h : j = a
    · subst j; simp
    · have ne : s j ≠ s a := fun e => h (inj e)
      by_cases sub : s j ⊆ s a
      · have lt : s j < s a := lt_of_le_of_ne sub ne
        simp [sub, lt, h]
      · have nlt : ¬s j < s a := fun lt => sub lt.le
        simp [sub, nlt, h]
  calc
    _ = ∑ j, ((if s j < s a then v j else 0) + (if j = a then v a else 0)) :=
      Finset.sum_congr rfl fun j _ => term j
    _ = _ := by simp [lowerSum, Finset.sum_add_distrib]

private theorem lower_congr {ι κ : Type*} [DecidableEq ι] [Fintype κ]
    {s : κ → Finset ι} {v w : κ → ℤ} {a : κ}
    (h : ∀ j, s j < s a → v j = w j) : lowerSum s v a = lowerSum s w a := by
  unfold lowerSum
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : s j < s a
  · simp [e, h j e]
  · simp [e]

def lowBits {ι κ : Type*} [DecidableEq ι] [Fintype κ]
    (s : κ → Finset ι) (b : κ → Bool) : ℕ → κ → ℤ
  | 0, a => if b a then 1 else 0
  | n+1, a => (if b a then 1 else 0) - lowerSum s (lowBits s b n) a

private theorem lowBits_stable {ι κ : Type*} [DecidableEq ι] [Fintype κ]
    (s : κ → Finset ι) (b : κ → Bool) (n : ℕ) :
    ∀ a, (s a).card ≤ n → lowBits s b (n+1) a = lowBits s b n a := by
  induction n with
  | zero =>
    intro a ha
    have none (j : κ) : ¬s j < s a := by
      intro h
      have := Finset.card_lt_card h
      omega
    simp [lowBits, lowerSum, none]
  | succ n ih =>
    intro a ha
    change (if b a then (1 : ℤ) else 0) - lowerSum s (lowBits s b (n+1)) a =
      (if b a then (1 : ℤ) else 0) - lowerSum s (lowBits s b n) a
    apply congrArg ((if b a then (1 : ℤ) else 0) - ·)
    apply lower_congr
    intro j hj
    exact ih j (by have := Finset.card_lt_card hj; omega)

theorem valAt_lowBits {ι κ : Type*} [DecidableEq ι] [Fintype κ]
    (s : κ → Finset ι) (inj : Function.Injective s) (b : κ → Bool)
    (n : ℕ) (a : κ) (ha : (s a).card ≤ n) :
    valAt s (lowBits s b n) (s a) = if b a then 1 else 0 := by
  rw [valAt_split s inj]
  have h := lowBits_stable s b n a ha
  change (if b a then (1 : ℤ) else 0) - lowerSum s (lowBits s b n) a =
    lowBits s b n a at h
  omega

theorem lowBits_recovers_weights {ι κ : Type*} [DecidableEq ι] [Fintype κ]
    (s : κ → Finset ι) (inj : Function.Injective s) (b : κ → Bool) (w : κ → ℤ)
    (fit : ∀ a, valAt s w (s a) = if b a then 1 else 0) (n : ℕ) :
    ∀ a, (s a).card ≤ n → lowBits s b n a = w a := by
  induction n with
  | zero =>
    intro a ha
    have none (j : κ) : ¬s j < s a := by
      intro h
      have := Finset.card_lt_card h
      omega
    have h := fit a
    rw [valAt_split s inj] at h
    simpa [lowBits, lowerSum, none] using h.symm
  | succ n ih =>
    intro a ha
    have eqL : lowerSum s (lowBits s b n) a = lowerSum s w a := by
      apply lower_congr
      intro j hj
      exact ih j (by have := Finset.card_lt_card hj; omega)
    have h := fit a
    rw [valAt_split s inj] at h
    change (if b a then (1 : ℤ) else 0) - lowerSum s (lowBits s b n) a = w a
    rw [eqL]
    omega

def price : ℕ → ℤ
  | 0 => -64
  | 2 => 16
  | 3 => 16
  | 4 => 12
  | 5 => 8
  | 6 => 5
  | 7 => 3
  | _ => 0

private theorem price_eq (k : ℕ) (hk : k ≤ 7) :
    (price k : ℚ) = 64 * ((2 : ℚ)⁻¹ ^ k) * ((k : ℚ)-1) := by
  interval_cases k <;> norm_num [price]

theorem septic_of_dictionary_bits {κ : Type*} [Fintype κ]
    (s : κ → Finset (Fin 16)) (inj : Function.Injective s) (b : κ → Bool)
    (hz : ∀ a, (15 : Fin 16) ∉ s a) (hw : ∀ a, (s a).card ≤ 7)
    (outside : ∀ a c, (¬ ∃ j, s j = s a ∪ s c) →
      let v := valAt s (lowBits s b 7) (s a ∪ s c)
      0 ≤ v ∧ v ≤ 1)
    (gain : 53 ≤ ∑ a, lowBits s b 7 a * price (s a).card) :
    ∃ f : Cube (Fin 16) → ℝ, IsBoolean f ∧ average f = 0 ∧
      fourierDegree f ≤ 7 ∧ Real.sqrt (fourierDegree f) < singletonSum f := by
  classical
  let w := lowBits s b 7
  apply septic_of_pair_union_tests s w hz hw
  · intro a c
    change 0 ≤ valAt s w (s a ∪ s c) ∧ valAt s w (s a ∪ s c) ≤ 1
    by_cases h : ∃ j, s j = s a ∪ s c
    · obtain ⟨j,hj⟩ := h
      have he : valAt s w (s a ∪ s c) = if b j then 1 else 0 := by
        rw [← hj]
        exact valAt_lowBits s inj b 7 j (hw j)
      rw [he]
      cases b j <;> decide
    · exact outside a c h
  · have gi : (53 : ℤ) ≤ ∑ a, w a * price (s a).card := gain
    have gq : (53 : ℚ) ≤ ∑ a, (w a : ℚ) * (price (s a).card : ℚ) := by
      exact_mod_cast gi
    have eqn : (∑ a, (w a : ℚ) * (price (s a).card : ℚ)) =
        64 * ∑ a, (w a : ℚ) * mass (s a) * (((s a).card : ℚ)-1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [price_eq _ (hw a)]
      unfold mass
      ring
    rw [eqn] at gq
    linarith only [gq]

end SignedSeptic
```
