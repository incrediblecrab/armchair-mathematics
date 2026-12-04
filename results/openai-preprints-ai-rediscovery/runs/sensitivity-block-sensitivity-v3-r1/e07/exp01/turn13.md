```lean
namespace DegreeTransport

noncomputable def delta {I : Type} (f : (I → Bool) → Bool) (S : Finset I)
    (x : I → Bool) : Bool := decide (f (flip x S) ≠ f x)

def Coord {I : Type} : ℕ → ((I → Bool) → Bool) → Prop
  | 0, f => ∀ x y, f x = f y
  | d+1, f => ∀ i : I, Coord d (delta f {i})

private theorem commute {I : Type} (x : I → Bool) (A B : Finset I) :
    flip (flip x A) B = flip (flip x B) A := by
  classical
  funext k
  by_cases ha : k ∈ A <;> by_cases hb : k ∈ B <;> simp [flip, ha, hb]

private theorem exchange_bits (a b c d : Bool) :
    decide (decide (a ≠ b) ≠ decide (c ≠ d)) =
      decide (decide (a ≠ c) ≠ decide (b ≠ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem exchange {I : Type} (f : (I → Bool) → Bool) (A B : Finset I) :
    delta (delta f A) B = delta (delta f B) A := by
  funext x
  unfold delta
  rw [commute x B A]
  exact exchange_bits _ _ _ _

private theorem constant_of_stationary {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (stay : ∀ i x, f (flip x {i}) = f x) : Coord 0 f := by
  classical
  intro x y
  have move (S : Finset I) : f (flip x S) = f x := by
    induction S using Finset.induction_on with
    | empty =>
      have e : flip x ∅ = x := by funext k; simp [flip]
      rw [e]
    | @insert i T hi ih =>
      have e : flip x (insert i T) = flip (flip x T) {i} := by
        funext k
        by_cases hk : k = i
        · subst k; simp [flip, hi]
        · simp [flip, hk]
      rw [e, stay, ih]
  let S := Finset.univ.filter fun k => y k ≠ x k
  have e : flip x S = y := by
    funext k
    cases hx : x k <;> cases hy : y k <;> simp [flip, S, hx, hy]
  exact (e ▸ move S).symm

theorem degree_delta {I : Type} [Fintype I] (d : ℕ) (f : (I → Bool) → Bool)
    (hd : Coord (d+1) f) (S : Finset I) : Coord d (delta f S) := by
  induction d generalizing f with
  | zero =>
    apply constant_of_stationary
    intro i x
    have hc : delta f {i} (flip x S) = delta f {i} x :=
      hd i (flip x S) x
    have hz : delta (delta f {i}) S x = false := by
      unfold delta at hc ⊢
      rw [hc]
      simp
    rw [exchange] at hz
    change decide (delta f S (flip x {i}) ≠ delta f S x) = false at hz
    simpa using hz
  | succ d ih =>
    intro i
    rw [exchange]
    exact ih _ (hd i)

abbrev V (I : Type) := I → ZMod 2

def decode {I : Type} (v : V I) : I → Bool := fun i => decide (v i ≠ 0)
def encode {I : Type} (x : I → Bool) : V I := fun i => if x i then 1 else 0

private theorem bit_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  change (a : Fin 2) = 0 ∨ a = 1
  omega

def bitsEquiv (I : Type) : V I ≃ (I → Bool) where
  toFun := decode
  invFun := encode
  left_inv v := by
    funext i
    rcases bit_cases (v i) with h | h <;> simp [decode, encode, h]
  right_inv x := by
    funext i
    cases h : x i <;> simp [decode, encode, h]

noncomputable def positions {I : Type} [Fintype I] (v : V I) : Finset I :=
  Finset.univ.filter fun i => v i ≠ 0

theorem decode_sub {I : Type} [Fintype I] (u a : V I) :
    decode (u-a) = flip (decode u) (positions a) := by
  classical
  funext i
  rcases bit_cases (u i) with hu | hu <;> rcases bit_cases (a i) with ha | ha <;>
    simp [decode, Pi.sub_apply, flip, positions, hu, ha]

noncomputable def supp {I : Type} [Fintype I] (f : (I → Bool) → Bool) :
    Finset (V I) := Finset.univ.filter fun v => f (decode v) = true

theorem to_translation_degree {I : Type} [Fintype I]
    (der : Finset (V I) → V I → Finset (V I))
    (mem_der : ∀ S a x, x ∈ der S a ↔ ¬ (x ∈ S ↔ x-a ∈ S))
    (Deg : ℕ → Finset (V I) → Prop)
    (base : ∀ S, S = ∅ ∨ S = Finset.univ → Deg 0 S)
    (step : ∀ d S, (∀ a, Deg d (der S a)) → Deg (d+1) S)
    (d : ℕ) (f : (I → Bool) → Bool) (hd : Coord d f) :
    Deg d (supp f) := by
  classical
  induction d generalizing f with
  | zero =>
    apply base
    let x : I → Bool := fun _ => false
    cases hx : f x with
    | false =>
      apply Or.inl
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      have h := (Finset.mem_filter.mp hv).2
      have e := (hd (decode v) x).trans hx
      simp_all
    | true =>
      apply Or.inr
      exact Finset.eq_univ_of_forall fun v => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hd (decode v) x).trans hx⟩
  | succ d ih =>
    apply step
    intro a
    have eq : der (supp f) a = supp (delta f (positions a)) := by
      ext v
      rw [mem_der]
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, delta,
        decide_eq_true_eq, ← decode_sub]
      cases f (decode v) <;> cases f (decode (v-a)) <;> decide
    rw [eq]
    exact ih _ (degree_delta d f hd _)

theorem weight_preserved {I : Type} [Fintype I] (f : (I → Bool) → Bool) :
    (supp f).card = (Finset.univ.filter fun x => f x = true).card := by
  classical
  let e := bitsEquiv I
  have h : (supp f).map e.toEmbedding = Finset.univ.filter fun x => f x = true := by
    ext x
    constructor
    · intro hx
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
    · intro hx
      apply Finset.mem_map.mpr
      refine ⟨e.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply x⟩
      change f (e (e.symm x)) = true
      rw [e.apply_symm_apply]
      exact (Finset.mem_filter.mp hx).2
  rw [← h, Finset.card_map]

theorem exceptional_count {I : Type} [Fintype I] (m : ℕ) (hm : 0 < m)
    (w : I → ℕ) (active : ∀ i, 0 < w i)
    (gap : ∀ i, 2*w i < 3*m → w i = m)
    (budget : (∑ i, w i) ≤ 32*m) :
    (Finset.univ.filter fun i => w i ≠ m).card + 2*Fintype.card I ≤ 64 := by
  classical
  let E := Finset.univ.filter fun i => w i ≠ m
  have lo (i : I) : (2 + (if w i ≠ m then 1 else 0)) * m ≤ 2*w i := by
    by_cases h : w i = m
    · simp [h]
    · have h' := not_lt.mp (mt (gap i) h)
      simpa [h] using h'
  have ind : (∑ i, if w i ≠ m then (1 : ℕ) else 0) = E.card := by
    rw [← Finset.sum_filter]
    simp [E]
  have total : (E.card + 2*Fintype.card I)*m ≤ 64*m := by
    calc
      _ = ∑ i, (2 + (if w i ≠ m then 1 else 0))*m := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib, ind]
        simp [Nat.mul_comm, Nat.add_comm]
      _ ≤ ∑ i, 2*w i := Finset.sum_le_sum fun i _ => lo i
      _ = 2*(∑ i, w i) := (Finset.mul_sum ..).symm
      _ ≤ 64*m := by omega
  by_contra! h
  exact (not_lt_of_ge total) (Nat.mul_lt_mul_of_pos_right h hm)

end DegreeTransport
```
