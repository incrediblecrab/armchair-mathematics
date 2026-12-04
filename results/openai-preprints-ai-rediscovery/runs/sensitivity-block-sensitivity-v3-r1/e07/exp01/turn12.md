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

-- Coordinate degree drops under *every* translation difference.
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

def bitsEquiv (I : Type) : V I ≃ (I → Bool) where
  toFun := decode
  invFun := encode
  left_inv v := by
    funext i
    change (if decide (v i ≠ 0) then 1 else 0) = v i
    generalize v i = a
    fin_cases a <;> decide
  right_inv x := by
    funext i
    cases h : x i <;> simp [decode, encode, h]

noncomputable def positions {I : Type} [Fintype I] (v : V I) : Finset I :=
  Finset.univ.filter fun i => v i ≠ 0

theorem decode_sub {I : Type} [Fintype I] (u a : V I) :
    decode (u-a) = flip (decode u) (positions a) := by
  classical
  funext i
  simp only [decode, Pi.sub_apply, flip, positions, Finset.mem_filter,
    Finset.mem_univ, true_and]
  generalize u i = x
  generalize a i = y
  fin_cases x <;> fin_cases y <;> decide

noncomputable def supp {I : Type} [Fintype I] (f : (I → Bool) → Bool) :
    Finset (V I) := Finset.univ.filter fun v => f (decode v) = true

-- Interface to RMWeight.deriv and RMWeight.DegreeLE. Only their
-- membership rule and defining recursion are needed.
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

end DegreeTransport
```
