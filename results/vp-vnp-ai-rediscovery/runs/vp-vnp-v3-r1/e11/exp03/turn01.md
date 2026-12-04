```lean
theorem rs_quadratic_mul {A : Type} [CommSemiring A]
    (u a b c d : A) (hu : u * u = u + 1) :
    (a + u*b) * (c + u*d) = (a*c + b*d) + u*(a*d + b*c + b*d) := by
  calc
    _ = a*c + u*(a*d + b*c) + (u*u)*(b*d) := by ring
    _ = _ := by rw [hu]; ring

theorem rs_F4_polynomial_mul {L V : Type} [Field L] [Algebra (ZMod 2) L]
    (u : L) (hu : u * u = u + 1) (a b c d : MvPolynomial V (ZMod 2)) :
    let lift := MvPolynomial.map (algebraMap (ZMod 2) L) (σ := V)
    (lift a + C u * lift b) * (lift c + C u * lift d) =
      lift (a*c + b*d) + C u * lift (a*d + b*c + b*d) := by
  dsimp only
  simp only [map_add, map_mul]
  apply rs_quadratic_mul
  simpa only [map_mul, map_add, map_one] using
    congrArg (C : L →+* MvPolynomial V L) hu

def rsSeen {A : Type} (l : ℕ → A) (s : ℕ) (p : A) : Prop :=
  ∃ k < s, l k = p

def rsLegal {K V : Type} [CommSemiring K] (S : MvPolynomial V K → Prop)
    (p : MvPolynomial V K) : Prop :=
  (∃ v : V, p = X v) ∨ (∃ c : K, p = C c) ∨
  (∃ a b, S a ∧ S b ∧ p = a+b) ∨ (∃ a b, S a ∧ S b ∧ p = a*b)

theorem rsLegal_mono {K V : Type} [CommSemiring K]
    {S T : MvPolynomial V K → Prop} (h : ∀ p, S p → T p)
    {p} (hp : rsLegal S p) : rsLegal T p := by
  rcases hp with hx | hc | ⟨a,b,ha,hb,he⟩ | ⟨a,b,ha,hb,he⟩
  · exact Or.inl hx
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr (Or.inl ⟨a,b,h a ha,h b hb,he⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a,b,h a ha,h b hb,he⟩))

structure RSTape (K V : Type) [CommSemiring K] where
  len : ℕ
  cell : ℕ → MvPolynomial V K
  valid : ∀ k, rsLegal (rsSeen cell k) (cell k)

namespace RSTape

variable {K V : Type} [CommSemiring K]

def empty : RSTape K V where
  len := 0
  cell _ := C 0
  valid _ := Or.inr (Or.inl ⟨0,rfl⟩)

def Has (t : RSTape K V) := rsSeen t.cell t.len

def snoc (t : RSTape K V) (p : MvPolynomial V K) (hp : rsLegal t.Has p) :
    RSTape K V where
  len := t.len+1
  cell j := if j < t.len then t.cell j else p
  valid k := by
    by_cases hk : k < t.len
    · rw [if_pos hk]
      apply rsLegal_mono ?_ (t.valid k)
      rintro q ⟨i,hi,he⟩
      exact ⟨i,hi,by simpa only [if_pos (hi.trans hk)] using he⟩
    · rw [if_neg hk]
      apply rsLegal_mono ?_ hp
      rintro q ⟨i,hi,he⟩
      exact ⟨i,lt_of_lt_of_le hi (Nat.le_of_not_gt hk),
        by simpa only [if_pos hi] using he⟩

theorem snoc_old (t : RSTape K V) {p q} (hp : rsLegal t.Has p) (hq : t.Has q) :
    (t.snoc p hp).Has q := by
  obtain ⟨i,hi,he⟩ := hq
  exact ⟨i,Nat.lt_succ_of_lt hi,by simpa [snoc,hi] using he⟩

theorem snoc_new (t : RSTape K V) {p} (hp : rsLegal t.Has p) :
    (t.snoc p hp).Has p := by
  exact ⟨t.len,Nat.lt_succ_self _,by simp [snoc]⟩

theorem computes (t : RSTape K V) {p s} (hp : t.Has p) (hs : t.len ≤ s) :
    Computes p s := by
  obtain ⟨o,ho,he⟩ := hp
  refine ⟨t.cell,?_,o,lt_of_lt_of_le ho hs,he⟩
  intro k _
  rcases t.valid k with hx | hc |
    ⟨a,b,⟨i,hi,hai⟩,⟨j,hj,hbj⟩,hab⟩ | ⟨a,b,⟨i,hi,hai⟩,⟨j,hj,hbj⟩,hab⟩
  · exact Or.inl hx
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr (Or.inl ⟨i,hi,j,hj,by simpa [hai,hbj] using hab⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i,hi,j,hj,by simpa [hai,hbj] using hab⟩))

end RSTape

#check Finsupp.mapRange
#check MvPolynomial.coeff_C_mul
#check MvPolynomial.coeff_map
#check MvPolynomial.coeff_sum
#check Module.Basis.sum_repr
#check Module.Basis.repr_self
#check AdjoinRoot.eval₂_root
```
