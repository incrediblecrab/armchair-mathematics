```lean
namespace PairSeed

variable {I : Type} [Fintype I]

def bit (b : Bool) : ℕ := if b then 1 else 0

noncomputable def mass (f : (I → Bool) → Bool) : ℕ :=
  ∑ x, bit (f x)

noncomputable def diff (f : (I → Bool) → Bool) (i : I) (x : I → Bool) : Bool :=
  f x != f (flip x {i})

-- Iterated coordinate differences, i.e. degree over F₂ (not real degree).
def Deg : ℕ → ((I → Bool) → Bool) → Prop
  | 0, f => ∀ x y, f x = f y
  | d+1, f => ∀ i, Deg d (diff f i)

noncomputable def active (f : (I → Bool) → Bool) : Finset I := by
  classical
  exact Finset.univ.filter fun i => ∃ x, f (flip x {i}) ≠ f x

theorem mem_active (f : (I → Bool) → Bool) (i : I) :
    i ∈ active f ↔ ∃ x, f (flip x {i}) ≠ f x := by
  classical
  simp [active]

theorem flip_insert_one (x : I → Bool) (B : Finset I) {i : I} (h : i ∉ B) :
    flip x (insert i B) = flip (flip x B) {i} := by
  classical
  funext k
  by_cases e : k = i
  · subst k; simp [flip, h]
  · simp [flip, e]

theorem project (f : (I → Bool) → Bool) (x : I → Bool) (B : Finset I) :
    f (flip x B) = f (flip x (B ∩ active f)) := by
  classical
  induction B using Finset.induction_on generalizing x with
  | empty => simp
  | @insert i B hi ih =>
    by_cases ha : i ∈ active f
    · have comm (A : Finset I) : flip (flip x A) {i} = flip (flip x {i}) A := by
        funext k
        by_cases e : k = i <;> by_cases b : k ∈ A <;> simp [flip, e, b, *]
      have ins : insert i B ∩ active f = insert i (B ∩ active f) := by
        ext k
        by_cases e : k = i <;> simp [e, ha]
      rw [ins, flip_insert_one x B hi,
        flip_insert_one x (B ∩ active f) (fun h => hi (Finset.mem_inter.mp h).1),
        comm B, comm (B ∩ active f)]
      exact ih _
    · have ins : insert i B ∩ active f = B ∩ active f := by
        ext k
        by_cases e : k = i <;> simp [e, ha]
      have neutral (y : I → Bool) : f (flip y {i}) = f y := by
        by_contra hn
        exact ha ((mem_active f i).mpr ⟨y, hn⟩)
      rw [ins, flip_insert_one x B hi, neutral, ih]

theorem constant_of_no_active (f : (I → Bool) → Bool) (h : active f = ∅)
    (x y : I → Bool) : f x = f y := by
  classical
  let B := Finset.univ.filter fun i => x i ≠ y i
  have move : flip x B = y := by
    funext i
    cases hx : x i <;> cases hy : y i <;> simp [flip, B, hx, hy]
  have eq := project f x B
  simpa [move, h, flip] using eq.symm

noncomputable def toggleEquiv (i : I) : (I → Bool) ≃ (I → Bool) where
  toFun x := flip x {i}
  invFun x := flip x {i}
  left_inv x := by
    classical
    funext k
    by_cases h : k = i <;> simp [flip, h]
  right_inv x := by
    classical
    funext k
    by_cases h : k = i <;> simp [flip, h]

theorem mass_diff_le (f : (I → Bool) → Bool) (i : I) :
    mass (diff f i) ≤ 2 * mass f := by
  classical
  have eq : (∑ x, bit (f (flip x {i}))) = mass f :=
    (toggleEquiv i).sum_comp (fun x => bit (f x))
  calc
    mass (diff f i) ≤ ∑ x, (bit (f x) + bit (f (flip x {i}))) := by
      apply Finset.sum_le_sum
      intro x _
      unfold diff
      cases f x <;> cases f (flip x {i}) <;> decide
    _ = 2 * mass f := by rw [Finset.sum_add_distrib, eq]; unfold mass; omega

theorem support_bound {d : ℕ} (f : (I → Bool) → Bool) (hd : Deg d f)
    (hn : ∃ x, f x = true) : Fintype.card (I → Bool) ≤ 2^d * mass f := by
  classical
  have full (hc : ∀ x y, f x = f y) : mass f = Fintype.card (I → Bool) := by
    obtain ⟨z, hz⟩ := hn
    have H (x) : f x = true := (hc x z).trans hz
    simp [mass, H, bit]
  induction d generalizing f with
  | zero => simp [full hd]
  | succ d ih =>
    by_cases ha : (active f).Nonempty
    · obtain ⟨i, hi⟩ := ha
      obtain ⟨x, hx⟩ := (mem_active f i).mp hi
      have hh : diff f i x = true := by
        unfold diff
        cases h : f x <;> cases k : f (flip x {i}) <;> simp_all
      have lower := ih (diff f i) (hd i) ⟨x, hh⟩
      have upper := Nat.mul_le_mul_left (2^d) (mass_diff_le f i)
      rw [pow_succ, Nat.mul_assoc]
      exact lower.trans upper
    · rw [full (constant_of_no_active f (Finset.not_nonempty_iff_eq_empty.mp ha))]
      have pos : 0 < 2^(d+1) := pow_pos (by decide) _
      nlinarith

end PairSeed
```
