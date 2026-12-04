```lean
namespace PairSeed

variable {I : Type} [Fintype I]

def bit (b : Bool) : ℕ := if b then 1 else 0

noncomputable def mass (f : (I → Bool) → Bool) : ℕ :=
  ∑ x, bit (f x)

noncomputable def diff (f : (I → Bool) → Bool) (i : I) (x : I → Bool) : Bool :=
  f x != f (flip x {i})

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
        by_cases e : k = i
        · subst k
          by_cases b : i ∈ A <;> simp [flip, b]
        · simp [flip, e]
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
  have idle : flip x ∅ = x := by funext i; simp [flip]
  have eq := project f x B
  rw [move, h, Finset.inter_empty, idle] at eq
  exact eq.symm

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

theorem diff_true_of_active (f : (I → Bool) → Bool) {i : I} (hi : i ∈ active f) :
    ∃ x, diff f i x = true := by
  obtain ⟨x, hx⟩ := (mem_active f i).mp hi
  refine ⟨x, ?_⟩
  unfold diff
  cases h : f x <;> cases k : f (flip x {i}) <;> simp_all

theorem mass_full (f : (I → Bool) → Bool) (hc : ∀ x y, f x = f y)
    (hn : ∃ x, f x = true) : mass f = Fintype.card (I → Bool) := by
  classical
  obtain ⟨z, hz⟩ := hn
  have H (x) : f x = true := (hc x z).trans hz
  simp [mass, H, bit]

theorem support_bound {d : ℕ} (f : (I → Bool) → Bool) (hd : Deg d f)
    (hn : ∃ x, f x = true) : Fintype.card (I → Bool) ≤ 2^d * mass f := by
  classical
  induction d generalizing f with
  | zero => simp [mass_full f hd hn]
  | succ d ih =>
    by_cases ha : (active f).Nonempty
    · obtain ⟨i, hi⟩ := ha
      have lower := ih (diff f i) (hd i) (diff_true_of_active f hi)
      have upper := Nat.mul_le_mul_left (2^d) (mass_diff_le f i)
      rw [pow_succ, Nat.mul_assoc]
      exact lower.trans upper
    · rw [mass_full f (constant_of_no_active f (Finset.not_nonempty_iff_eq_empty.mp ha)) hn]
      have pos : 0 < 2^(d+1) := pow_pos (by decide) _
      nlinarith

def fee (b : Bool) : ℕ := if b then 1 else 3

theorem row (f : (I → Bool) → Bool) (x : I → Bool) :
    (∑ i, bit (diff f i x)) = sensitivityAt f x := by
  classical
  rw [sensitivityAt, Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  unfold diff
  cases f x <;> cases f (flip x {i}) <;> decide

theorem column_fee (f : (I → Bool) → Bool) (i : I) :
    (∑ x, fee (f x) * bit (diff f i x)) = 2 * mass (diff f i) := by
  classical
  let c (x : I → Bool) := fee (f x) * bit (diff f i x)
  have pair (x : I → Bool) : c x + c (flip x {i}) = 4 * bit (diff f i x) := by
    have inv : flip (flip x {i}) {i} = x := (toggleEquiv i).left_inv x
    simp only [c, diff, inv]
    cases f x <;> cases f (flip x {i}) <;> decide
  have perm : (∑ x, c (flip x {i})) = ∑ x, c x := (toggleEquiv i).sum_comp c
  have eq := Finset.sum_congr (s₁ := (Finset.univ : Finset (I → Bool))) rfl
    (fun x _ => pair x)
  rw [Finset.sum_add_distrib, perm, ← Finset.mul_sum] at eq
  change (∑ x, c x) + (∑ x, c x) = 4 * mass (diff f i) at eq
  change (∑ x, c x) = 2 * mass (diff f i)
  omega

theorem fee_balance (f : (I → Bool) → Bool) :
    (∑ x, fee (f x) * sensitivityAt f x) = 2 * ∑ i, mass (diff f i) := by
  classical
  calc
    _ = ∑ x, ∑ i, fee (f x) * bit (diff f i x) := by
      simp_rw [← row, Finset.mul_sum]
    _ = ∑ i, ∑ x, fee (f x) * bit (diff f i x) := Finset.sum_comm
    _ = ∑ i, 2 * mass (diff f i) :=
      Finset.sum_congr rfl fun i _ => column_fee f i
    _ = _ := by rw [Finset.mul_sum]

theorem quartic_dimension (f : (I → Bool) → Bool) (hd : Deg 4 f)
    (h₀ : ∀ x, f x = false → sensitivityAt f x ≤ 2)
    (h₁ : ∀ x, f x = true → sensitivityAt f x ≤ 6) :
    (active f).card ≤ 24 ∧
    ((active f).card = 24 → ∀ x, f x = false → sensitivityAt f x = 2) := by
  classical
  let N := Fintype.card (I → Bool)
  have hn : 0 < N := Fintype.card_pos
  have low : (active f).card * N ≤ 8 * ∑ i, mass (diff f i) := by
    calc
      _ = ∑ _i ∈ active f, N := by simp
      _ ≤ ∑ i ∈ active f, 8 * mass (diff f i) := by
        apply Finset.sum_le_sum
        intro i hi
        exact support_bound (d := 3) (diff f i) (hd i) (diff_true_of_active f hi)
      _ ≤ ∑ i, 8 * mass (diff f i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ = _ := by rw [Finset.mul_sum]
  have cap (x : I → Bool) : fee (f x) * sensitivityAt f x ≤ 6 := by
    cases h : f x with
    | false => have hh := h₀ x h; simp only [fee, Bool.false_eq_true, if_false]; omega
    | true => simpa [fee] using h₁ x h
  have high : (∑ x, fee (f x) * sensitivityAt f x) ≤ N * 6 := by
    calc
      _ ≤ ∑ _x : I → Bool, (6 : ℕ) := Finset.sum_le_sum fun x _ => cap x
      _ = _ := by simp [N]
  rw [fee_balance] at high
  constructor
  · by_contra! h
    have large := Nat.mul_le_mul_right N (show 25 ≤ (active f).card by omega)
    omega
  · intro hw x hx
    by_contra ne
    have sx := h₀ x hx
    have strict : fee (f x) * sensitivityAt f x < 6 := by
      simp [fee, hx]
      omega
    have lt : (∑ y, fee (f y) * sensitivityAt f y) < ∑ _y : I → Bool, (6 : ℕ) :=
      Finset.sum_lt_sum (fun y _ => cap y) ⟨x, Finset.mem_univ _, strict⟩
    rw [fee_balance] at lt
    have lt' : 2 * (∑ i, mass (diff f i)) < N * 6 := by simpa [N] using lt
    rw [hw] at low
    omega

end PairSeed
```
