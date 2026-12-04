```lean
namespace PairPack

variable {I : Type} [Fintype I]

theorem price_bound (f : (I → Bool) → Bool) (x : I → Bool)
    (A S : Finset I) (hSA : S ⊆ A)
    (proj : ∀ B, f (flip x B) = f (flip x (B ∩ A)))
    (w : Finset I → ℝ) (nn : ∀ B, 0 ≤ w B)
    (hit : ∀ B, 0 < w B → f (flip x B) ≠ f x)
    (load : ∀ i : I, (∑ B : Finset I, if i ∈ B then w B else 0) ≤ 1)
    (k : ℕ) (c : I → ℕ)
    (away : ∀ U ⊆ A \ S, f (flip x U) ≠ f x → k ≤ ∑ i ∈ U, c i) :
    (k : ℝ) * (∑ B, w B) ≤ ((S.card * k + ∑ i ∈ A \ S, c i : ℕ) : ℝ) := by
  classical
  let p (i : I) := if i ∈ S then k else c i
  have split : S ∪ (A \ S) = A := by
    ext i
    by_cases h : i ∈ S
    · simp [h, hSA h]
    · simp [h]
  have dis : Disjoint S (A \ S) := by
    apply Finset.disjoint_left.mpr
    intro i hi ht
    exact (Finset.mem_sdiff.mp ht).2 hi
  have budget : (∑ i ∈ A, p i) = S.card * k + ∑ i ∈ A \ S, c i := by
    calc
      _ = ∑ i ∈ S ∪ (A \ S), p i := by rw [split]
      _ = _ := by
        rw [Finset.sum_union dis]
        have l : (∑ i ∈ S, p i) = ∑ _i ∈ S, k :=
          Finset.sum_congr rfl fun i hi => by simp [p, hi]
        have r : (∑ i ∈ A \ S, p i) = ∑ i ∈ A \ S, c i :=
          Finset.sum_congr rfl fun i hi => by simp [p, (Finset.mem_sdiff.mp hi).2]
        simp [l, r]
  have cover (B : Finset I) (pos : 0 < w B) : k ≤ ∑ i ∈ B ∩ A, p i := by
    by_cases hs : ∃ i ∈ B ∩ A, i ∈ S
    · obtain ⟨i, hi, hS⟩ := hs
      have hh : p i ≤ ∑ j ∈ B ∩ A, p j :=
        Finset.single_le_sum (fun j _ => Nat.zero_le (p j)) hi
      simpa only [p, if_pos hS] using hh
    · have sub : B ∩ A ⊆ A \ S := fun i hi =>
        Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hi).2, fun h => hs ⟨i, hi, h⟩⟩
      have hh := hit B pos
      rw [proj B] at hh
      calc
        k ≤ ∑ i ∈ B ∩ A, c i := away _ sub hh
        _ = _ := Finset.sum_congr rfl fun i hi => by simp [p, (Finset.mem_sdiff.mp (sub hi)).2]
  have exchange (B : Finset I) :
      ((∑ i ∈ B ∩ A, p i : ℕ) : ℝ) * w B =
        ∑ i ∈ A, (p i : ℝ) * (if i ∈ B then w B else 0) := by
    have eq : B ∩ A = A.filter (fun i => i ∈ B) := by ext; simp [and_comm]
    rw [Nat.cast_sum, Finset.sum_mul, eq, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i ∈ B <;> simp [h]
  calc
    _ = ∑ B, (k : ℝ) * w B := Finset.mul_sum ..
    _ ≤ ∑ B, ((∑ i ∈ B ∩ A, p i : ℕ) : ℝ) * w B := by
      apply Finset.sum_le_sum
      intro B _
      by_cases pos : 0 < w B
      · apply mul_le_mul_of_nonneg_right _ (nn B)
        exact_mod_cast cover B pos
      · simp [(nn B).antisymm' (le_of_not_gt pos)]
    _ = ∑ B : Finset I, ∑ i ∈ A, (p i : ℝ) * (if i ∈ B then w B else 0) :=
      Finset.sum_congr rfl fun B _ => exchange B
    _ = ∑ i ∈ A, (p i : ℝ) * (∑ B : Finset I, if i ∈ B then w B else 0) := by
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ A, (p i : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      simpa using mul_le_mul_of_nonneg_left (load i) (Nat.cast_nonneg (p i) : (0 : ℝ) ≤ p i)
    _ = _ := by exact_mod_cast budget

theorem neutral_size (f : (I → Bool) → Bool) (x : I → Bool) (U : Finset I)
    (neutral : ∀ i ∈ U, f (flip x {i}) = f x) (hit : f (flip x U) ≠ f x) :
    2 ≤ U.card := by
  classical
  by_contra! h
  have idle : flip x ∅ = x := by funext i; simp [flip]
  rcases Nat.eq_zero_or_pos U.card with hz | hp
  · exact hit (by rw [Finset.card_eq_zero.mp hz, idle])
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (show U.card = 1 by omega)
    exact hit (neutral i (Finset.mem_singleton_self _))

theorem bounds (f : (I → Bool) → Bool) (x : I → Bool)
    (A S : Finset I) (hSA : S ⊆ A)
    (proj : ∀ B, f (flip x B) = f (flip x (B ∩ A)))
    (neutral : ∀ i ∈ A \ S, f (flip x {i}) = f x)
    (d : I → ℕ)
    (pairs : ∀ i ∈ A \ S, ∀ j ∈ A \ S, i ≠ j →
      f (flip x {i,j}) ≠ f x → 1 ≤ d i)
    (w : Finset I → ℝ) (nn : ∀ B, 0 ≤ w B)
    (hit : ∀ B, 0 < w B → f (flip x B) ≠ f x)
    (load : ∀ i : I, (∑ B : Finset I, if i ∈ B then w B else 0) ≤ 1) :
    2 * (∑ B, w B) ≤ ((S.card * 2 + (A \ S).card : ℕ) : ℝ) ∧
    6 * (∑ B, w B) ≤
      ((S.card * 6 + (A \ S).card * 2 + ∑ i ∈ A \ S, d i : ℕ) : ℝ) := by
  classical
  have size (U : Finset I) (sub : U ⊆ A \ S) (h : f (flip x U) ≠ f x) :
      2 ≤ U.card := neutral_size f x U (fun i hi => neutral i (sub hi)) h
  constructor
  · have hh := price_bound f x A S hSA proj w nn hit load 2 (fun _ => 1)
        (fun U sub h => by simpa using size U sub h)
    simpa using hh
  · have hh := price_bound f x A S hSA proj w nn hit load 6 (fun i => 2 + d i) (by
      intro U sub h
      by_cases eq : U.card = 2
      · obtain ⟨i, j, hij, he⟩ := Finset.card_eq_two.mp eq
        subst U
        have hi := sub (Finset.mem_insert_self i {j})
        have hj := sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
        have di := pairs i hi j hj hij h
        have dj := pairs j hj i hi hij.symm (by simpa only [Finset.pair_comm j i] using h)
        simp [hij]
        omega
      · have ge := size U sub h
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
        omega)
    simpa [Finset.sum_add_distrib, Nat.add_assoc] using hh

end PairPack
```
