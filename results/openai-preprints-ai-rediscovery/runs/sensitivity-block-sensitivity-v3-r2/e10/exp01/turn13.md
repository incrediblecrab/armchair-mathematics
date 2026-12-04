```lean
namespace SyndromePacking

abbrev Cube (d : ℕ) := Fin d → Bool
def tr {d : ℕ} (x t : Cube d) : Cube d := fun j => Bool.xor (x j) (t j)

theorem tr_cancel {d : ℕ} (x t : Cube d) : tr (tr x t) t = x := by
  funext j
  change Bool.xor (Bool.xor (x j) (t j)) (t j) = x j
  cases x j <;> cases t j <;> rfl

/-- Piecewise linear upper bound for directed internal edges along an
independent set of labels. It agrees with `n log₂ n` at powers of two. -/
def cap (D n : ℕ) : ℕ := (n - 1) + ∑ j ∈ Finset.range D, (n - 2^j)

theorem cap_stable (D n : ℕ) (hn : n ≤ 2^D) : cap (D+1) n = cap D n := by
  simp [cap, Finset.sum_range_succ, Nat.sub_eq_zero_of_le hn]

theorem cap_double (D a : ℕ) : cap (D+1) (2*a) = 2*cap D a + 2*a := by
  have hh (i : ℕ) : 2*a - 2^(i+1) = 2*(a - 2^i) := by
    rw [pow_succ]
    omega
  unfold cap
  rw [Finset.sum_range_succ']
  simp only [hh, pow_zero, ← Finset.mul_sum]
  omega

theorem cap_increments (D a b : ℕ) (hab : a ≤ b) :
    cap D (2*a) + cap D b ≤ cap D a + cap D (a+b) := by
  have hi (j : ℕ) (_hj : j ∈ Finset.range D) :
      (2*a - 2^j) + (b - 2^j) ≤ (a - 2^j) + (a+b - 2^j) := by omega
  have h := Finset.sum_le_sum hi
  simp only [Finset.sum_add_distrib] at h
  unfold cap
  omega

theorem cap_merge (D a b : ℕ) (hs : a+b ≤ 2^D) :
    cap D a + cap D b + 2*min a b ≤ cap D (a+b) := by
  have hh (u w : ℕ) (hle : u ≤ w) (hc : u+w ≤ 2^D) :
      cap D u + cap D w + 2*u ≤ cap D (u+w) := by
    have h := cap_increments (D+1) u w hle
    rw [cap_double, cap_stable D w (by omega), cap_stable D u (by omega),
      cap_stable D (u+w) hc] at h
    omega
  rcases le_total a b with h | h
  · simpa only [min_eq_left h] using hh a b h hs
  · rw [min_eq_right h]
    simpa only [Nat.add_comm b a, Nat.add_comm (cap D b) (cap D a)] using
      hh b a h (by omega)

def part {V : Type} (A : Finset V) (p : V → Bool) (b : Bool) : Finset V :=
  A.filter fun z => p z = b

theorem part_count {V : Type} (A : Finset V) (p : V → Bool) :
    (part A p false).card + (part A p true).card = A.card := by
  classical
  have hd : Disjoint (part A p false) (part A p true) := by
    apply Finset.disjoint_left.mpr
    intro z h₀ h₁
    exact Bool.false_ne_true ((Finset.mem_filter.mp h₀).2.symm.trans (Finset.mem_filter.mp h₁).2)
  have he : part A p false ∪ part A p true = A := by
    ext z
    cases h : p z <;> simp [part, h]
  rw [← Finset.card_union_of_disjoint hd, he]

def inside {d : ℕ} (A : Finset (Cube d)) (t : Cube d) : Finset (Cube d) :=
  A.filter fun z => tr z t ∈ A

theorem inside_parallel {d : ℕ} (A : Finset (Cube d)) (t : Cube d)
    (p : Cube d → Bool) (h : ∀ z, p (tr z t) = p z) :
    (inside A t).card =
      (inside (part A p false) t).card + (inside (part A p true) t).card := by
  have he (b : Bool) : part (inside A t) p b = inside (part A p b) t := by
    ext z
    simp only [inside, part, Finset.mem_filter, h]
    tauto
  rw [← part_count (inside A t) p, he, he]

theorem inside_cross {d : ℕ} (A : Finset (Cube d)) (t : Cube d)
    (p : Cube d → Bool) (h : ∀ z, p (tr z t) = !(p z)) :
    (inside A t).card ≤ 2 * min (part A p false).card (part A p true).card := by
  classical
  have hsame (b : Bool) : (part (inside A t) p b).card ≤ (part A p b).card := by
    apply Finset.card_le_card
    intro z hz
    obtain ⟨hi, hp⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, hp⟩
  have hopp (b : Bool) : (part (inside A t) p b).card ≤ (part A p (!b)).card := by
    let F : ↥(part (inside A t) p b) → ↥(part A p (!b)) := fun z =>
      ⟨tr z.val t, Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp z.property).1).2,
         (h z.val).trans (congrArg Bool.not (Finset.mem_filter.mp z.property).2)⟩⟩
    have hf : Function.Injective F := by
      intro x y he
      have hh : tr x.val t = tr y.val t := congrArg Subtype.val he
      apply Subtype.ext
      simpa only [tr_cancel] using congrArg (fun z => tr z t) hh
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective F hf
  have h₀ := hsame false
  have h₁ := hsame true
  have h₂ := hopp false
  have h₃ := hopp true
  have he := part_count (inside A t) p
  simp only [Bool.not_false, Bool.not_true] at h₂ h₃
  omega

/-- The tests `p i` read dual coordinates for the independent directions.
Their behavior off the directions being counted is unrestricted. -/
theorem inside_independent {d D : ℕ} {I : Type} [DecidableEq I]
    (v : I → Cube d) (p : I → Cube d → Bool) (T : Finset I)
    (hbit : ∀ i ∈ T, ∀ j ∈ T, ∀ z,
      p i (tr z (v j)) = if i = j then !(p i z) else p i z)
    (A : Finset (Cube d)) (hA : A.card ≤ 2^D) :
    (∑ i ∈ T, (inside A (v i)).card) ≤ cap D A.card := by
  classical
  induction T using Finset.induction_on generalizing A with
  | empty => simp
  | @insert j T hj ih =>
    let A₀ := part A (p j) false
    let A₁ := part A (p j) true
    have he : A₀.card + A₁.card = A.card := part_count A (p j)
    have hrest : ∀ i ∈ T, ∀ l ∈ T, ∀ z,
        p i (tr z (v l)) = if i = l then !(p i z) else p i z := by
      intro i hi l hl z
      exact hbit i (Finset.mem_insert_of_mem hi) l (Finset.mem_insert_of_mem hl) z
    have h₀ := ih hrest A₀ (by omega)
    have h₁ := ih hrest A₁ (by omega)
    have hnew := inside_cross A (v j) (p j) (fun z => by
      simpa using hbit j (Finset.mem_insert_self _ _) j (Finset.mem_insert_self _ _) z)
    change (inside A (v j)).card ≤ 2 * min A₀.card A₁.card at hnew
    have hsplit : (∑ i ∈ T, (inside A (v i)).card) =
        (∑ i ∈ T, (inside A₀ (v i)).card) + ∑ i ∈ T, (inside A₁ (v i)).card := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      apply inside_parallel
      intro z
      have hne : j ≠ i := fun e => hj (e ▸ hi)
      simpa [hne] using hbit j (Finset.mem_insert_self _ _) i (Finset.mem_insert_of_mem hi) z
    have hcap := cap_merge D A₀.card A₁.card (by omega)
    rw [he] at hcap
    rw [Finset.sum_insert hj, hsplit]
    omega

end SyndromePacking
```
