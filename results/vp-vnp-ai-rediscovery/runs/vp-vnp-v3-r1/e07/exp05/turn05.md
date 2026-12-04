```lean
namespace BlockCircuit

variable {B V R : Type} [DecidableEq B] [CommSemiring R]

noncomputable def mask (S : Finset B) : B →₀ ℕ :=
  Finsupp.indicator S (fun _ _ => 1)

theorem mask_apply (S : Finset B) (i : B) : mask S i = if i ∈ S then 1 else 0 := by
  by_cases h : i ∈ S
  · simp [mask, Finsupp.indicator_of_mem h, h]
  · simp [mask, Finsupp.indicator_of_notMem h, h]

@[simp] theorem mask_support (S : Finset B) : (mask S).support = S := by
  ext i
  simp [Finsupp.mem_support_iff, mask_apply]

theorem mask_inj : Function.Injective (mask (B := B)) := by
  intro S T h
  simpa using congrArg Finsupp.support h

theorem mask_empty : mask (∅ : Finset B) = 0 := by
  ext i
  simp [mask_apply]

theorem mask_single (i : B) : mask {i} = Finsupp.single i 1 := by
  ext j
  simp [mask_apply, Finsupp.single_apply, eq_comm]

theorem mask_split {S A : Finset B} (h : A ⊆ S) :
    mask A + mask (S \ A) = mask S := by
  ext i
  by_cases ha : i ∈ A
  · simp [Finsupp.add_apply, mask_apply, ha, h ha]
  · by_cases hs : i ∈ S <;> simp [Finsupp.add_apply, mask_apply, hs, ha]

theorem mask_unsplit (S : Finset B) (z : (B →₀ ℕ) × (B →₀ ℕ))
    (hz : z.1 + z.2 = mask S) :
    z.1.support ⊆ S ∧ (mask z.1.support, mask (S \ z.1.support)) = z := by
  obtain ⟨d,e⟩ := z
  change d + e = mask S at hz
  have hb (i : B) : d i + e i = if i ∈ S then 1 else 0 := by
    simpa only [Finsupp.add_apply, mask_apply] using congrArg (fun t : B →₀ ℕ => t i) hz
  refine ⟨?_, Prod.ext ?_ ?_⟩
  · intro i hi
    have hne := Finsupp.mem_support_iff.mp hi
    by_contra hn
    have hh := hb i
    simp [hn] at hh
    omega
  · change mask d.support = d
    ext i
    have hh := hb i
    rw [mask_apply]
    by_cases hs : i ∈ S <;> by_cases hd : d i = 0 <;>
      simp [Finsupp.mem_support_iff, hs, hd] at hh ⊢ <;> omega
  · change mask (S \ d.support) = e
    ext i
    have hh := hb i
    rw [mask_apply]
    by_cases hs : i ∈ S <;> by_cases hd : d i = 0 <;>
      simp [Finsupp.mem_support_iff, hs, hd] at hh ⊢ <;> omega

theorem coeff_mask_mul {T : Type} [CommSemiring T] (p q : MvPolynomial B T) (S : Finset B) :
    (p*q).coeff (mask S) = ∑ A ∈ S.powerset, p.coeff (mask A) * q.coeff (mask (S \ A)) := by
  rw [MvPolynomial.coeff_mul]
  symm
  apply Finset.sum_bij' (fun A _ => (mask A, mask (S \ A))) (fun z _ => z.1.support)
  · intro A h
    exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (mask_split (Finset.mem_powerset.mp h))
  · intro z h
    exact Finset.mem_powerset.mpr (mask_unsplit S z (Finset.HasAntidiagonal.mem_antidiagonal.mp h)).1
  · intro A _
    exact mask_support A
  · intro z h
    exact (mask_unsplit S z (Finset.HasAntidiagonal.mem_antidiagonal.mp h)).2
  · intro A _
    rfl

noncomputable def marked (b : V → B) :
    MvPolynomial V R →+* MvPolynomial B (MvPolynomial V R) :=
  eval₂Hom (C.comp (C : R →+* MvPolynomial V R)) (fun v => C (X v) * X (b v))

noncomputable def part (b : V → B) (p : MvPolynomial V R) (S : Finset B) : MvPolynomial V R :=
  (marked b p).coeff (mask S)

theorem marked_X (b : V → B) (v : V) :
    marked b (X v : MvPolynomial V R) = C (X v) * X (b v) := by simp [marked]

theorem marked_C (b : V → B) (c : R) :
    marked b (C c) = C (C c) := by simp [marked]

theorem part_X (b : V → B) (v : V) (S : Finset B) :
    part b (X v : MvPolynomial V R) S = if S = {b v} then X v else 0 := by
  rw [part, marked_X, coeff_C_mul, coeff_X, ← mask_single, mask_inj.eq_iff]
  split_ifs <;> simp_all

theorem part_C (b : V → B) (c : R) (S : Finset B) :
    part b (C c) S = if S = ∅ then C c else 0 := by
  rw [part, marked_C, coeff_C]
  have h : (0 : B →₀ ℕ) = mask S ↔ S = ∅ := by
    rw [← mask_empty, mask_inj.eq_iff, eq_comm]
  simp only [h]

theorem part_add (b : V → B) (p q : MvPolynomial V R) (S : Finset B) :
    part b (p+q) S = part b p S + part b q S := by simp [part]

theorem part_mul (b : V → B) (p q : MvPolynomial V R) (S : Finset B) :
    part b (p*q) S = ∑ A ∈ S.powerset, part b p A * part b q (S \ A) := by
  simpa only [part, map_mul] using coeff_mask_mul (marked b p) (marked b q) S

def Rows (b : V → B) (s : ℕ) (g : ℕ → Finset B → MvPolynomial V R) : Prop :=
  ∀ t < s, (∃ v, ∀ S, g t S = if S = {b v} then X v else 0) ∨
    (∃ c, ∀ S, g t S = if S = ∅ then C c else 0) ∨
    (∃ i < t, ∃ j < t, ∀ S, g t S = g i S + g j S) ∨
    (∃ i < t, ∃ j < t, ∀ S, g t S = ∑ A ∈ S.powerset, g i A * g j (S \ A))

theorem rows_of_computes (b : V → B) {p : MvPolynomial V R} {s : ℕ} (h : Computes p s) :
    ∃ g, Rows b s g ∧ ∃ t < s, ∀ S, g t S = part b p S := by
  obtain ⟨l, hl, t, ht, he⟩ := h
  refine ⟨fun i => part b (l i), ?_, t, ht, by simp [he]⟩
  intro k hk
  rcases hl k hk with ⟨v,hv⟩ | ⟨c,hc⟩ | ⟨i,hi,j,hj,ha⟩ | ⟨i,hi,j,hj,hm⟩
  · exact Or.inl ⟨v, hv ▸ part_X b v⟩
  · exact Or.inr (Or.inl ⟨c, hc ▸ part_C b c⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i,hi,j,hj,ha ▸ part_add b _ _⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i,hi,j,hj,hm ▸ part_mul b _ _⟩))

theorem row_pair_count [Fintype B] :
    (∑ S ∈ (Finset.univ : Finset B).powerset, 2 ^ S.card) = 3 ^ Fintype.card B := by
  simpa using Finset.sum_pow_mul_eq_add_pow (2 : ℕ) 1 (Finset.univ : Finset B)

end BlockCircuit
```
