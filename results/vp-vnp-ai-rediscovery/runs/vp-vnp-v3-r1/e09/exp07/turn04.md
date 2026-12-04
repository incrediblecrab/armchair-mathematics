```lean
theorem tri_layer_criterion {ι : Type} {m : ℕ} (p : ι → Fin 3 → Fin m) (s : Finset ι) :
    (s.card = m ∧ ∀ (j : Fin 3) (i : Fin m), Odd ((s.filter (fun e => p e j = i)).card)) ↔
      ∀ j : Fin 3, Function.Bijective (fun e : ↥s => p e.val j) := by
  classical
  constructor
  · rintro ⟨hs, ho⟩ j
    apply (Fintype.bijective_iff_surjective_and_card _).mpr
    refine ⟨?_, by simpa using hs⟩
    intro i
    obtain ⟨k, hk⟩ := ho j i
    have hp : 0 < (s.filter (fun e => p e j = i)).card := by omega
    obtain ⟨e, he⟩ := Finset.card_pos.mp hp
    obtain ⟨hes, hei⟩ := Finset.mem_filter.mp he
    exact ⟨⟨e, hes⟩, hei⟩
  · intro h
    constructor
    · simpa using Fintype.card_congr (Equiv.ofBijective _ (h 0))
    · intro j i
      obtain ⟨e, he⟩ := (h j).surjective i
      have hf : s.filter (fun a => p a j = i) = {e.val} := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨ha, hai⟩
          have heq : (⟨a, ha⟩ : ↥s) = e := (h j).injective (hai.trans he.symm)
          exact congrArg Subtype.val heq
        · rintro rfl
          exact ⟨e.property, he⟩
      rw [hf]
      exact ⟨0, by simp⟩

noncomputable def triEnum {ι K : Type} [Fintype ι] [CommSemiring K]
    (accept : Finset ι → Prop) : MvPolynomial ι K := by
  classical
  exact ∑ s ∈ (Finset.univ : Finset ι).powerset,
    if accept s then ∏ e ∈ s, X e else 0

theorem tri_matching_layer {ι K : Type} [Fintype ι] [CommSemiring K] {m : ℕ}
    (p : ι → Fin 3 → Fin m) :
    homogeneousComponent m (triEnum (K := K) (fun s =>
      ∀ (j : Fin 3) (i : Fin m), Odd ((s.filter (fun e => p e j = i)).card))) =
    triEnum (K := K) (fun s => ∀ j : Fin 3, Function.Bijective (fun e : ↥s => p e.val j)) := by
  classical
  unfold triEnum
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro s _
  have hh : (∏ e ∈ s, (X e : MvPolynomial ι K)).IsHomogeneous s.card := by
    simpa using MvPolynomial.IsHomogeneous.prod s (fun e => (X e : MvPolynomial ι K))
      (fun _ => 1) (fun e _ => isHomogeneous_X K e)
  have hc : homogeneousComponent m (∏ e ∈ s, (X e : MvPolynomial ι K)) =
      if m = s.card then ∏ e ∈ s, X e else 0 := by
    apply homogeneousComponent_of_mem
    exact hh
  rw [← tri_layer_criterion p s]
  by_cases ho : ∀ (j : Fin 3) (i : Fin m), Odd ((s.filter (fun e => p e j = i)).card)
  · simp [ho, hc, eq_comm]
  · simp [ho]

def triTag {T R : Type} [DecidableEq T] [Zero R] (a : T) (x : R) (q : T) : R :=
  if a = q then x else 0

def triConvolve {T R : Type} [Fintype T] [AddCommGroup T] [CommSemiring R]
    (x y : T → R) (q : T) : R := ∑ j, x j * y (q - j)

theorem tri_tag_mul {T R : Type} [Fintype T] [DecidableEq T] [AddCommGroup T]
    [CommSemiring R] (a b : T) (x y : R) :
    triConvolve (triTag a x) (triTag b y) = triTag (a + b) (x * y) := by
  classical
  funext q
  unfold triConvolve
  rw [Finset.sum_eq_single a]
  · simp [triTag, eq_sub_iff_add_eq, add_comm, mul_ite]
  · intro j _ hj
    simp [triTag, Ne.symm hj]
  · simp

def triGradedEnum {U T S R : Type} [Fintype U] [DecidableEq S] [DecidableEq T]
    [AddCommMonoid R] (D : U → S) (B : U → T) (b : S) (w : U → R) (q : T) : R :=
  ∑ u, if D u = b then triTag (B u) (w u) q else 0

theorem tri_extract_grades {U T S R : Type} [Fintype U] [Fintype T]
    [AddCommGroup S] [DecidableEq S] [DecidableEq T] [AddCommMonoid R]
    (D : U → S) (B : U → T) (A : T → S) (b : S) (w : U → R) :
    (∑ u, if D u + A (B u) = b then w u else 0) =
      ∑ q, triGradedEnum D B (b - A q) w q := by
  classical
  unfold triGradedEnum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_eq_single (B u)]
  · simp [triTag, eq_sub_iff_add_eq]
  · intro j _ hj
    simp [triTag, Ne.symm hj]
  · simp
```
