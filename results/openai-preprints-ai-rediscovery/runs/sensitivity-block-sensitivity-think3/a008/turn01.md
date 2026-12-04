```lean
namespace AffineStarEnvelope

open scoped BigOperators Classical

variable {I : Type} [Fintype I]

noncomputable def mask (f : (I → Bool) → Bool) (x : I → Bool) : Finset I :=
  Finset.univ.filter fun i => f (flip x {i}) ≠ f x

@[simp] private theorem mem_mask {f : (I → Bool) → Bool} {x : I → Bool} {i : I} :
    i ∈ mask f x ↔ f (flip x {i}) ≠ f x := by
  classical
  simp [mask]

-- Ternary symmetric difference, the affine operation over F₂.
noncomputable def mix (a b c : Finset I) : Finset I :=
  Finset.univ.filter fun i => if (i ∈ b ↔ i ∈ c) then i ∈ a else i ∉ a

def Closed (K : Finset (Finset I)) : Prop :=
  ∀ a ∈ K, ∀ b ∈ K, ∀ c ∈ K, mix a b c ∈ K

private theorem mix_twice (a b c : Finset I) : mix (mix a b c) b c = a := by
  classical
  ext i
  by_cases h : i ∈ b ↔ i ∈ c <;> simp [mix, h]

private theorem half_card {D : Finset (Finset I)} (hD : Closed D) {i : I}
    (hi : ∃ a ∈ D, i ∈ a) :
    D.card ≤ 2 * (D.filter fun a => i ∈ a).card := by
  classical
  let E := D.filter fun a => i ∈ a
  change D.card ≤ 2 * E.card
  by_cases hall : ∀ a ∈ D, i ∈ a
  · have he : E = D := by
      ext a
      exact ⟨fun h => (Finset.mem_filter.mp h).1,
        fun h => Finset.mem_filter.mpr ⟨h, hall a h⟩⟩
    rw [he]
    omega
  · push_neg at hall
    obtain ⟨b, hb, hib⟩ := hi
    obtain ⟨c, hc, hic⟩ := hall
    let T := fun a : Finset I => mix a b c
    have sub : D ⊆ E ∪ E.image T := by
      intro a ha
      by_cases ia : i ∈ a
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨ha, ia⟩))
      · apply Finset.mem_union.mpr
        apply Or.inr
        apply Finset.mem_image.mpr
        refine ⟨T a, Finset.mem_filter.mpr ⟨hD a ha b hb c hc, ?_⟩, mix_twice a b c⟩
        simp [T, mix, hib, hic, ia]
    have h₁ := Finset.card_le_card sub
    have h₂ := Finset.card_union_le E (E.image T)
    have h₃ : (E.image T).card ≤ E.card := Finset.card_image_le
    omega

private theorem undo (x : I → Bool) (A : Finset I) : flip (flip x A) A = x := by
  classical
  funext k
  by_cases h : k ∈ A <;> simp [flip, h]

private theorem swap (x : I → Bool) (A B : Finset I) :
    flip (flip x A) B = flip (flip x B) A := by
  classical
  funext k
  by_cases h : k ∈ A <;> by_cases t : k ∈ B <;> simp [flip, h, t]

private theorem add_bit (x : I → Bool) {A : Finset I} {i : I} (hi : i ∉ A) :
    flip x (insert i A) = flip (flip x A) {i} := by
  classical
  funext k
  by_cases hk : k = i
  · subst k
    simp [flip, hi]
  · simp [flip, hk]

-- At a crossing in direction p, the directions that can cross together with
-- p form a certificate: a block avoiding them cannot change the output.
private theorem cohit (f : (I → Bool) → Bool) (x : I → Bool)
    {p : I} (hp : p ∈ mask f x) (B : Finset I) (hB : f (flip x B) ≠ f x) :
    ∃ i ∈ B, ∃ y, p ∈ mask f y ∧ i ∈ mask f y := by
  classical
  by_contra hn
  have advance (y : I → Bool) (i : I) (hi : i ∈ B) (hy : p ∈ mask f y) :
      f (flip y {i}) = f y ∧ p ∈ mask f (flip y {i}) := by
    have flat (z : I → Bool) (hz : p ∈ mask f z) : f (flip z {i}) = f z := by
      by_contra hne
      exact hn ⟨i, hi, z, hz, mem_mask.mpr hne⟩
    have hy' : p ∈ mask f (flip y {p}) := by
      apply mem_mask.mpr
      rw [undo]
      exact Ne.symm (mem_mask.mp hy)
    refine ⟨flat y hy, mem_mask.mpr ?_⟩
    rw [swap y ({i} : Finset I) {p}, flat _ hy', flat y hy]
    exact mem_mask.mp hy
  have keep : ∀ A : Finset I, A ⊆ B →
      f (flip x A) = f x ∧ p ∈ mask f (flip x A) := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro _
      simpa [flip] using And.intro (rfl : f x = f x) hp
    | @insert i A hi ih =>
      intro hAB
      have prev := ih (fun k hk => hAB (Finset.mem_insert.mpr (Or.inr hk)))
      have step := advance (flip x A) i (hAB (Finset.mem_insert_self i A)) prev.2
      rw [add_bit x hi]
      exact ⟨step.1.trans prev.1, step.2⟩
  exact hB (keep B (fun _ h => h)).1

private theorem shrink (f : (I → Bool) → Bool) (x : I → Bool)
    (B : Finset I) (hB : f (flip x B) ≠ f x) :
    ∃ A ⊆ B, f (flip x A) ≠ f x ∧ A ⊆ mask f (flip x A) := by
  classical
  let Q : ℕ → Prop := fun k =>
    ∃ A : Finset I, A ⊆ B ∧ f (flip x A) ≠ f x ∧ A.card = k
  have ex : ∃ k, Q k := ⟨B.card, B, fun _ h => h, hB, rfl⟩
  obtain ⟨A, hAB, hA, hk⟩ := Nat.find_spec ex
  refine ⟨A, hAB, hA, ?_⟩
  intro i hi
  have he : f (flip x (A.erase i)) = f x := by
    by_contra bad
    have small := Nat.find_min' ex (show Q (A.erase i).card from
      ⟨A.erase i, fun k h => hAB (Finset.mem_of_mem_erase h), bad, rfl⟩)
    have lt := Finset.card_lt_card (Finset.erase_ssubset hi)
    omega
  have er : flip (flip x A) {i} = flip x (A.erase i) := by
    funext k
    by_cases e : k = i
    · subst k
      simp [flip, hi]
    · simp [flip, e]
  apply mem_mask.mpr
  rw [er, he]
  exact Ne.symm hA

private theorem two_prices (w : I → ℕ) {a : Finset I} {i j : I}
    (hne : i ≠ j) (hi : i ∈ a) (hj : j ∈ a) :
    w i + w j ≤ ∑ k ∈ a, w k := by
  classical
  have sub : ({i, j} : Finset I) ⊆ a := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact hi
    · exact hj
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := w) sub
    (fun _ _ _ => Nat.zero_le _)
  simpa [hne] using h

private theorem light_price {D : Finset (Finset I)} (hD : Closed D)
    {i : I} (hi : ∃ a ∈ D, i ∈ a) (w : I → ℕ) (s : ℕ) (hw : 2 * w i ≤ s) :
    w i * D.card ≤ s * (D.filter fun a => i ∈ a).card := by
  calc
    w i * D.card ≤ w i * (2 * (D.filter fun a => i ∈ a).card) :=
      Nat.mul_le_mul_left _ (half_card hD hi)
    _ = (2 * w i) * (D.filter fun a => i ∈ a).card := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hw

private theorem pack_count {J : Type} [Fintype J] (B : J → Finset I)
    (w : I → ℕ) (s : ℕ) (D : Finset (Finset I)) (hD : D.Nonempty)
    (load : ∀ i, (Finset.univ.filter fun j : J => i ∈ B j).card ≤ w i ^ 2)
    (budget : ∀ a ∈ D, (∑ i ∈ a, w i) ≤ s)
    (hit : ∀ j, ∃ i ∈ B j, w i * D.card ≤ s * (D.filter fun a => i ∈ a).card) :
    Fintype.card J ≤ s ^ 2 := by
  classical
  let U := Finset.univ.filter fun i : I =>
    w i * D.card ≤ s * (D.filter fun a => i ∈ a).card
  have one (j : J) : 1 ≤ ∑ i ∈ U, if i ∈ B j then (1 : ℕ) else 0 := by
    obtain ⟨i, hi, h⟩ := hit j
    have hu : i ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    calc
      1 = (if i ∈ B j then (1 : ℕ) else 0) := by simp [hi]
      _ ≤ _ := Finset.single_le_sum
        (fun k _ => Nat.zero_le (if k ∈ B j then 1 else 0)) hu
  have hsum : Fintype.card J ≤ ∑ i ∈ U, w i ^ 2 := by
    calc
      Fintype.card J = ∑ _j : J, (1 : ℕ) := by simp
      _ ≤ ∑ j : J, ∑ i ∈ U, if i ∈ B j then (1 : ℕ) else 0 :=
        Finset.sum_le_sum fun j _ => one j
      _ = ∑ i ∈ U, ∑ j : J, if i ∈ B j then (1 : ℕ) else 0 := Finset.sum_comm
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
        rw [← Finset.sum_filter]
        simpa using load i
  have row (a : Finset I) (ha : a ∈ D) :
      (∑ i ∈ U, if i ∈ a then w i else 0) ≤ s := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi => (Finset.mem_filter.mp hi).2) (fun _ _ _ => Nat.zero_le _)).trans (budget a ha)
  have total : (∑ i ∈ U, w i ^ 2) * D.card ≤ s ^ 2 * D.card := by
    calc
      (∑ i ∈ U, w i ^ 2) * D.card = ∑ i ∈ U, w i * (w i * D.card) := by
        simp [Finset.sum_mul, pow_two, Nat.mul_assoc]
      _ ≤ ∑ i ∈ U, w i * (s * (D.filter fun a => i ∈ a).card) :=
        Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ (Finset.mem_filter.mp hi).2
      _ = s * (∑ i ∈ U, ∑ a ∈ D, if i ∈ a then w i else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_filter]
        simp [nsmul_eq_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ = s * (∑ a ∈ D, ∑ i ∈ U, if i ∈ a then w i else 0) :=
        congrArg (fun t : ℕ => s * t) Finset.sum_comm
      _ ≤ s * (∑ _a ∈ D, s) := Nat.mul_le_mul_left _ (Finset.sum_le_sum row)
      _ = _ := by simp [pow_two, nsmul_eq_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  by_contra! bad
  exact (not_lt_of_ge total)
    (Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le bad hsum) (Finset.card_pos.mpr hD))

/-- The coordinate-price grid seed cannot have strict excess if the sensitive
masks lie in a price-bounded affine family. In particular the family need not
contain every subset of its union, and the packed blocks need not be disjoint. -/
theorem grid_square_of_affine_envelope {J : Type} [Fintype J]
    (f : (I → Bool) → Bool) (x : I → Bool) (B : J → Finset I)
    (w : I → ℕ) (s : ℕ) (K : Finset (Finset I))
    (inside : ∀ y, mask f y ∈ K) (closed : Closed K)
    (budget : ∀ a ∈ K, (∑ i ∈ a, w i) ≤ s)
    (load : ∀ i, (Finset.univ.filter fun j : J => i ∈ B j).card ≤ w i ^ 2)
    (sens : ∀ j, f (flip x (B j)) ≠ f x) :
    Fintype.card J ≤ s ^ 2 := by
  classical
  by_cases heavy : ∃ p ∈ mask f x, s < 2 * w p
  · obtain ⟨p, hp, large⟩ := heavy
    let D := K.filter fun a => p ∈ a
    have hD : D.Nonempty := ⟨mask f x, Finset.mem_filter.mpr ⟨inside x, hp⟩⟩
    have cD : Closed D := by
      intro a ha b hb c hc
      obtain ⟨ak, pa⟩ := Finset.mem_filter.mp ha
      obtain ⟨bk, pb⟩ := Finset.mem_filter.mp hb
      obtain ⟨ck, pc⟩ := Finset.mem_filter.mp hc
      exact Finset.mem_filter.mpr ⟨closed a ak b bk c ck, by simp [mix, pa, pb, pc]⟩
    apply pack_count B w s D hD load (fun a ha => budget a (Finset.mem_filter.mp ha).1)
    intro j
    obtain ⟨i, hi, y, py, iy⟩ := cohit f x hp (B j) (sens j)
    refine ⟨i, hi, ?_⟩
    have ay : mask f y ∈ D := Finset.mem_filter.mpr ⟨inside y, py⟩
    by_cases eq : i = p
    · subst i
      have same : D.filter (fun a => p ∈ a) = D := by
        ext a
        exact ⟨fun h => (Finset.mem_filter.mp h).1,
          fun h => Finset.mem_filter.mpr ⟨h, (Finset.mem_filter.mp h).2⟩⟩
      rw [same]
      apply Nat.mul_le_mul_right
      exact (Finset.single_le_sum (fun k _ => Nat.zero_le (w k)) py).trans
        (budget _ (inside y))
    · have pair := (two_prices w eq iy py).trans (budget _ (inside y))
      exact light_price cD ⟨mask f y, ay, iy⟩ w s (by omega)
  · apply pack_count B w s K ⟨mask f x, inside x⟩ load budget
    intro j
    obtain ⟨A, hAB, hf, ends⟩ := shrink f x (B j) (sens j)
    have light : ∃ i ∈ A, 2 * w i ≤ s := by
      by_contra none
      have big (i : I) (hi : i ∈ A) : s < 2 * w i :=
        lt_of_not_ge (fun h => none ⟨i, hi, h⟩)
      have ne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
        intro e
        exact hf (by simp [e, flip]))
      obtain ⟨i, hi⟩ := ne
      have singleton : A = {i} := by
        ext k
        rw [Finset.mem_singleton]
        constructor
        · intro hk
          by_contra hki
          have pair := (two_prices w hki (ends hk) (ends hi)).trans (budget _ (inside _))
          have h₁ := big k hk
          have h₂ := big i hi
          omega
        · rintro rfl
          exact hi
      have hx : i ∈ mask f x := mem_mask.mpr (by simpa only [singleton] using hf)
      exact heavy ⟨i, hx, big i hi⟩
    obtain ⟨i, hi, cost⟩ := light
    exact ⟨i, hAB hi, light_price closed ⟨_, inside _, ends hi⟩ w s cost⟩

end AffineStarEnvelope
```
