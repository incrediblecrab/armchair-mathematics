import Mathlib

/-!
# Question 6.9 of Gournay (arXiv:2610.16834v1): ln |B_{2n}| need not be concave

Page 22: "Question 6.9. Assume G is a group of exponential growth. Is the function n ↦ H_0(P^{2n})
concave? In other words, is the function n ↦ ln |B_{2n}| (where B_n are the balls of radius n)
concave?"

Page 3 (§2): "Throughout, G is a finitely generated group, S = S⁻¹ a finite generating set, | · |
the word length". So B_n = {g : |g| ≤ n}, the elements that are products of at most n elements
of S. We formalise the second ("in other words") form. The identification H_0(P^{2n}) = ln |B_{2n}|
(page 18, for P lazy with support S ∪ {o}) is the paper's and is not formalised here.

Witness: G = Z/3 * Z/5 = `Monoid.CoprodI M` with `M false = Multiplicative (ZMod 3)` and
`M true = Multiplicative (ZMod 5)`, S = {x, x², y, y⁴} = {x, x⁻¹, y, y⁻¹}. Then |B_14| = 576071,
|B_16| = 3271239, |B_18| = 18575943, and |B_14| |B_18| > |B_16|².
-/

open Monoid

namespace BallGrowth

/-! ### The question -/

/-- The ball of radius `n` for `S`: the elements that are products of at most `n` elements of `S`,
i.e. of word length at most `n` (for symmetric `S`). -/
def ball {G : Type*} [Group G] (S : Set G) (n : ℕ) : Set G :=
  {g | ∃ l : List G, l.length ≤ n ∧ (∀ s ∈ l, s ∈ S) ∧ l.prod = g}

/-- Exponential growth, in the strong form: |B_n| ≥ cⁿ for some c > 1 and every n. This implies
liminf |B_n|^{1/n} > 1, so it is at least as strong as any usual definition. -/
def ExpGrowth {G : Type*} [Group G] (S : Set G) : Prop :=
  ∃ c : ℝ, 1 < c ∧ ∀ n : ℕ, c ^ n ≤ ((ball S n).ncard : ℝ)

/-- Question 6.9, read as a claim: for every group G with a finite symmetric generating set S of
exponential growth, n ↦ ln |B_{2n}| is concave on ℕ, i.e. its second differences are ≤ 0:
ln |B_{2n}| + ln |B_{2n+4}| ≤ 2 ln |B_{2n+2}| for every n ≥ 0. -/
def Question69 : Prop :=
  ∀ (G : Type) [Group G] (S : Finset G), (∀ s ∈ S, s⁻¹ ∈ S) →
    Subgroup.closure (S : Set G) = ⊤ → ExpGrowth (S : Set G) →
    ∀ n : ℕ, Real.log ((ball (S : Set G) (2 * n)).ncard : ℝ)
        + Real.log ((ball (S : Set G) (2 * n + 4)).ncard : ℝ)
      ≤ 2 * Real.log ((ball (S : Set G) (2 * n + 2)).ncard : ℝ)

theorem ball_mono {G : Type*} [Group G] {S : Set G} {m n : ℕ} (h : m ≤ n) :
    ball S m ⊆ ball S n := by
  rintro g ⟨l, hl, hS, rfl⟩
  exact ⟨l, hl.trans h, hS, rfl⟩

theorem ball_mul {G : Type*} [Group G] {S : Set G} {m n : ℕ} {a b : G} (ha : a ∈ ball S m)
    (hb : b ∈ ball S n) : a * b ∈ ball S (m + n) := by
  obtain ⟨l, hl, hS, rfl⟩ := ha
  obtain ⟨l', hl', hS', rfl⟩ := hb
  refine ⟨l ++ l', by rw [List.length_append]; omega, ?_, List.prod_append⟩
  intro s hs
  rcases List.mem_append.mp hs with h | h
  · exact hS s h
  · exact hS' s h

/-! ### The free product Z/3 * Z/5 -/

/-- The orders of the two factors. -/
def ord : Bool → ℕ
  | false => 3
  | true => 5

instance (i : Bool) : NeZero (ord i) := by cases i <;> exact ⟨by decide⟩

/-- The factors: `M false = Z/3`, `M true = Z/5`, written multiplicatively. -/
abbrev M (i : Bool) : Type := Multiplicative (ZMod (ord i))

/-- G = Z/3 * Z/5, Mathlib's free product (coproduct) of the family `M`. -/
abbrev G := CoprodI M

/-- The image in G of `gᵃ`, where g generates the factor `M i`. -/
def gen (i : Bool) (a : ZMod (ord i)) : G := CoprodI.of (M := M) (i := i) (Multiplicative.ofAdd a)

/-- S = {x, x⁻¹ = x², y, y⁻¹ = y⁴}, with x and y the generators of the two factors. -/
def S : Finset G := {gen false 1, gen false (-1), gen true 1, gen true (-1)}

/-- The word length of a syllable `m = gᵃ` in its cyclic factor Z/k with generators g^{±1}:
min(a, k − a). -/
def syl (i : Bool) (m : M i) : ℕ :=
  min (Multiplicative.toAdd m).val (ord i - (Multiplicative.toAdd m).val)

theorem syl_one (i : Bool) : syl i 1 = 0 := by cases i <;> decide +kernel

theorem syl_pos (i : Bool) (m : M i) (hm : m ≠ 1) : 1 ≤ syl i m := by
  cases i <;> revert m <;> decide +kernel

theorem syl_mul_le (i : Bool) (m h : M i) (hm : syl i m ≤ 1) : syl i (m * h) ≤ 1 + syl i h := by
  cases i <;> revert m h <;> decide +kernel

/-- Every syllable has length 0, 1 or 2, and a syllable of length 2 is the square of one of
length 1. -/
theorem syl_cases (i : Bool) (m : M i) :
    m = 1 ∨ syl i m = 1 ∨ (syl i m = 2 ∧ ∃ a : M i, syl i a = 1 ∧ a * a = m) := by
  cases i <;> revert m <;> decide +kernel

theorem syl_one_iff (i : Bool) (m : M i) :
    syl i m = 1 ↔ m = Multiplicative.ofAdd 1 ∨ m = Multiplicative.ofAdd (-1) := by
  cases i <;> revert m <;> decide +kernel

theorem mem_S {s : G} : s ∈ S ↔ ∃ (i : Bool) (m : M i), syl i m = 1 ∧ s = CoprodI.of m := by
  constructor
  · intro h
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact ⟨false, Multiplicative.ofAdd 1, by decide +kernel, rfl⟩
    · exact ⟨false, Multiplicative.ofAdd (-1), by decide +kernel, rfl⟩
    · exact ⟨true, Multiplicative.ofAdd 1, by decide +kernel, rfl⟩
    · exact ⟨true, Multiplicative.ofAdd (-1), by decide +kernel, rfl⟩
  · rintro ⟨i, m, hm, rfl⟩
    rcases (syl_one_iff i m).mp hm with rfl | rfl <;> cases i
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self _)))

theorem syl_inv (i : Bool) (m : M i) : syl i m⁻¹ = syl i m := by
  cases i <;> revert m <;> decide +kernel

theorem S_symm : ∀ s ∈ S, s⁻¹ ∈ S := by
  intro s hs
  obtain ⟨i, m, hm, rfl⟩ := mem_S.mp hs
  exact mem_S.mpr ⟨i, m⁻¹, by rw [syl_inv]; exact hm, (map_inv CoprodI.of m).symm⟩

/-! ### Word length of a reduced word -/

open CoprodI

/-- The weight of a reduced word: the sum of the lengths of its syllables. -/
def wt (w : Word M) : ℕ := (w.toList.map (fun l => syl l.1 l.2)).sum

theorem wt_rcons {i : Bool} (p : Word.Pair M i) : wt (Word.rcons p) = syl i p.head + wt p.tail := by
  unfold Word.rcons
  split_ifs with h
  · rw [h, syl_one, zero_add]
  · simp [wt, Word.cons]

theorem wt_equivPair (i : Bool) (w : Word M) :
    wt w = syl i (Word.equivPair i w).head + wt (Word.equivPair i w).tail := by
  rw [← wt_rcons, ← Word.equivPair_symm, Equiv.symm_apply_apply]

theorem wt_smul_le {i : Bool} (m : M i) (hm : syl i m ≤ 1) (w : Word M) :
    wt (CoprodI.of m • w) ≤ 1 + wt w := by
  rw [Word.of_smul_def, wt_rcons]
  have h1 := syl_mul_le i m (Word.equivPair i w).head hm
  have h2 := wt_equivPair i w
  dsimp only
  omega

/-- An element of the ball of radius n has a reduced word of weight at most n. -/
theorem wt_le_of_mem_ball {n : ℕ} {g : G} (hg : g ∈ ball (S : Set G) n) :
    wt (Word.equiv g) ≤ n := by
  obtain ⟨l, hl, hS, rfl⟩ := hg
  induction l generalizing n with
  | nil =>
    show wt (([] : List G).prod • Word.empty) ≤ n
    rw [List.prod_nil, one_smul]
    simp [wt]
  | cons s l ih =>
    have hs := hS s List.mem_cons_self
    obtain ⟨i, m, hm, rfl⟩ := mem_S.mp (Finset.mem_coe.mp hs)
    have hl' : l.length ≤ n - 1 := by simp only [List.length_cons] at hl; omega
    have ih' := ih (n := n - 1) hl' (fun t ht => hS t (List.mem_cons_of_mem _ ht))
    rw [List.prod_cons]
    have e : Word.equiv (CoprodI.of m * l.prod) = CoprodI.of m • Word.equiv l.prod := by
      show (CoprodI.of (M := M) m * l.prod) • (Word.empty : Word M)
        = CoprodI.of (M := M) m • (l.prod • (Word.empty : Word M))
      exact mul_smul _ _ _
    rw [e]
    have := wt_smul_le m hm.le (Word.equiv l.prod)
    simp only [List.length_cons] at hl
    omega

/-- The product of a reduced word of weight k lies in the ball of radius k. -/
theorem of_mem_ball (i : Bool) (m : M i) : CoprodI.of m ∈ ball (S : Set G) (syl i m) := by
  rcases syl_cases i m with rfl | h | ⟨h, a, ha, rfl⟩
  · rw [syl_one, map_one]
    exact ⟨[], le_refl _, fun s hs => by simp at hs, by simp⟩
  · have hs' : CoprodI.of m ∈ (S : Set G) := Finset.mem_coe.mpr (mem_S.mpr ⟨i, m, h, rfl⟩)
    rw [h]
    refine ⟨[CoprodI.of m], le_refl _, fun s hs => ?_, by simp⟩
    rw [List.mem_singleton] at hs
    subst hs
    exact hs'
  · have hs' : CoprodI.of a ∈ (S : Set G) := Finset.mem_coe.mpr (mem_S.mpr ⟨i, a, ha, rfl⟩)
    rw [h, map_mul]
    refine ⟨[CoprodI.of a, CoprodI.of a], le_refl _, fun s hs => ?_, by simp⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> exact hs'

theorem prod_mem_ball (w : Word M) : w.prod ∈ ball (S : Set G) (wt w) := by
  induction w using Word.consRecOn with
  | empty => exact ⟨[], Nat.zero_le _, fun s hs => by simp at hs, by simp⟩
  | cons i m w h1 h2 ih =>
    rw [Word.prod_cons]
    have hw : wt (Word.cons m w h1 h2) = syl i m + wt w := by simp [wt, Word.cons]
    rw [hw]
    exact ball_mul (of_mem_ball i m) ih

theorem mem_ball_iff (n : ℕ) (g : G) : g ∈ ball (S : Set G) n ↔ wt (Word.equiv g) ≤ n := by
  constructor
  · exact wt_le_of_mem_ball
  · intro h
    have hp := prod_mem_ball (Word.equiv g)
    have e : (Word.equiv g).prod = g := Word.equiv.symm_apply_apply g
    rw [e] at hp
    exact ball_mono h hp

theorem S_closure : Subgroup.closure (S : Set G) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  obtain ⟨l, -, hS, rfl⟩ := (mem_ball_iff (wt (Word.equiv g)) g).mpr le_rfl
  exact list_prod_mem (fun s hs => Subgroup.subset_closure (hS s hs))

/-! ### Counting reduced words of each weight -/

/-- A letter of the free product: a factor index and an element of that factor. -/
abbrev L := Σ i, M i

/-- The weight of a letter. -/
def lw (x : L) : ℕ := syl x.1 x.2

/-- The weight of a list of letters. -/
def wtL (l : List L) : ℕ := (l.map lw).sum

/-- A list of letters is a reduced word: no trivial letter, consecutive letters in different
factors. -/
def Valid (l : List L) : Prop := (∀ x ∈ l, x.2 ≠ 1) ∧ l.IsChain (fun a b => a.1 ≠ b.1)

instance (l : List L) : Decidable (Valid l) :=
  inferInstanceAs (Decidable ((∀ x ∈ l, x.2 ≠ 1) ∧ l.IsChain (fun a b => a.1 ≠ b.1)))

/-- All lists of letters of length at most k. -/
def lists : ℕ → Finset (List L)
  | 0 => {[]}
  | k + 1 => insert [] ((Finset.univ ×ˢ lists k).image (fun p => p.1 :: p.2))

theorem mem_lists (k : ℕ) (l : List L) : l ∈ lists k ↔ l.length ≤ k := by
  induction k generalizing l with
  | zero => cases l <;> simp [lists]
  | succ k ih =>
    cases l with
    | nil => simp [lists]
    | cons x t =>
      rw [lists, Finset.mem_insert, Finset.mem_image]
      constructor
      · rintro (h | ⟨⟨y, u⟩, hu, he⟩)
        · cases h
        · cases he
          exact Nat.succ_le_succ ((ih _).mp (Finset.mem_product.mp hu).2)
      · intro h
        exact Or.inr ⟨(x, t), Finset.mem_product.mpr
          ⟨Finset.mem_univ _, (ih t).mpr (Nat.le_of_succ_le_succ h)⟩, rfl⟩

theorem length_le_wtL (l : List L) (h : ∀ x ∈ l, x.2 ≠ 1) : l.length ≤ wtL l := by
  induction l with
  | nil => simp [wtL]
  | cons x t ih =>
    have hx : 1 ≤ lw x := syl_pos x.1 x.2 (h x (by simp))
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simpa [wtL, Nat.succ_eq_add_one, Nat.add_comm] using Nat.add_le_add hx ht

/-- Reduced words of weight k whose first letter is not in factor b (the empty word included). -/
def E (k : ℕ) (b : Bool) : Finset (List L) :=
  (lists k).filter (fun l => Valid l ∧ wtL l = k ∧ l.head?.map Sigma.fst ≠ some b)

/-- The nontrivial letters. -/
def letters : Finset L := Finset.univ.filter (fun x : L => x.2 ≠ 1)

theorem letters_weights :
    (letters.val.map (fun x => (lw x, x.1))) =
      {(1, false), (1, false), (1, true), (2, true), (2, true), (1, true)} := by
  decide +kernel

/-- Splitting off the first letter. -/
private theorem mem_E_iff (k : ℕ) (b : Bool) (l : List L) :
    l ∈ E k b ↔ Valid l ∧ wtL l = k ∧ l.head?.map Sigma.fst ≠ some b := by
  rw [E, Finset.mem_filter, mem_lists]
  exact ⟨fun h => h.2, fun h => ⟨(length_le_wtL l h.1.1).trans h.2.1.le, h⟩⟩

private theorem valid_cons_iff (x : L) (t : List L) :
    Valid (x :: t) ↔ x.2 ≠ 1 ∧ Valid t ∧ t.head?.map Sigma.fst ≠ some x.1 := by
  cases t <;>
    simp [Valid, List.isChain_nil, List.isChain_singleton, List.isChain_cons_cons,
      ne_comm, and_assoc, and_left_comm, and_comm]

private theorem cons_mem_E_iff (x : L) (t : List L) (k : ℕ) (b : Bool) :
    x :: t ∈ E k b ↔
      x ∈ letters.filter (fun y => y.1 ≠ b ∧ lw y ≤ k) ∧ t ∈ E (k - lw x) x.1 := by
  have hw : wtL (x :: t) = lw x + wtL t := by simp [wtL]
  simp only [mem_E_iff, valid_cons_iff, letters, Finset.mem_filter, Finset.mem_univ,
    true_and, hw, List.head?_cons, Option.map_some, ne_eq, Option.some.injEq]
  constructor
  · rintro ⟨⟨hx, ht, hh⟩, he, hb⟩
    exact ⟨⟨hx, hb, by omega⟩, ht, by omega, hh⟩
  · rintro ⟨⟨hx, hb, hle⟩, ht, he, hh⟩
    exact ⟨⟨hx, ht, hh⟩, by omega, hb⟩

theorem E_succ (k : ℕ) (hk : 1 ≤ k) (b : Bool) :
    E k b = (letters.filter (fun x => x.1 ≠ b ∧ lw x ≤ k)).biUnion
      (fun x => (E (k - lw x) x.1).image (List.cons x)) := by
  ext l
  simp only [Finset.mem_biUnion, Finset.mem_image]
  constructor
  · intro hl
    cases l with
    | nil =>
      have he : 0 = k := by
        simpa [wtL] using ((mem_E_iff k b []).mp hl).2.1
      omega
    | cons x t =>
      obtain ⟨hx, ht⟩ := (cons_mem_E_iff x t k b).mp hl
      exact ⟨x, hx, t, ht, rfl⟩
  · rintro ⟨x, hx, t, ht, rfl⟩
    exact (cons_mem_E_iff x t k b).mpr ⟨hx, ht⟩

theorem card_E_succ (k : ℕ) (hk : 1 ≤ k) (b : Bool) :
    (E k b).card = ∑ x ∈ letters.filter (fun x => x.1 ≠ b ∧ lw x ≤ k), (E (k - lw x) x.1).card := by
  rw [E_succ k hk b, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro x _
    exact Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)
  · intro x hx y hy hxy
    apply Finset.disjoint_left.mpr
    intro l hlx hly
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hlx
    obtain ⟨t, _, he⟩ := Finset.mem_image.mp hly
    exact hxy (List.cons.inj he).1.symm

/-- The recurrence: f k b counts reduced words of weight k whose first letter is not in factor b. -/
def f : ℕ → Bool → ℕ
  | 0, _ => 1
  | 1, _ => 2
  | n + 2, true => 2 * f (n + 1) false
  | n + 2, false => 2 * f (n + 1) true + 2 * f n true

private theorem sum_letter_weights (F : ℕ × Bool → ℕ) :
    (∑ x ∈ letters, F (lw x, x.1)) =
      2 * F (1, false) + 2 * F (1, true) + 2 * F (2, true) := by
  calc
    _ = ((letters.val.map (fun x => (lw x, x.1))).map F).sum := by
      rw [Finset.sum_eq_multiset_sum, Multiset.map_map]
      rfl
    _ = _ := by
      rw [letters_weights]
      simp [two_mul, add_assoc, add_left_comm, add_comm]

theorem card_E (k : ℕ) (b : Bool) : (E k b).card = f k b := by
  induction k using Nat.strong_induction_on generalizing b with
  | ind k ih =>
    rcases k with _ | k
    · cases b <;> decide +kernel
    rcases k with _ | n
    · cases b <;> decide +kernel
    change (E (n + 2) b).card = f (n + 2) b
    rw [card_E_succ (n + 2) (by omega) b]
    let F : ℕ × Bool → ℕ := fun p =>
      if p.2 ≠ b ∧ p.1 ≤ n + 2 then f (n + 2 - p.1) p.2 else 0
    calc
      _ = ∑ x ∈ letters.filter (fun x => x.1 ≠ b ∧ lw x ≤ n + 2),
            f (n + 2 - lw x) x.1 := by
        apply Finset.sum_congr rfl
        intro x hx
        have hl : x ∈ letters := (Finset.mem_filter.mp hx).1
        have hp : 1 ≤ lw x := syl_pos x.1 x.2 (by simpa [letters] using hl)
        exact ih (n + 2 - lw x) (by omega) x.1
      _ = ∑ x ∈ letters, F (lw x, x.1) := by rw [Finset.sum_filter]
      _ = f (n + 2) b := by
        rw [sum_letter_weights F]
        dsimp only [F]
        have h₁ : 1 ≤ n + 2 := by omega
        have h₂ : 2 ≤ n + 2 := by omega
        have d₁ : n + 2 - 1 = n + 1 := by omega
        have d₂ : n + 2 - 2 = n := by omega
        cases b <;> simp [f, h₁, h₂, d₁, d₂] <;> omega

/-- Sphere sizes: 1 at radius 0, and f k true + f k false otherwise. -/
def sphere (n : ℕ) : ℕ := if n = 0 then 1 else f n true + f n false

/-- Ball sizes. -/
def ballC (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), sphere k

/-- Reduced words of weight at most n, as lists. -/
def Lb (n : ℕ) : Finset (List L) := (lists n).filter (fun l => Valid l ∧ wtL l ≤ n)

private theorem mem_Lb_iff (n : ℕ) (l : List L) :
    l ∈ Lb n ↔ Valid l ∧ wtL l ≤ n := by
  simp only [Lb, Finset.mem_filter, mem_lists]
  exact ⟨And.right, fun h => ⟨(length_le_wtL l h.1.1).trans h.2, h⟩⟩

theorem card_Lb (n : ℕ) : (Lb n).card = ballC n := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
      have hsplit : Lb (n + 1) = Lb n ∪ (E (n + 1) true ∪ E (n + 1) false) := by
        ext l
        simp only [Finset.mem_union, mem_Lb_iff, mem_E_iff]
        constructor
        · rintro ⟨hv, hw⟩
          by_cases h : wtL l ≤ n
          · exact Or.inl ⟨hv, h⟩
          · right
            have he : wtL l = n + 1 := by omega
            by_cases ht : l.head?.map Sigma.fst = some true
            · exact Or.inr ⟨hv, he, by simp [ht]⟩
            · exact Or.inl ⟨hv, he, ht⟩
        · rintro (⟨hv, hw⟩ | ⟨hv, hw, _⟩ | ⟨hv, hw, _⟩) <;>
            exact ⟨hv, by omega⟩
      have hd₁ : Disjoint (Lb n) (E (n + 1) true ∪ E (n + 1) false) := by
        simp only [Finset.disjoint_left, Finset.mem_union, mem_Lb_iff, mem_E_iff]
        rintro l ⟨_, hw⟩ (⟨_, he, _⟩ | ⟨_, he, _⟩) <;> omega
      have hd₂ : Disjoint (E (n + 1) true) (E (n + 1) false) := by
        simp only [Finset.disjoint_left, mem_E_iff]
        rintro l ⟨_, hw, ht⟩ ⟨_, _, hf⟩
        cases l with
        | nil => simp [wtL] at hw
        | cons x xs =>
            cases hx : x.1 with
            | false => exact hf (by simp [hx])
            | true => exact ht (by simp [hx])
      have hsum : ballC (n + 1) = ballC n + sphere (n + 1) := by
        unfold ballC
        rw [Finset.sum_range_succ]
      rw [hsplit, Finset.card_union_of_disjoint hd₁, Finset.card_union_of_disjoint hd₂,
        ih, hsum]
      simp [card_E, sphere]

theorem ncard_ball (n : ℕ) : (ball (S : Set G) n).ncard = ballC n := by
  let toL (g : G) : List L := (Word.equiv g).toList
  have hinj : Function.Injective toL := by
    intro a b hab
    apply (Word.equiv : G ≃ Word M).injective
    apply Word.ext
    exact hab
  have himage : toL '' ball (S : Set G) n = (↑(Lb n) : Set (List L)) := by
    ext l
    constructor
    · rintro ⟨g, hg, rfl⟩
      apply (mem_Lb_iff n _).2
      exact ⟨⟨(Word.equiv g).ne_one, (Word.equiv g).chain_ne⟩, (mem_ball_iff n g).1 hg⟩
    · intro hl
      obtain ⟨hv, hw⟩ := (mem_Lb_iff n l).1 hl
      let w : Word M := ⟨l, hv.1, hv.2⟩
      refine ⟨Word.equiv.symm w, (mem_ball_iff n _).2 ?_, ?_⟩
      · simpa only [Equiv.apply_symm_apply] using (show wt w ≤ n from hw)
      · change (Word.equiv (Word.equiv.symm w)).toList = l
        rw [Equiv.apply_symm_apply]
  calc
    (ball (S : Set G) n).ncard = (toL '' ball (S : Set G) n).ncard := by
      symm
      apply Set.ncard_image_of_injective
      exact hinj
    _ = (Lb n).card := by rw [himage, Set.ncard_coe_finset]
    _ = ballC n := card_Lb n

/-! ### Exponential growth and the failure of concavity -/

theorem f_ge (n : ℕ) (b : Bool) : 2 ^ n ≤ f n b := by
  induction n generalizing b with
  | zero => cases b <;> decide +kernel
  | succ n ih =>
      cases n with
      | zero => cases b <;> decide +kernel
      | succ k =>
          have ht := ih true
          have hf := ih false
          rw [pow_succ]
          cases b with
          | false =>
              change 2 ^ (k + 1) * 2 ≤ 2 * f (k + 1) true + 2 * f k true
              omega
          | true =>
              change 2 ^ (k + 1) * 2 ≤ 2 * f (k + 1) false
              omega

theorem ballC_ge (n : ℕ) : 2 ^ n ≤ ballC n := by
  cases n with
  | zero => decide +kernel
  | succ k =>
      calc
        2 ^ (k + 1) ≤ f (k + 1) true := f_ge _ _
        _ ≤ sphere (k + 1) := by simp [sphere] <;> omega
        _ ≤ ballC (k + 1) := by
          unfold ballC
          exact Finset.single_le_sum (fun i _ => Nat.zero_le (sphere i))
            (Finset.mem_range.mpr (Nat.lt_succ_self (k + 1)))

theorem expGrowth : ExpGrowth (S : Set G) := by
  refine ⟨2, by norm_num, fun n => ?_⟩
  rw [ncard_ball]
  exact_mod_cast ballC_ge n

theorem ballC_values : ballC 14 = 576071 ∧ ballC 16 = 3271239 ∧ ballC 18 = 18575943 := by
  decide +kernel

/-- |B_14| |B_18| − |B_16|² = 57464832 > 0. -/
theorem not_concave_at_8 :
    2 * Real.log ((ball (S : Set G) 16).ncard : ℝ)
      < Real.log ((ball (S : Set G) 14).ncard : ℝ) + Real.log ((ball (S : Set G) 18).ncard : ℝ) := by
  obtain ⟨h14, h16, h18⟩ := ballC_values
  simp only [ncard_ball, h14, h16, h18, Nat.cast_ofNat, two_mul]
  rw [← Real.log_mul (by norm_num : (3271239 : ℝ) ≠ 0) (by norm_num : (3271239 : ℝ) ≠ 0),
    ← Real.log_mul (by norm_num : (576071 : ℝ) ≠ 0) (by norm_num : (18575943 : ℝ) ≠ 0)]
  apply Real.log_lt_log <;> norm_num

/-- Question 6.9 has a negative answer. -/
theorem not_question69 : ¬ Question69 := by
  intro h
  have := h G S S_symm S_closure expGrowth 7
  have h2 := not_concave_at_8
  norm_num at this
  linarith

end BallGrowth

