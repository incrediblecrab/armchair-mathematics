import Mathlib

open scoped Classical

namespace Problem

noncomputable def flip {I : Type} (x : I → Bool) (B : Finset I) : I → Bool :=
  fun i => if i ∈ B then !(x i) else x i

noncomputable def sensitivityAt {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  (Finset.univ.filter fun i => f (flip x {i}) ≠ f x).card

noncomputable def sensitivity {I : Type} [Fintype I] (f : (I → Bool) → Bool) : ℕ :=
  Finset.univ.sup (sensitivityAt f)

noncomputable def blockSensitivityAt {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  Finset.univ.sup fun blocks : Finset (Finset I) =>
    if (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
        (∀ B ∈ blocks, B.Nonempty ∧ f (flip x B) ≠ f x)
    then blocks.card else 0

noncomputable def blockSensitivity {I : Type} [Fintype I] (f : (I → Bool) → Bool) : ℕ :=
  Finset.univ.sup (blockSensitivityAt f)

def P : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ f : (Fin n → Bool) → Bool,
    (blockSensitivity f : ℝ) ≤ C * (sensitivity f : ℝ) ^ 2


-- from e01/library/l00
abbrev S2Star := ℕ × ℕ × ℕ × ℕ

def s2Edge (v w : ℕ) : Bool :=
  [1, 2, 4, 8, 16, 32].contains (v ^^^ w)

def s2Star (p : S2Star) : Bool :=
  let (v,a,b,c) := p
  decide (v < 64) && s2Edge v a && s2Edge v b && s2Edge v c &&
    (a != b) && (a != c) && (b != c)

def s2Agree (f : ℕ → Bool) (p : S2Star) : Bool :=
  let (v,a,b,c) := p
  (f v == f a) || (f v == f b) || (f v == f c)

private def s2Core : List S2Star := [
  (3,2,1,7), (3,2,1,11), (3,2,1,19), (3,2,1,35),
  (6,7,14,38), (6,4,2,22), (10,11,14,42), (10,8,2,26),
  (12,13,8,4), (12,14,8,4), (12,8,4,28), (12,8,4,44),
  (14,10,6,30), (14,10,6,46), (16,18,20,48), (17,16,21,1),
  (17,19,25,49), (18,19,22,50), (18,19,26,50), (18,16,22,2),
  (20,21,28,52), (20,22,16,4), (20,22,28,52), (21,23,29,53),
  (23,19,31,7), (24,26,16,8), (25,27,29,57), (27,31,19,11),
  (28,29,24,20), (30,31,26,22), (36,37,44,52), (36,38,32,4),
  (37,39,33,45), (39,35,47,7), (45,44,47,13), (46,47,42,38),
  (48,49,32,16), (48,50,32,16), (48,52,32,16), (49,53,57,33)
]

theorem s2_noThreePairs (f : ℕ → Bool)
    (hs : ∀ p : S2Star, s2Star p = true → s2Agree f p = true)
    (hp : f 3 = true ∧ f 12 = true ∧ f 48 = true ∧
          f 1 = false ∧ f 2 = false ∧ f 4 = false ∧
          f 8 = false ∧ f 16 = false ∧ f 32 = false) : False := by
  have valid : s2Core.all s2Star = true := by decide
  have cover : s2Core.all (s2Agree f) = true := by
    exact List.all_eq_true.mpr fun p hp' => hs p (List.all_eq_true.mp valid p hp')
  clear hs valid
  simp only [s2Core, List.all_cons, List.all_nil, s2Agree] at cover
  bv_decide

open scoped BigOperators

namespace OrBound

variable {I K : Type} [Fintype I] [Fintype K]

noncomputable def anyRow (g : (I → Bool) → Bool) (x : K × I → Bool) : Bool := by
  classical
  exact decide (∃ a : K, g (fun i => x (a,i)) = true)

theorem any_true {g : (I → Bool) → Bool} {x : K × I → Bool} :
    anyRow g x = true ↔ ∃ a : K, g (fun i => x (a,i)) = true := by
  classical
  simp [anyRow]

noncomputable def slice (a : K) (B : Finset (K × I)) : Finset I := by
  classical
  exact Finset.univ.filter fun i => (a,i) ∈ B

private theorem count_blocks {U : Type} [Fintype U] (g : (I → Bool) → Bool)
    (v : I → Bool) (D : U → Finset I)
    (hd : ∀ ⦃u t⦄, u ≠ t → Disjoint (D u) (D t))
    (hh : ∀ u, g (flip v (D u)) ≠ g v) :
    Fintype.card U ≤ blockSensitivityAt g v := by
  classical
  have nonemp (u : U) : (D u).Nonempty := by
    rcases (D u).eq_empty_or_nonempty with e | h
    · have ef : flip v (D u) = v := by funext i; simp [flip, e]
      exact False.elim (hh u (congrArg g ef))
    · exact h
  have inj : Function.Injective D := by
    intro u t e
    by_contra hn
    obtain ⟨i, hi⟩ := nonemp u
    exact Finset.disjoint_left.mp (hd hn) hi (e ▸ hi)
  let W := Finset.univ.image D
  have hc : W.card = Fintype.card U := by
    simpa [W] using Finset.card_image_of_injective (Finset.univ : Finset U) inj
  have good : (∀ A ∈ W, ∀ B ∈ W, A ≠ B → Disjoint A B) ∧
      ∀ B ∈ W, B.Nonempty ∧ g (flip v B) ≠ g v := by
    constructor
    · intro A hA B hB hn
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hB
      exact hd (fun e => hn (congrArg D e))
    · intro B hB
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hB
      exact ⟨nonemp u, hh u⟩
  rw [← hc]
  unfold blockSensitivityAt
  apply Finset.le_sup_of_le (Finset.mem_univ W)
  rw [if_pos good]

theorem bs_upper (g : (I → Bool) → Bool) (b₀ b₁ : ℕ)
    (h₀ : ∀ v, g v = false → blockSensitivityAt g v ≤ b₀)
    (h₁ : ∀ v, g v = true → blockSensitivityAt g v ≤ b₁) :
    blockSensitivity (anyRow (K := K) g) ≤ max (Fintype.card K * b₀) b₁ := by
  classical
  unfold blockSensitivity
  apply Finset.sup_le
  intro x _
  unfold blockSensitivityAt
  apply Finset.sup_le
  intro G _
  split_ifs with h
  · let v (a : K) := fun i : I => x (a,i)
    let w (B : G) (a : K) := fun i : I => flip x B.val (a,i)
    have move (B : G) (a : K) : w B a = flip (v a) (slice a B.val) := by
      funext i
      simp [v, w, slice, flip]
    have project (a : K) {U : Type} [Fintype U] (t : U → G)
        (inj : Function.Injective t) (hit : ∀ u, g (w (t u) a) ≠ g (v a)) :
        Fintype.card U ≤ blockSensitivityAt g (v a) := by
      apply count_blocks g (v a) (fun u => slice a (t u).val)
      · intro u z hn
        have hne : (t u).val ≠ (t z).val := fun e => hn (inj (Subtype.ext e))
        have hd := h.1 _ (t u).property _ (t z).property hne
        apply Finset.disjoint_left.mpr
        intro i hi hj
        exact Finset.disjoint_left.mp hd (by simpa [slice] using hi)
          (by simpa [slice] using hj)
      · intro u
        rw [← move]
        exact hit u
    cases hx : anyRow g x with
    | false =>
      have off (a : K) : g (v a) = false := by
        by_contra hn
        have he : g (v a) = true := by simpa using hn
        have e := (any_true (x := x) (g := g)).mpr ⟨a, he⟩
        simp [hx] at e
      have hit (B : G) : ∃ a : K, g (w B a) = true := by
        apply (any_true (g := g) (x := flip x B.val)).mp
        simpa [hx] using (h.2 B.val B.property).2
      choose r hr using hit
      have bound (a : K) : Fintype.card {B : G // r B = a} ≤ b₀ := by
        refine (project a Subtype.val Subtype.val_injective ?_).trans (h₀ _ (off a))
        intro B
        have hh := hr B.val
        rw [B.property] at hh
        simp [hh, off a]
      calc
        G.card = Fintype.card G := (Fintype.card_coe _).symm
        _ = Fintype.card (Σ a : K, {B : G // r B = a}) :=
          Fintype.card_congr (Equiv.sigmaFiberEquiv r).symm
        _ = ∑ a : K, Fintype.card {B : G // r B = a} := by simp
        _ ≤ ∑ _a : K, b₀ := Finset.sum_le_sum fun a _ => bound a
        _ ≤ _ := by simpa using Nat.le_max_left (Fintype.card K * b₀) b₁
    | true =>
      obtain ⟨a, ha⟩ := any_true.mp hx
      have hit (B : G) : g (w B a) ≠ g (v a) := by
        intro e
        have on := (any_true (x := flip x B.val) (g := g)).mpr ⟨a, e.trans ha⟩
        exact (h.2 B.val B.property).2 (on.trans hx.symm)
      have bound := (project a id Function.injective_id hit).trans (h₁ _ ha)
      exact (by simpa using bound : G.card ≤ b₁) |>.trans (Nat.le_max_right _ _)
  · exact Nat.zero_le _

noncomputable def inRow (a : K) (B : Finset I) : Finset (K × I) := by
  classical
  exact Finset.univ.filter fun p => p.1 = a ∧ p.2 ∈ B

private theorem inRow_disjoint {a b : K} {A B : Finset I}
    (h : a ≠ b ∨ Disjoint A B) : Disjoint (inRow a A) (inRow b B) := by
  classical
  apply Finset.disjoint_left.mpr
  intro p hp hq
  simp only [inRow, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
  rcases h with hn | hd
  · exact hn (hp.1.symm.trans hq.1)
  · exact Finset.disjoint_left.mp hd hp.2 hq.2

private theorem move_inRow (x : K × I → Bool) (a : K) (B : Finset I) :
    (fun i => flip x (inRow a B) (a,i)) = flip (fun i => x (a,i)) B := by
  classical
  funext i
  simp [flip, inRow]

theorem bs_lower_off {U : Type} [Fintype U] (g : (I → Bool) → Bool)
    (v : I → Bool) (hv : g v = false) (D : U → Finset I)
    (hd : ∀ ⦃u t⦄, u ≠ t → Disjoint (D u) (D t))
    (hit : ∀ u, g (flip v (D u)) = true) :
    Fintype.card K * Fintype.card U ≤ blockSensitivity (anyRow (K := K) g) := by
  classical
  let x : K × I → Bool := fun p => v p.2
  have off : anyRow g x ≠ true := by
    intro h
    obtain ⟨a, ha⟩ := any_true.mp h
    exact Bool.noConfusion (hv.symm.trans ha)
  have bd := count_blocks (anyRow g) x
    (fun p : K × U => inRow p.1 (D p.2)) (by
      intro p q hn
      apply inRow_disjoint
      by_cases e : p.1 = q.1
      · exact Or.inr (hd (fun e' => hn (Prod.ext e e')))
      · exact Or.inl e) (by
      intro p he
      apply off
      rw [← he]
      apply (any_true (g := g) (x := flip x (inRow p.1 (D p.2)))).mpr
      refine ⟨p.1, ?_⟩
      rw [move_inRow]
      exact hit p.2)
  have top : blockSensitivityAt (anyRow g) x ≤ blockSensitivity (anyRow g) :=
    Finset.le_sup (f := blockSensitivityAt (anyRow g)) (Finset.mem_univ x)
  simpa using bd.trans top

theorem bs_lower_on {U : Type} [Fintype U] (a : K) (g : (I → Bool) → Bool)
    (v z : I → Bool) (hv : g v = true) (hz : g z = false) (D : U → Finset I)
    (hd : ∀ ⦃u t⦄, u ≠ t → Disjoint (D u) (D t))
    (hit : ∀ u, g (flip v (D u)) = false) :
    Fintype.card U ≤ blockSensitivity (anyRow (K := K) g) := by
  classical
  let x : K × I → Bool := fun p => if p.1 = a then v p.2 else z p.2
  have on : anyRow g x = true := (any_true (g := g) (x := x)).mpr
    ⟨a, by simpa [x] using hv⟩
  have bd := count_blocks (anyRow g) x (fun u => inRow a (D u))
    (fun _ _ hn => inRow_disjoint (Or.inr (hd hn))) (by
      intro u he
      obtain ⟨b, hb⟩ := any_true.mp (he.trans on)
      by_cases e : b = a
      · subst b
        rw [move_inRow] at hb
        simpa [x, hit u] using hb
      · have row : (fun i => flip x (inRow a (D u)) (b,i)) = z := by
          funext i
          simp [flip, inRow, x, e]
        rw [row, hz] at hb
        contradiction)
  exact bd.trans (Finset.le_sup (f := blockSensitivityAt (anyRow g)) (Finset.mem_univ x))

end OrBound



end Problem
