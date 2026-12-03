```lean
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
        have e := any_true.mpr (x := x) (g := g) ⟨a, he⟩
        simp [hx] at e
      have hit (B : G) : ∃ a : K, g (w B a) = true := by
        apply any_true.mp (x := flip x B.val)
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
        have on := any_true.mpr (x := flip x B.val) (g := g) ⟨a, e.trans ha⟩
        exact (h.2 B.val B.property).2 (on.trans hx.symm)
      have bound := (project a id Function.injective_id hit).trans (h₁ _ ha)
      exact (by simpa using bound : G.card ≤ b₁) |>.trans (Nat.le_max_right _ _)
  · exact Nat.zero_le _

end OrBound
```
