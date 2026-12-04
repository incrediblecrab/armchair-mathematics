```lean
open scoped BigOperators

theorem sc_projection_load {K J : Type} {I : J → Type} [∀ j, Fintype (I j)]
    (D : K → Finset (Sigma I)) (hd : ∀ k l, k ≠ l → Disjoint (D k) (D l))
    (x : Sigma I → Bool) (j : J) (f : (I j → Bool) → Bool) (S : Finset K)
    (hs : ∀ k ∈ S, f (fun i => flip x (D k) ⟨j,i⟩) ≠ f (fun i => x ⟨j,i⟩)) :
    S.card ≤ blockSensitivityAt f (fun i => x ⟨j,i⟩) := by
  classical
  let row : I j → Bool := fun i => x ⟨j,i⟩
  let proj (k : K) : Finset (I j) :=
    Finset.univ.filter fun i => (Sigma.mk j i) ∈ D k
  have hflip (k : K) :
      flip row (proj k) = (fun i => flip x (D k) ⟨j,i⟩) := by
    funext i
    simp [flip, row, proj]
  have hchg (k : K) (hk : k ∈ S) : f (flip row (proj k)) ≠ f row := by
    rw [hflip]
    exact hs k hk
  have hne (k : K) (hk : k ∈ S) : (proj k).Nonempty := by
    by_contra hn
    have hz : proj k = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    have he : flip row (proj k) = row := by
      funext i
      simp [hz, flip]
    exact hchg k hk (congrArg f he)
  have hdis (k l : K) (hn : k ≠ l) : Disjoint (proj k) (proj l) := by
    apply Finset.disjoint_left.mpr
    intro i hi hi'
    exact Finset.disjoint_left.mp (hd k l hn) (Finset.mem_filter.mp hi).2
      (Finset.mem_filter.mp hi').2
  have hinj : Set.InjOn proj (↑S : Set K) := by
    intro k hk l _ he
    by_contra hn
    obtain ⟨i, hi⟩ := hne k hk
    exact Finset.disjoint_left.mp (hdis k l hn) hi (he ▸ hi)
  let A := S.image proj
  have hA : (∀ U ∈ A, ∀ V ∈ A, U ≠ V → Disjoint U V) ∧
      (∀ U ∈ A, U.Nonempty ∧ f (flip row U) ≠ f row) := by
    constructor
    · intro U hU V hV hUV
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hU
      obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hV
      exact hdis k l (fun e => hUV (congrArg proj e))
    · intro U hU
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hU
      exact ⟨hne k hk, hchg k hk⟩
  change S.card ≤ blockSensitivityAt f row
  have hcard : A.card = S.card := Finset.card_image_of_injOn hinj
  rw [← hcard]
  unfold blockSensitivityAt
  exact le_trans (by simp only [if_pos hA]; exact le_rfl)
    (Finset.le_sup (b := A) (Finset.mem_univ _))

theorem sc_accepting_charge {K J : Type} [Fintype K] [DecidableEq J]
    (C : K → Finset J) (A : Finset J) (w v : J → ℕ) (p q : ℕ)
    (hit : ∀ k, ∃ j ∈ A, j ∈ C k)
    (load : ∀ j ∈ A, (Finset.univ.filter (fun k => j ∈ C k)).card ≤ w j * v j)
    (neighbor : ∀ j ∈ A, v j ≤ p) (row : (∑ j ∈ A, w j) ≤ q) :
    Fintype.card K ≤ p * q := by
  classical
  let cost (k : K) (j : J) : ℕ := if j ∈ C k then 1 else 0
  have hone (k : K) : 1 ≤ ∑ j ∈ A, cost k j := by
    obtain ⟨i, hi, hci⟩ := hit k
    calc
      1 = cost k i := by simp [cost, hci]
      _ ≤ ∑ j ∈ A, cost k j := Finset.single_le_sum (fun j _ => Nat.zero_le _) hi
  calc
    Fintype.card K = ∑ _k : K, 1 := by simp
    _ ≤ ∑ k : K, ∑ j ∈ A, cost k j := Finset.sum_le_sum fun k _ => hone k
    _ = ∑ j ∈ A, ∑ k : K, cost k j := Finset.sum_comm
    _ ≤ ∑ j ∈ A, w j * p := by
      apply Finset.sum_le_sum
      intro j hj
      have hc : (∑ k : K, cost k j) = (Finset.univ.filter (fun k => j ∈ C k)).card := by
        dsimp only [cost]
        rw [← Finset.sum_filter]
        simp
      rw [hc]
      exact (load j hj).trans (Nat.mul_le_mul_left _ (neighbor j hj))
    _ = p * ∑ j ∈ A, w j := by rw [← Finset.sum_mul, Nat.mul_comm]
    _ ≤ p * q := Nat.mul_le_mul_left _ row
```
