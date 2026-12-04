```lean
namespace WeightedCap

variable {I : Type} [Fintype I] [DecidableEq I]

def up (f : Finset I → Bool) (A : Finset I) : Finset I :=
  (Finset.univ \ A).filter fun i => f (insert i A) ≠ f A

def dn (f : Finset I → Bool) (A : Finset I) : Finset I :=
  A.filter fun i => f (A.erase i) ≠ f A

def Cap (f : Finset I → Bool) (K r : ℝ) : Prop :=
  ∀ A, ((up f A).card : ℝ) + r * ((dn f A).card : ℝ) <
    K * (if f A then r else 1)

def NoPeak (f : Finset I → Bool) : Prop :=
  ∀ (A : Finset I) (i j : I), f A = false → f (insert i A) = true →
    f (insert j (insert i A)) = true

theorem noPeak_of_low {f : Finset I → Bool} {K r : ℝ}
    (cap : Cap f K r) (hr : 0 ≤ r) (low : K*r ≤ 1+r) : NoPeak f := by
  intro A i j hA hi
  cases hj : f (insert j (insert i A)) with
  | true => rfl
  | false =>
    have ni : i ∉ A := by
      intro h
      rw [Finset.insert_eq_of_mem h, hA] at hi
      contradiction
    have nj : j ∉ insert i A := by
      intro h
      rw [Finset.insert_eq_of_mem h, hi] at hj
      contradiction
    have hu : j ∈ up f (insert i A) := by simp [up, nj, hi, hj]
    have hd : i ∈ dn f (insert i A) := by simp [dn, ni, hi, hA]
    have u : (1:ℝ) ≤ ((up f (insert i A)).card : ℝ) := by
      exact_mod_cast (Finset.card_pos.mpr ⟨_,hu⟩ : 0 < (up f (insert i A)).card)
    have d : (1:ℝ) ≤ ((dn f (insert i A)).card : ℝ) := by
      exact_mod_cast (Finset.card_pos.mpr ⟨_,hd⟩ : 0 < (dn f (insert i A)).card)
    have hc := cap (insert i A)
    simp only [hi, ite_true, Bool.true_eq_true] at hc
    nlinarith [mul_le_mul_of_nonneg_left d hr]

theorem extend_true {f : Finset I → Bool} (h : NoPeak f)
    (T S : Finset I) (i : I) (hs : f (insert i S) = true)
    (hz : ∀ A ⊆ T ∪ S, f A = false) : f (insert i (T ∪ S)) = true := by
  induction T using Finset.induction_on with
  | empty => simpa using hs
  | @insert j T hj ih =>
    have sub : T ∪ S ⊆ insert j T ∪ S := by
      rw [Finset.insert_union]
      exact Finset.subset_insert ..
    have step := h (T ∪ S) i j (hz _ sub) (ih (fun A hA => hz _ (hA.trans sub)))
    rwa [Finset.insert_union, Finset.insert_comm i j] 

theorem extend_false {f : Finset I → Bool} (h : NoPeak f)
    {X : Finset I} {i : I} (hx : ∀ A ⊆ X, f A = false)
    (hi : f (insert i X) = false) :
    ∀ A ⊆ insert i X, f A = false := by
  intro A hA
  have sub : A.erase i ⊆ X := by
    intro j hj
    exact (Finset.mem_insert.mp (hA (Finset.mem_of_mem_erase hj))).resolve_left
      (Finset.ne_of_mem_erase hj)
  by_cases hm : i ∈ A
  · cases e : f A with
    | false => rfl
    | true =>
      have ep : f (insert i (A.erase i)) = true := by simpa [Finset.insert_erase hm] using e
      have hh := extend_true h X (A.erase i) i ep (by
        rw [Finset.union_eq_left.mpr sub]
        exact hx)
      rw [Finset.union_eq_left.mpr sub, hi] at hh
      contradiction
  · exact hx _ (fun j hj => (Finset.mem_insert.mp (hA hj)).resolve_left
      (fun he => hm (he ▸ hj)))

theorem low_block_bound {f : Finset I → Bool} {K r : ℝ}
    (cap : Cap f K r) (hr : 0 ≤ r) (low : K*r ≤ 1+r) (h0 : f ∅ = false)
    {m : ℕ} (B : Fin m → Finset I) (hon : ∀ t, f (B t) = true)
    (dis : ∀ t u, t ≠ u → Disjoint (B t) (B u)) : (m : ℝ) < K := by
  classical
  let cubes := Finset.univ.filter fun X : Finset I => ∀ A ⊆ X, f A = false
  have mem (X : Finset I) : X ∈ cubes ↔ ∀ A ⊆ X, f A = false := by simp [cubes]
  have ne : cubes.Nonempty := ⟨∅, (mem _).mpr (by simpa using h0)⟩
  obtain ⟨X,hX,hmax⟩ := Finset.exists_max_image cubes Finset.card ne
  have hx := (mem X).mp hX
  have fx := hx X (Finset.Subset.refl _)
  have ext (i : I) (h : i ∉ X) : i ∈ up f X := by
    cases e : f (insert i X) with
    | true => simp [up, h, fx, e]
    | false =>
      have hy := (mem _).mpr (extend_false (noPeak_of_low cap hr low) hx e)
      have hh := hmax (insert i X) hy
      rw [Finset.card_insert_of_notMem h] at hh
      omega
  have miss (t : Fin m) : ∃ i ∈ B t, i ∉ X := by
    by_contra! hh
    have := hx (B t) hh
    rw [hon] at this
    contradiction
  choose j hj hj' using miss
  let hit (t : Fin m) : ↥(up f X) := ⟨j t, ext _ (hj' t)⟩
  have inj : Function.Injective hit := by
    intro t u he
    by_contra hn
    have eq : j t = j u := congrArg Subtype.val he
    exact Finset.disjoint_left.mp (dis t u hn) (hj t) (eq.symm ▸ hj u)
  have le : m ≤ (up f X).card := by simpa using Fintype.card_le_of_injective hit inj
  have hc := cap X
  simp [fx] at hc
  have le' : (m : ℝ) ≤ ((up f X).card : ℝ) := by exact_mod_cast le
  linarith [mul_nonneg hr (Nat.cast_nonneg (dn f X).card : (0:ℝ) ≤ _)]

end WeightedCap
```
