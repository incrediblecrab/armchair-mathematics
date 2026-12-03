```lean
namespace PrivateCut

noncomputable def cover {V : Type} [Fintype V] (r : V → V → Prop) (s : Finset V) :
    Finset V := by
  classical
  exact s ∪ s.biUnion (firstNeighbors r)

noncomputable def lost {V : Type} [Fintype V] (r : V → V → Prop) (i d : V) :
    Finset V := by
  classical
  exact cover r (firstNeighbors r i) \ cover r ((firstNeighbors r i).erase d)

noncomputable def priv {V : Type} [Fintype V] (r : V → V → Prop) (i d : V) :
    Finset V := by
  classical
  exact (lost r i d).erase d

theorem priv_subset {V : Type} [Fintype V] (r : V → V → Prop) (i d : V) :
    priv r i d ⊆ lost r i d := by
  classical
  exact Finset.erase_subset _ _

theorem mem_priv {V : Type} [Fintype V] (r : V → V → Prop) (i d j : V)
    (hid : r i d) :
    j ∈ priv r i d ↔
      j ≠ d ∧ ¬ r i j ∧ r d j ∧ ∀ t, r i t → r t j → t = d := by
  classical
  simp only [priv, lost, cover, firstNeighbors, Finset.mem_erase, Finset.mem_sdiff,
    Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  grind

theorem card_budget {V : Type} [Fintype V] [DecidableEq V]
    (r : V → V → Prop) (B : V → V → ℚ) (hB : ∀ j k, 0 ≤ B j k)
    (cut : ∀ v u, r v u → ∀ k,
      (if v = k then (1 : ℚ) else 0) + ∑ j ∈ lost r v u, B j k ≤ 2 * B u k)
    (i d : V) (hid : r i d) :
    ((priv r i d).card : ℚ) ≤ 4 * B d d := by
  have hedge (j : V) (hj : j ∈ priv r i d) : 1 ≤ 2 * B j d := by
    have hdj := ((mem_priv r i d j hid).mp hj).2.2.1
    have hh : 1 + ∑ t ∈ lost r d j, B t d ≤ 2 * B j d := by
      simpa using cut d j hdj d
    linarith [Finset.sum_nonneg (s := lost r d j) (fun t _ => hB t d)]
  have hs : ∑ j ∈ priv r i d, B j d ≤ ∑ j ∈ lost r i d, B j d :=
    Finset.sum_le_sum_of_subset_of_nonneg (priv_subset r i d) (fun j _ _ => hB j d)
  have hc := cut i d hid d
  have hn : (0 : ℚ) ≤ (if i = d then 1 else 0) := by split <;> norm_num
  calc
    ((priv r i d).card : ℚ) = ∑ _j ∈ priv r i d, (1 : ℚ) := by simp
    _ ≤ ∑ j ∈ priv r i d, 2 * B j d := Finset.sum_le_sum hedge
    _ = 2 * ∑ j ∈ priv r i d, B j d := (Finset.mul_sum ..).symm
    _ ≤ 4 * B d d := by linarith

theorem second_survives {V : Type} [Fintype V] [DecidableEq V]
    (r : V → V → Prop) (d : V) (hp : ∀ i, r i d → priv r i d = ∅)
    (i j : {t : V // t ≠ d}) :
    j ∈ secondNeighbors (fun a b : {t : V // t ≠ d} => r a.val b.val) i ↔
      j.val ∈ secondNeighbors r i.val := by
  classical
  simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hne, hn, t, hit, htj⟩
    exact ⟨fun h => hne (Subtype.ext h), hn, t.val, hit, htj⟩
  · rintro ⟨hne, hn, u, hiu, huj⟩
    refine ⟨fun he => hne (congrArg Subtype.val he), hn, ?_⟩
    by_cases h : u = d
    · subst u
      by_contra hno
      have huniq (t : V) (hit : r i.val t) (htj : r t j.val) : t = d := by
        by_contra htd
        exact hno ⟨⟨t, htd⟩, hit, htj⟩
      have hm := (mem_priv r i.val d j.val hiu).mpr ⟨j.property, hn, huj, huniq⟩
      simpa [hp i.val hiu] using hm
    · exact ⟨⟨u, h⟩, hiu, huj⟩

end PrivateCut

namespace PrivateCofactor
open Matrix

theorem principal_cofactor {n : ℕ} (M B : Matrix (Fin (n+1)) (Fin (n+1)) ℚ)
    (hMB : M * B = 1) :
    (M.submatrix Fin.succ Fin.succ).det = M.det * B 0 0 := by
  have hadj : M.adjugate = M.det • B := calc
    M.adjugate = M.adjugate * (M * B) := by rw [hMB, mul_one]
    _ = (M.adjugate * M) * B := (mul_assoc ..).symm
    _ = M.det • B := by rw [Matrix.adjugate_mul, smul_mul_assoc, one_mul]
  let T := M.updateRow 0 (Pi.single (0 : Fin (n+1)) (1 : ℚ))
  have hs : T.submatrix Fin.succ (0 : Fin (n+1)).succAbove =
      M.submatrix Fin.succ Fin.succ := by
    ext i j
    simp [T, Matrix.submatrix, Matrix.updateRow, Function.update, Fin.zero_succAbove]
  have hc : M.adjugate 0 0 = (M.submatrix Fin.succ Fin.succ).det := by
    rw [Matrix.adjugate_apply]
    change T.det = _
    rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (0 : Fin (n+1))]
    · rw [hs]
      simp [T, Matrix.updateRow, Function.update]
    · intro j _ hj
      simp [T, Matrix.updateRow, Function.update, Pi.single_apply, hj, Ne.symm hj]
    · simp
  rw [← hc, hadj]
  rfl

theorem zero_diag_of_singular {n : ℕ} (M B : Matrix (Fin (n+1)) (Fin (n+1)) ℚ)
    (hMB : M * B = 1) (hs : (M.submatrix Fin.succ Fin.succ).det = 0) :
    B 0 0 = 0 := by
  have hd := congrArg Matrix.det hMB
  rw [Matrix.det_mul, Matrix.det_one] at hd
  have hn : M.det ≠ 0 := by intro h; simp [h] at hd
  rw [principal_cofactor M B hMB] at hs
  exact (mul_eq_zero.mp hs).resolve_left hn

theorem singular_deletion_preserves_seconds {n : ℕ}
    (M B : Matrix (Fin (n+1)) (Fin (n+1)) ℚ) (r : Fin (n+1) → Fin (n+1) → Prop)
    (hMB : M * B = 1) (hs : (M.submatrix Fin.succ Fin.succ).det = 0)
    (hB : ∀ j k, 0 ≤ B j k)
    (cut : ∀ v u, r v u → ∀ k,
      (if v = k then (1 : ℚ) else 0) + ∑ j ∈ PrivateCut.lost r v u, B j k ≤ 2 * B u k)
    (i j : {t : Fin (n+1) // t ≠ 0}) :
    j ∈ secondNeighbors (fun a b : {t : Fin (n+1) // t ≠ 0} => r a.val b.val) i ↔
      j.val ∈ secondNeighbors r i.val := by
  have hz := zero_diag_of_singular M B hMB hs
  refine PrivateCut.second_survives r 0 ?_ i j
  intro t ht
  apply Finset.card_eq_zero.mp
  have hh := PrivateCut.card_budget r (fun j k => B j k) hB cut t 0 ht
  rw [hz, mul_zero] at hh
  exact_mod_cast (le_antisymm hh (by positivity))

end PrivateCofactor
```
