```lean
namespace ChartLedger

open _root_.Problem.Problem.N60Loss
open _root_.Problem.Problem.N60Repair

private theorem flip_empty {I : Type} (x : I → Bool) : flip x ∅ = x := by
  funext k
  simp [flip]

private theorem block_nonempty {I : Type} {f : (I → Bool) → Bool}
    {x : I → Bool} {A : Finset I} (hit : f (flip x A) ≠ f x) : A.Nonempty := by
  by_contra! h
  simp [h, flip_empty] at hit

noncomputable def losses {I K : Type} [Fintype K]
    (f : (I → Bool) → Bool) (x : I → Bool) (W : K → Finset I) (i : I) :
    Finset K :=
  Finset.univ.filter fun k => Lost f x i (W k)

theorem ledger {I K : Type} [Fintype I] [Fintype K]
    (f : (I → Bool) → Bool) (x : I → Bool) (W : K → Finset I)
    (pack : Fits f x W) (floor : Floor K f (∑ k, (W k).card))
    (U : Finset I) (covered : ∀ i ∈ U, ∃ d, i ∈ W d)
    (neutral : ∀ i ∈ U, f (flip x {i}) = f x) :
    (∑ k, (W k).card) + U.card +
        (∑ i ∈ U, ((losses f x W i).card - 1)) ≤
      Fintype.card K * sensitivity f := by
  classical
  let col (k : K) := U.filter fun i => Lost f x i (W k)
  have tight := squeeze floor x W pack.1 rfl
    (fun k => ⟨W k, Finset.Subset.rfl, pack.2 k⟩)
  have pos (i : I) (hi : i ∈ U) : 0 < (losses f x W i).card := by
    obtain ⟨d, hd⟩ := covered i hi
    obtain ⟨l, _, hl⟩ := some_loss f x W pack floor d hd (neutral i hi)
    apply Finset.card_pos.mpr
    exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun A hA _ => hl A hA⟩⟩
  have cap (k : K) : (W k).card + (col k).card ≤ sensitivity f := by
    apply endpoint_capacity f x (W k) (col k) (block_nonempty (pack.2 k)) (pack.2 k)
    · intro i hi
      by_contra hn
      have eq := (tight k _ (Finset.erase_subset _ _)).1 hn
      exact Finset.notMem_erase i (W k) (eq.symm ▸ hi)
    · apply Finset.disjoint_left.mpr
      intro i hi hc
      obtain ⟨hu, lost⟩ := Finset.mem_filter.mp hc
      have shortened : f (flip (flip x {i}) ((W k).erase i)) ≠ f (flip x {i}) := by
        rw [shift_erase x (W k) hi, neutral i hu]
        exact pack.2 k
      rcases ((W k).erase i).eq_empty_or_nonempty with h | h
      · exact shortened (by rw [h, flip_empty])
      · exact shortened (lost _ (Finset.erase_subset _ _) h)
    · intro i hi
      obtain ⟨hu, lost⟩ := Finset.mem_filter.mp hi
      exact ⟨neutral i hu, lost⟩
  have count : (∑ i ∈ U, (losses f x W i).card) = ∑ k, (col k).card := by
    calc
      _ = ∑ i ∈ U, ∑ k : K, if Lost f x i (W k) then (1 : ℕ) else 0 := by
        simp [losses, ← Finset.sum_filter]
      _ = ∑ k : K, ∑ i ∈ U, if Lost f x i (W k) then (1 : ℕ) else 0 :=
        Finset.sum_comm
      _ = _ := by simp [col, ← Finset.sum_filter]
  have budget := Finset.sum_le_sum (s := (Finset.univ : Finset K)) (fun k _ => cap k)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at budget
  have eq : U.card + (∑ i ∈ U, ((losses f x W i).card - 1)) =
      ∑ i ∈ U, (losses f x W i).card := by
    calc
      _ = ∑ i ∈ U, (1 + ((losses f x W i).card - 1)) := by
        simp [Finset.sum_add_distrib]
      _ = _ := Finset.sum_congr rfl fun i hi => by have := pos i hi; omega
  rw [Nat.add_assoc, eq, count]
  simpa using budget

theorem excess60 {I K : Type} [Fintype I] [Fintype K]
    (f : (I → Bool) → Bool) (x : I → Bool) (W : K → Finset I)
    (pack : Fits f x W) (floor : Floor K f (∑ k, (W k).card))
    (U : Finset I) (covered : ∀ i ∈ U, ∃ d, i ∈ W d)
    (neutral : ∀ i ∈ U, f (flip x {i}) = f x)
    (a : ℕ) (size : (∑ k, (W k).card) = 60) (hu : U.card + a = 60)
    (hk : Fintype.card K = 26) (hs : sensitivity f ≤ 5) :
    (∑ i ∈ U, ((losses f x W i).card - 1)) ≤ 10 + a := by
  have h := ledger f x W pack floor U covered neutral
  rw [size, hk] at h
  omega

theorem slice_packing_bound {I K : Type} [Fintype I] [Fintype K]
    (f : (I → Bool) → Bool) (x : I → Bool) (W : K → Finset I)
    (pack : Fits f x W) :
    4 * Fintype.card K ≤ Fintype.card K * sensitivity f + 3 * sensitivity f := by
  classical
  let p (n : ℕ) := ∃ y (V : K → Finset I), Fits f y V ∧ (∑ k, (V k).card) = n
  have ex : ∃ n, p n := ⟨_, x, W, pack, rfl⟩
  obtain ⟨y, V, fits, small⟩ := Nat.find_spec ex
  have floor : Floor K f (∑ k, (V k).card) := by
    intro z Z hZ
    rw [small]
    exact Nat.find_min' ex ⟨z, Z, hZ, rfl⟩
  let H := Finset.univ.biUnion V
  let S := Finset.univ.filter fun i => f (flip y {i}) ≠ f y
  let U := H \ S
  have capS : S.card ≤ sensitivity f :=
    Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ y)
  have covered (i : I) (hi : i ∈ U) : ∃ k, i ∈ V k := by
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hi).1
    exact ⟨k, hk⟩
  have neutral (i : I) (hi : i ∈ U) : f (flip y {i}) = f y := by
    by_contra hn
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
  have budget := ledger f y V fits floor U covered neutral
  have unionCard (Z : K → Finset I) (sep : Pairwise fun j k => Disjoint (Z j) (Z k)) :
      (Finset.univ.biUnion Z).card = ∑ k, (Z k).card := by
    apply Finset.card_biUnion
    intro a _ b _ hab
    exact sep hab
  have sizeH : H.card = ∑ k, (V k).card := unionCard _ fits.1
  have cover : H ⊆ U ∪ S := by
    intro i hi
    by_cases h : i ∈ S
    · exact Finset.mem_union.mpr (Or.inr h)
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hi, h⟩))
  have splitH := (Finset.card_le_card cover).trans (Finset.card_union_le U S)
  let T (k : K) := V k ∩ S
  have sepT : Pairwise fun j k => Disjoint (T j) (T k) := by
    intro j k hjk
    apply Finset.disjoint_left.mpr
    intro i hj hk
    exact Finset.disjoint_left.mp (fits.1 hjk) (Finset.mem_inter.mp hj).1
      (Finset.mem_inter.mp hk).1
  have subT : Finset.univ.biUnion T ⊆ S := by
    intro i hi
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hi
    exact (Finset.mem_inter.mp hk).2
  have costT := Finset.card_le_card subT
  rw [unionCard T sepT] at costT
  have two (k : K) : 2 ≤ (V k).card + (T k).card := by
    have pos := Finset.card_pos.mpr (block_nonempty (fits.2 k))
    by_cases big : 2 ≤ (V k).card
    · omega
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (show (V k).card = 1 by omega)
    have hit : f (flip y {j}) ≠ f y := by simpa only [hj] using fits.2 k
    have mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hit⟩
    have nonempty : (T k).Nonempty :=
      ⟨j, Finset.mem_inter.mpr ⟨by simp [hj], mem⟩⟩
    have := Finset.card_pos.mpr nonempty
    omega
  have lower : Fintype.card K * 2 ≤ (∑ k, (V k).card) + ∑ k, (T k).card := by
    simpa [Finset.sum_add_distrib] using
      Finset.sum_le_sum (s := (Finset.univ : Finset K)) (fun k _ => two k)
  omega

theorem marked_slice_caps {I K : Type} [Fintype I] [Fintype K]
    (f : (I → Bool) → Bool) (x : I → Bool) (W : K → Finset I)
    (pack : Fits f x W) (s : ℕ) (cap : sensitivity f ≤ s) (small : s ≤ 2) :
    Fintype.card K ≤ if s = 2 then 3 else s := by
  have h := slice_packing_bound f x W pack
  have le := Nat.mul_le_mul_left (Fintype.card K) cap
  interval_cases s <;> simp_all <;> omega

end ChartLedger
```
