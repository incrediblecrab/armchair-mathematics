```lean
namespace ChartLedger

open _root_.Problem.Problem.N60Loss
open _root_.Problem.Problem.N60Repair

private theorem flip_empty {I : Type} (x : I → Bool) : flip x ∅ = x := by
  funext k
  simp [flip]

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
    have nonempty : (W k).Nonempty := by
      by_contra! h
      have := pack.2 k
      simp [h, flip_empty] at this
    apply endpoint_capacity f x (W k) (col k) nonempty (pack.2 k)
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
  omega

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

theorem exterior_bound (b N a E : ℕ)
    (ledgerBound : N + (N-a) + E ≤ b*2)
    (size : N+a = 2*b) (singles : a ≤ 2) : b ≤ 3 := by omega

end ChartLedger
```
