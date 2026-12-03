```lean
open scoped BigOperators

/-- A deficient exposed link forces many exceptional triangles, at every
degree threshold. With no low-low triangles, taking `j = 0` gives an
independent set of size at least `A.card / (K + 1)`. The blockers `B`
need not survive the exposure or the thinning. -/
theorem blocker_link_degree_tail {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 4)
    (x : V) (A B : Finset V)
    (hA : ∀ u ∈ A, G.Adj x u) (hB : ∀ b ∈ B, G.Adj x b)
    (t K : ℕ) (ht : 0 < t) (hsize : B.card ≤ K * t) :
    let L := A.filter (fun u => (B.filter (G.Adj u)).card < t)
    ∃ S ⊆ A, (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) ∧
      ∀ j : ℕ, A.card ≤ (K + j + 1) * S.card +
        (L.filter (fun u => j < (L.filter (G.Adj u)).card)).card := by
  classical
  let L := A.filter (fun u => (B.filter (G.Adj u)).card < t)
  let H := A \ L
  let Ind (S : Finset V) := ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v
  have maxSet (W : Finset V) :
      ∃ S ⊆ W, Ind S ∧ ∀ R ⊆ W, Ind R → R.card ≤ S.card := by
    let F := W.powerset.filter Ind
    have he : ∅ ∈ F := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp [Ind]⟩
    obtain ⟨M, hm, hM⟩ := F.exists_max_image (fun R => R.card) ⟨_, he⟩
    obtain ⟨hMW, hi⟩ := Finset.mem_filter.mp hm
    exact ⟨M, Finset.mem_powerset.mp hMW, hi, fun R hRW hI =>
      hM R (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hRW, hI⟩)⟩
  obtain ⟨S, hSA, hSI, hSmax⟩ := maxSet A
  have edge_ne {u v : V} (e : G.Adj u v) : u ≠ v := by
    rintro rfl
    simpa using e
  have common (b : V) (hb : b ∈ B) (u : V) (hu : u ∈ A) (hub : G.Adj u b)
      (v : V) (hv : v ∈ A) (hvb : G.Adj v b) : ¬ G.Adj u v := by
    intro huv
    have hxb := hB b hb
    have hxu := hA u hu
    have hxv := hA v hv
    apply hG ({x, b, u, v} : Finset V)
    constructor
    · intro i hi j hj hij
      change i ∈ ({x, b, u, v} : Finset V) at hi
      change j ∈ ({x, b, u, v} : Finset V) at hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl | rfl | rfl <;>
        rcases hj with rfl | rfl | rfl | rfl <;>
        first | exact (hij rfl).elim | assumption | exact G.symm (by assumption)
    · have h₁ : x ∉ ({b, u, v} : Finset V) := by
        simp [edge_ne hxb, edge_ne hxu, edge_ne hxv]
      have h₂ : b ∉ ({u, v} : Finset V) := by
        simp [edge_ne hub.symm, edge_ne hvb.symm]
      have h₃ : u ∉ ({v} : Finset V) := by simp [edge_ne huv]
      simp [h₁, h₂, h₃, edge_ne huv]
  have hLA : L ⊆ A := Finset.filter_subset _ _
  have hHigh : H.card ≤ K * S.card := by
    have count : H.card * t ≤ (K * S.card) * t := calc
      _ = ∑ _u ∈ H, t := by simp
      _ ≤ ∑ u ∈ H, (B.filter (G.Adj u)).card := by
        apply Finset.sum_le_sum
        intro u hu
        obtain ⟨ha, hn⟩ := Finset.mem_sdiff.mp hu
        exact le_of_not_gt fun hlt => hn (Finset.mem_filter.mpr ⟨ha, hlt⟩)
      _ = ∑ u ∈ H, ∑ b ∈ B, (if G.Adj u b then 1 else 0 : ℕ) := by
        simp [Finset.sum_boole]
      _ = ∑ b ∈ B, ∑ u ∈ H, (if G.Adj u b then 1 else 0 : ℕ) := Finset.sum_comm
      _ = ∑ b ∈ B, (H.filter (fun u => G.Adj u b)).card := by
        simp [Finset.sum_boole]
      _ ≤ ∑ _b ∈ B, S.card := by
        apply Finset.sum_le_sum
        intro b hb
        apply hSmax
        · intro u hu
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).1
        · intro u hu v hv
          obtain ⟨huH, hub⟩ := Finset.mem_filter.mp hu
          obtain ⟨hvH, hvb⟩ := Finset.mem_filter.mp hv
          exact common b hb u (Finset.mem_sdiff.mp huH).1 hub
            v (Finset.mem_sdiff.mp hvH).1 hvb
      _ = B.card * S.card := by simp
      _ ≤ (K * t) * S.card := Nat.mul_le_mul_right _ hsize
      _ = _ := by ac_rfl
    by_contra! h
    exact (not_lt_of_ge count) (mul_lt_mul_of_pos_right h ht)
  refine ⟨S, hSA, hSI, ?_⟩
  intro j
  let R := L.filter (fun u => j < (L.filter (G.Adj u)).card)
  let W := L \ R
  have hRL : R ⊆ L := Finset.filter_subset _ _
  have hWL : W ⊆ L := fun _ h => (Finset.mem_sdiff.mp h).1
  obtain ⟨M, hMW, hMI, hMmax⟩ := maxSet W
  have hMS : M.card ≤ S.card := hSmax M (fun _ h => hLA (hWL (hMW h))) hMI
  let N (u : V) := insert u (L.filter (G.Adj u))
  have hcov : W ⊆ M.biUnion N := by
    intro v hv
    by_contra hn
    have hvm : v ∉ M := fun hm =>
      hn (Finset.mem_biUnion.mpr ⟨v, hm, Finset.mem_insert_self _ _⟩)
    have hna : ∀ u ∈ M, ¬ G.Adj u v := by
      intro u hu huv
      exact hn (Finset.mem_biUnion.mpr ⟨u, hu,
        Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hWL hv, huv⟩)⟩)
    have hi : Ind (insert v M) := by
      intro a ha b hb e
      rcases Finset.mem_insert.mp ha with rfl | ha <;>
        rcases Finset.mem_insert.mp hb with rfl | hb
      · simpa using e
      · exact hna b hb e.symm
      · exact hna a ha e
      · exact hMI a ha b hb e
    have hsub : insert v M ⊆ W := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hv
      · exact hMW ha
    have bound := hMmax _ hsub hi
    have hc : (insert v M).card = M.card + 1 := by simp [hvm]
    omega
  have hlow : W.card ≤ (j + 1) * S.card := calc
    _ ≤ (M.biUnion N).card := Finset.card_le_card hcov
    _ ≤ ∑ u ∈ M, (N u).card := by apply Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ M, (j + 1) := by
      apply Finset.sum_le_sum
      intro u hu
      obtain ⟨huL, huR⟩ := Finset.mem_sdiff.mp (hMW hu)
      have hd : (L.filter (G.Adj u)).card ≤ j :=
        le_of_not_gt fun h => huR (Finset.mem_filter.mpr ⟨huL, h⟩)
      have hn : u ∉ L.filter (G.Adj u) := by simp
      simpa [N, hn] using Nat.add_le_add_right hd 1
    _ = (j + 1) * M.card := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ hMS
  have hhcard : H.card = A.card - L.card := Finset.card_sdiff_of_subset hLA
  have hwcard : W.card = L.card - R.card := Finset.card_sdiff_of_subset hRL
  have := Finset.card_le_card hLA
  have := Finset.card_le_card hRL
  change A.card ≤ (K + j + 1) * S.card + R.card
  rw [show K + j + 1 = K + (j + 1) by omega, Nat.add_mul]
  omega
```
