```lean
namespace HallBlockDescent

variable {V I : Type}

noncomputable def piece (p : V → I) (j : I) (S : Finset V) : Finset V := by
  classical
  exact S.filter fun a => p a = j

private theorem mem_piece {p : V → I} {j : I} {S : Finset V} {a : V} :
    a ∈ piece p j S ↔ a ∈ S ∧ p a = j := by
  classical
  simp [piece]

noncomputable def targets [Fintype V] (r : V → V → Prop) (p : V → I)
    (j : I) (S : Finset V) : Finset V := by
  classical
  exact (piece p j Finset.univ).filter fun b => ∃ a ∈ S, r a b

private theorem sum_pieces [Fintype I] (p : V → I) (w : V → ℕ) (S : Finset V) :
    (∑ j, (piece p j S).sum w) = S.sum w := by
  classical
  simp only [piece, Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => by simp

attribute [local instance] Classical.propDecidable

private theorem choose_level [Fintype I] (f b m : I → ℕ)
    (h : (∑ j, b j * m j) < 2 * ∑ j, f j * m j) :
    ∃ t : ℕ, (∑ j, if t < b j then m j else 0) <
      2 * ∑ j, if t < f j then m j else 0 := by
  classical
  let L := ∑ j, (f j + b j)
  have bound (j : I) : f j + b j ≤ L :=
    Finset.single_le_sum (s := Finset.univ) (f := fun i => f i + b i)
      (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
  have count (n a : ℕ) (hn : n ≤ L) :
      (∑ t ∈ Finset.range L, if t < n then a else 0) = n * a := by
    have he : (Finset.range L).filter (fun t => t < n) = Finset.range n := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [← Finset.sum_filter, he]
    simp [nsmul_eq_mul]
  have integral (g : I → ℕ) (hg : ∀ j, g j ≤ L) :
      (∑ t ∈ Finset.range L, ∑ j, if t < g j then m j else 0) =
        ∑ j, g j * m j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => count _ _ (hg j)
  by_contra! hn
  have hh := Finset.sum_le_sum (s := Finset.range L) (fun t _ => hn t)
  rw [← Finset.mul_sum, integral f (fun j => by have := bound j; omega),
    integral b (fun j => by have := bound j; omega)] at hh
  omega

/-- Suppose the blocks have an oriented skeleton, and along each skeleton arc
every subset of the source reaches at least its own fraction of the target
(measured with `w`). If every subgraph of the skeleton has a good vertex for
the block masses, then some entire block consists of good vertices.
Neither transitivity of a group action nor equal block sizes is required. -/
theorem whole_good_block [Fintype V] [Fintype I]
    (r : V → V → Prop) (p : V → I) (E : I → I → Prop) (hE : IsOriented E)
    (edge : ∀ {a b}, r a b → E (p a) (p b))
    (w : V → ℕ) (m : I → ℕ)
    (hmass : ∀ j, m j = (piece p j Finset.univ).sum w)
    (hpos : ∀ j, 0 < m j)
    (expand : ∀ k j, E k j → ∀ S : Finset V, (∀ a ∈ S, p a = k) →
      S.sum w * m j ≤ (targets r p j S).sum w * m k)
    (good : ∀ s : I → I → Prop, (∀ i j, s i j → E i j) →
      ∃ i, (firstNeighbors s i).sum m ≤ (secondNeighbors s i).sum m) :
    ∃ i, ∀ v, p v = i →
      (firstNeighbors r v).sum w ≤ (secondNeighbors r v).sum w := by
  classical
  by_contra! bad
  choose v hv hbad using bad
  let F (i : I) := firstNeighbors r (v i)
  let T (i : I) := secondNeighbors r (v i)
  let U (i : I) := F i ∪ T i
  have hf {i : I} {a : V} : a ∈ F i ↔ r (v i) a := by
    simp [F, firstNeighbors]
  have ht {i : I} {a : V} : a ∈ T i ↔
      a ≠ v i ∧ ¬ r (v i) a ∧ ∃ b, r (v i) b ∧ r b a := by
    simp [T, secondNeighbors]
  have disj (i : I) : Disjoint (F i) (T i) :=
    Finset.disjoint_left.mpr fun _ h h' => (ht.mp h').2.1 (hf.mp h)
  let c (j : I) := ∏ k ∈ (Finset.univ : Finset I).erase j, m k
  let d := ∏ j, m j
  have hc (j : I) : c j * m j = d :=
    Finset.prod_erase_mul Finset.univ m (Finset.mem_univ j)
  have hd : 0 < d := Finset.prod_pos fun j _ => hpos j
  let A (i j : I) := (piece p j (F i)).sum w * c j
  let B (i j : I) := (piece p j (U i)).sum w * c j
  have total (S : Finset V) :
      (∑ j, ((piece p j S).sum w * c j) * m j) = S.sum w * d := by
    simp_rw [mul_assoc, hc]
    rw [← Finset.sum_mul, sum_pieces]
  have gap (i : I) : (∑ j, B i j * m j) < 2 * ∑ j, A i j * m j := by
    have hg : (T i).sum w < (F i).sum w := hbad i
    have hu : (U i).sum w < 2 * (F i).sum w := by
      change ((F i) ∪ (T i)).sum w < _
      rw [Finset.sum_union (disj i)]
      omega
    calc
      _ = (U i).sum w * d := total (U i)
      _ < (2 * (F i).sum w) * d := mul_lt_mul_of_pos_right hu hd
      _ = 2 * ((F i).sum w * d) := mul_assoc .. 
      _ = _ := congrArg (fun n : ℕ => 2 * n) (total (F i)).symm
  have direct (i j : I) : A i j ≤ B i j := by
    apply Nat.mul_le_mul_right
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
    intro a ha
    obtain ⟨haF, haj⟩ := mem_piece.mp ha
    exact mem_piece.mpr ⟨Finset.mem_union_left _ haF, haj⟩
  have path (i k j : I) (hkj : E k j) : A i k ≤ B i j := by
    let S := piece p k (F i)
    have sub : targets r p j S ⊆ piece p j (U i) := by
      intro z hz
      obtain ⟨hzj, a, ha, haz⟩ := Finset.mem_filter.mp hz
      have hva := hf.mp (mem_piece.mp ha).1
      refine mem_piece.mpr ⟨?_, (mem_piece.mp hzj).2⟩
      by_cases h : r (v i) z
      · exact Finset.mem_union_left _ (hf.mpr h)
      · have hn : z ≠ v i := by
          intro he
          exact hE.asymmetric (edge hva) (edge (he ▸ haz))
        exact Finset.mem_union_right _ (ht.mpr ⟨hn, h, a, hva, haz⟩)
    have hh := expand k j hkj S (fun a ha => (mem_piece.mp ha).2)
    have hle : (targets r p j S).sum w ≤ (piece p j (U i)).sum w :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
    have he := hh.trans (Nat.mul_le_mul_right (m k) hle)
    have scaled : A i k * d ≤ B i j * d := calc
      _ = (S.sum w * m j) * (c k * c j) := by
        change (S.sum w * c k) * d = _
        rw [← hc j]
        ring
      _ ≤ _ := Nat.mul_le_mul_right (c k * c j) he
      _ = B i j * d := by
        change _ = ((piece p j (U i)).sum w * c j) * d
        rw [← hc k]
        ring
    by_contra! hn
    exact (not_lt_of_ge scaled) (mul_lt_mul_of_pos_right hn hd)
  choose level hlevel using fun i => choose_level (A i) (B i) m (gap i)
  let s (i j : I) := level i < A i j
  have supp (i j : I) (h : s i j) : E i j := by
    by_contra hn
    have empty : piece p j (F i) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨haF, haj⟩ := mem_piece.mp ha
      exact hn (by simpa only [hv i, haj] using edge (hf.mp haF))
    change level i < (piece p j (F i)).sum w * c j at h
    simpa [empty] using h
  obtain ⟨i, hi⟩ := good s supp
  let H := Finset.univ.filter fun j => level i < B i j
  have sub : firstNeighbors s i ∪ secondNeighbors s i ⊆ H := by
    intro j hj
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.mp hj with h | h
    · have h' : s i j := by simpa [firstNeighbors] using h
      exact lt_of_lt_of_le h' (direct i j)
    · obtain ⟨_, _, k, hik, hkj⟩ :=
        (show j ≠ i ∧ ¬ s i j ∧ ∃ k, s i k ∧ s k j by
          simpa [secondNeighbors] using h)
      exact lt_of_lt_of_le hik (path i k j (supp k j hkj))
  have hs : Disjoint (firstNeighbors s i) (secondNeighbors s i) := by
    apply Finset.disjoint_left.mpr
    intro j h h'
    have h₁ : s i j := by simpa [firstNeighbors] using h
    exact (show ¬ s i j from (by
      simpa only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] using h' :
        j ≠ i ∧ ¬ s i j ∧ ∃ k, s i k ∧ s k j).2.1) h₁
  have hle : (firstNeighbors s i ∪ secondNeighbors s i).sum m ≤ H.sum m :=
    Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_union hs] at hle
  have hlt : H.sum m < 2 * (firstNeighbors s i).sum m := by
    simpa only [H, firstNeighbors, s, Finset.sum_filter] using hlevel i
  omega

end HallBlockDescent
```
