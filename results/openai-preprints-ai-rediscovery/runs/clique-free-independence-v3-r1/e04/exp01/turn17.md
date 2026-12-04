```lean
namespace BookCap

def Ind {V : Type} (G : SimpleGraph V) (Q : Finset V) : Prop :=
  ∀ y ∈ Q, ∀ z ∈ Q, ¬ G.Adj y z

theorem private_ramsey {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (T : Finset V) (m : ℕ)
    (ht : ∀ y ∈ T, Ind G (T.filter (G.Adj y)))
    (hs : ∀ Q ⊆ T, Ind G Q → Q.card ≤ m) :
    T.card ≤ m * (m + 1) := by
  classical
  let L := T.powerset.filter (Ind G)
  have memL (Q : Finset V) : Q ∈ L ↔ Q ⊆ T ∧ Ind G Q := by simp [L]
  have h0 : (∅ : Finset V) ∈ L := (memL _).mpr ⟨Finset.empty_subset _, by simp [Ind]⟩
  obtain ⟨A,hA,hmax⟩ := Finset.exists_max_image L Finset.card ⟨∅,h0⟩
  obtain ⟨hAT,hAI⟩ := (memL _).mp hA
  let cover (y : V) := insert y (T.filter (G.Adj y))
  have hcov : T ⊆ A.biUnion cover := by
    intro z hz
    by_cases hza : z ∈ A
    · exact Finset.mem_biUnion.mpr ⟨z,hza,Finset.mem_insert_self _ _⟩
    by_contra hn
    have hna : ∀ y ∈ A, ¬ G.Adj y z := by
      intro y hy he
      exact hn (Finset.mem_biUnion.mpr ⟨y,hy,Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨hz,he⟩)⟩)
    have hzi : Ind G (insert z A) := by
      intro i hi j hj
      rcases Finset.mem_insert.mp hi with ei | hia <;>
        rcases Finset.mem_insert.mp hj with ej | hja
      · simp [ei,ej]
      · rw [ei]
        exact fun e => hna j hja e.symm
      · rw [ej]
        exact hna i hia
      · exact hAI i hia j hja
    have hh := hmax (insert z A) ((memL _).mpr
      ⟨Finset.insert_subset_iff.mpr ⟨hz,hAT⟩,hzi⟩)
    rw [Finset.card_insert_of_notMem hza] at hh
    omega
  calc
    _ ≤ (A.biUnion cover).card := Finset.card_le_card hcov
    _ ≤ ∑ y ∈ A, (cover y).card := Finset.card_biUnion_le
    _ ≤ ∑ _y ∈ A, (m+1) := by
      apply Finset.sum_le_sum
      intro y hy
      have hh := hs (T.filter (G.Adj y)) (Finset.filter_subset _ _) (ht y (hAT hy))
      exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right hh _)
    _ = A.card * (m+1) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (hs A hAT hAI)

theorem private_mass {A V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset A) (T : A → Finset V) (m D Z : ℕ)
    (ht : ∀ i ∈ S, ∀ y ∈ T i, Ind G ((T i).filter (G.Adj y)))
    (hD : ∀ i ∈ S, (T i).card ≤ D)
    (htail : ∀ F ⊆ S, (∀ i ∈ F, ∃ Q ⊆ T i, Ind G Q ∧ m < Q.card) →
      F.card * 2^(m+1) ≤ Z) :
    (∑ i ∈ S, (T i).card) * 2^(m+1) ≤
      S.card * (m*(m+1)) * 2^(m+1) + D * Z := by
  classical
  let bad (i : A) := m*(m+1) < (T i).card
  let F := S.filter bad
  have hb : F.card * 2^(m+1) ≤ Z := by
    apply htail F (Finset.filter_subset _ _)
    intro i hi
    obtain ⟨hiS,hbad⟩ := Finset.mem_filter.mp hi
    by_contra! h
    exact (Nat.not_lt_of_ge (private_ramsey G (T i) m (ht i hiS) h)) hbad
  have hsum : (∑ i ∈ S, (T i).card) ≤
      S.card * (m*(m+1)) + F.card * D := by
    calc
      _ ≤ ∑ i ∈ S, (m*(m+1) + if bad i then D else 0) := by
        apply Finset.sum_le_sum
        intro i hi
        by_cases h : bad i
        · rw [if_pos h]
          exact (hD i hi).trans (Nat.le_add_left _ _)
        · rw [if_neg h, add_zero]
          exact Nat.le_of_not_gt h
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        simp [F]
  calc
    _ ≤ (S.card * (m*(m+1)) + F.card * D) * 2^(m+1) := Nat.mul_le_mul_right _ hsum
    _ = S.card * (m*(m+1)) * 2^(m+1) + D * (F.card * 2^(m+1)) := by ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ hb) _

theorem link_charge {A V : Type} [DecidableEq V] (N : Finset V) (S : Finset A)
    (T : A → Finset V) (mult : V → ℕ) (D : ℕ)
    (hm : ∀ y ∈ N, mult y ≤ D) (hs : ∀ i ∈ S, T i ⊆ N) :
    ∑ y ∈ N, mult y * (S.filter (fun i => y ∈ T i)).card ≤
      D * ∑ i ∈ S, (T i).card := by
  classical
  calc
    _ ≤ ∑ y ∈ N, D * (S.filter (fun i => y ∈ T i)).card :=
      Finset.sum_le_sum fun y hy => Nat.mul_le_mul_right _ (hm y hy)
    _ = D * ∑ y ∈ N, ∑ i ∈ S, (if y ∈ T i then 1 else 0 : ℕ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [← Finset.sum_filter]
      simp
    _ = D * ∑ i ∈ S, (T i).card := by
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      have he : N.filter (fun y => y ∈ T i) = T i := by
        ext y
        simp only [Finset.mem_filter]
        exact ⟨And.right, fun h => ⟨hs i hi h, h⟩⟩
      rw [← Finset.sum_filter, he]
      simp

end BookCap
```
