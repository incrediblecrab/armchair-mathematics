```lean
namespace ThresholdPeeling

variable {I : Type} [Fintype I] [DecidableEq I]

def targets (d : I → I → ℕ) (i : I) (k : ℕ) : Finset I :=
  Finset.univ.filter fun j => k < d i j

def visibleSeconds (d : I → I → ℕ) (E : Finset (I × I)) (i : I) (k : ℕ) :
    Finset I :=
  Finset.univ.filter fun b =>
    b ≠ i ∧ ¬ k < d i b ∧ ∃ j, k < d i j ∧ (j, b) ∈ E

def Fits (d : I → I → ℕ) (w : I → ℕ) (E : Finset (I × I)) (i : I) (k : ℕ) :
    Prop :=
  ¬ k < d i i ∧ (∀ j, k < d i j → (j, i) ∉ E) ∧
    (visibleSeconds d E i k).sum w < (targets d i k).sum w

instance (d : I → I → ℕ) (w : I → ℕ) (E : Finset (I × I)) (i : I) (k : ℕ) :
    Decidable (Fits d w E i k) := by
  unfold Fits
  infer_instance

def forceRows (d : I → I → ℕ) (w cap : I → ℕ) (E : Finset (I × I)) :
    Finset (I × I) :=
  Finset.univ.filter fun e : I × I =>
    (Finset.range (cap e.1 + 1)).filter (Fits d w E e.1) ⊆ Finset.range (d e.1 e.2)

private theorem mem_force {d : I → I → ℕ} {w cap : I → ℕ}
    {E : Finset (I × I)} {i j : I} :
    (i, j) ∈ forceRows d w cap E ↔
      ∀ k ∈ Finset.range (cap i + 1), Fits d w E i k → k < d i j := by
  rw [forceRows, Finset.mem_filter]
  constructor
  · rintro ⟨_, h⟩ k hk ok
    exact Finset.mem_range.mp (h (Finset.mem_filter.mpr ⟨hk, ok⟩))
  · intro h
    refine ⟨Finset.mem_univ _, ?_⟩
    intro k hk
    obtain ⟨hr, ok⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_range.mpr (h k hr ok)

private theorem fits_anti {d : I → I → ℕ} {w : I → ℕ} {E F : Finset (I × I)}
    {i : I} {k : ℕ} (h : E ⊆ F) (ok : Fits d w F i k) : Fits d w E i k := by
  obtain ⟨hl, hr, hg⟩ := ok
  refine ⟨hl, fun j hj hb => hr j hj (h hb), lt_of_le_of_lt ?_ hg⟩
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
  intro b hb
  simp only [visibleSeconds, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
  obtain ⟨hne, hn, j, hj, hjb⟩ := hb
  exact ⟨hne, hn, j, hj, h hjb⟩

private theorem force_mono (d : I → I → ℕ) (w cap : I → ℕ) :
    Monotone (forceRows d w cap) := by
  intro E F h
  rintro ⟨i, j⟩ hij
  exact mem_force.mpr fun k hk ok => (mem_force.mp hij) k hk (fits_anti h ok)

def rounds {K : Type} (f : Finset K → Finset K) : ℕ → Finset K
  | 0 => ∅
  | n + 1 => f (rounds f n)

private theorem rounds_stable {K : Type} [Fintype K] (f : Finset K → Finset K)
    (hf : Monotone f) : f (rounds f (Fintype.card K)) = rounds f (Fintype.card K) := by
  have inc (n : ℕ) : rounds f n ≤ f (rounds f n) := by
    induction n with
    | zero => exact Finset.empty_subset _
    | succ n ih => exact hf ih
  have grow (n : ℕ) (hn : f (rounds f n) ≠ rounds f n) :
      (rounds f n).card < (f (rounds f n)).card :=
    Finset.card_lt_card (lt_of_le_of_ne (inc n) hn.symm)
  have bound (n : ℕ) : f (rounds f n) = rounds f n ∨ n ≤ (rounds f n).card := by
    induction n with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ n ih =>
      by_cases he : f (rounds f n) = rounds f n
      · exact Or.inl (congrArg f he)
      · exact Or.inr (Nat.succ_le_of_lt ((ih.resolve_left he).trans_lt (grow n he)))
  by_contra hn
  have h := ((bound (Fintype.card K)).resolve_left hn).trans_lt (grow _ hn)
  exact (not_lt_of_ge (Finset.card_le_univ _)) h

def core (d : I → I → ℕ) (w cap : I → ℕ) : Finset (I × I) :=
  rounds (forceRows d w cap) (Fintype.card (I × I))

private theorem exact_rows (d : I → I → ℕ) (E : Finset (I × I)) (t : I → ℕ)
    (he : ∀ a b, (a, b) ∈ E ↔ t a < d a b) (i : I) :
    visibleSeconds d E i (t i) = secondNeighbors (fun a b => t a < d a b) i ∧
    targets d i (t i) = firstNeighbors (fun a b => t a < d a b) i := by
  classical
  constructor <;> ext b <;> simp [visibleSeconds, secondNeighbors, targets, firstNeighbors, he]

/-- Row thresholds giving an oriented graph with a strict weighted gap at every
vertex exist exactly when the forced edges contain no loop after `card (I × I)` rounds. -/
theorem strict_threshold_iff_loopless_core (d : I → I → ℕ) (w cap : I → ℕ) :
    (∃ t : I → ℕ, (∀ i, t i ≤ cap i) ∧
      IsOriented (fun a b => t a < d a b) ∧
      ∀ i, (secondNeighbors (fun a b => t a < d a b) i).sum w <
        (firstNeighbors (fun a b => t a < d a b) i).sum w) ↔
    ∀ i, (i, i) ∉ core d w cap := by
  classical
  let F := core d w cap
  have fixed : forceRows d w cap F = F :=
    rounds_stable _ (force_mono d w cap)
  have forced (i j : I) : (i, j) ∈ F ↔
      ∀ k ∈ Finset.range (cap i + 1), Fits d w F i k → k < d i j := by
    calc
      (i, j) ∈ F ↔ (i, j) ∈ forceRows d w cap F := by rw [fixed]
      _ ↔ _ := mem_force
  constructor
  · rintro ⟨t, hc, ho, hg⟩
    let E := Finset.univ.filter (fun e : I × I => t e.1 < d e.1 e.2)
    have he (i j : I) : (i, j) ∈ E ↔ t i < d i j := by simp [E]
    have ok (i : I) : Fits d w E i (t i) := by
      obtain ⟨h₂, h₁⟩ := exact_rows d E t he i
      exact ⟨ho.loopless i, fun j hj hb => ho.asymmetric hj ((he j i).mp hb),
        by rw [h₂, h₁]; exact hg i⟩
    have closed : forceRows d w cap E ⊆ E := by
      rintro ⟨i, j⟩ hij
      exact (he i j).mpr ((mem_force.mp hij) (t i)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (hc i))) (ok i))
    have sub (n : ℕ) : rounds (forceRows d w cap) n ⊆ E := by
      induction n with
      | zero => exact Finset.empty_subset _
      | succ n ih =>
        intro e h
        exact closed ((force_mono d w cap ih) h)
    intro i hii
    exact ho.loopless i ((he i i).mp (sub (Fintype.card (I × I)) hii))
  · intro hn
    let K (i : I) := (Finset.range (cap i + 1)).filter (Fits d w F i)
    have hne (i : I) : (K i).Nonempty := by
      by_contra hempty
      apply hn i
      apply (forced i i).mpr
      intro k hk ok
      exact (hempty ⟨k, Finset.mem_filter.mpr ⟨hk, ok⟩⟩).elim
    let t (i : I) := (K i).max' (hne i)
    have ht (i : I) : t i ∈ Finset.range (cap i + 1) ∧ Fits d w F i (t i) :=
      Finset.mem_filter.mp (show t i ∈ K i from Finset.max'_mem _ _)
    have he (i j : I) : (i, j) ∈ F ↔ t i < d i j := by
      constructor
      · intro h
        exact ((forced i j).mp h) (t i) (ht i).1 (ht i).2
      · intro h
        apply (forced i j).mpr
        intro k hk ok
        have hle : k ≤ t i := Finset.le_max' (K i) k (Finset.mem_filter.mpr ⟨hk, ok⟩)
        exact hle.trans_lt h
    refine ⟨t, fun i => Nat.le_of_lt_succ (Finset.mem_range.mp (ht i).1),
      ⟨fun i => (ht i).2.1, fun {i j} hij hji =>
        (ht i).2.2.1 j hij ((he j i).mpr hji)⟩, ?_⟩
    intro i
    obtain ⟨h₂, h₁⟩ := exact_rows d F t he i
    simpa only [← h₂, ← h₁] using (ht i).2.2.2

end ThresholdPeeling
```
