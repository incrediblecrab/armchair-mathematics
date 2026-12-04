```lean
def triSrc {S : Type*} {n : ℕ} (a : S) (p : Fin n → S) (i : Fin n) : S :=
  (Fin.cons a p : Fin (n + 1) → S) i.castSucc

def triChanges {S : Type*} [DecidableEq S] {n : ℕ} (a : S) (p : Fin n → S) :
    Finset (Fin n × S) :=
  (Finset.univ.filter (fun i => p i ≠ triSrc a p i)).image (fun i => (i, p i))

theorem tri_mem_changes {S : Type*} [DecidableEq S] {n : ℕ}
    (a : S) (p : Fin n → S) (i : Fin n) (s : S) :
    (i, s) ∈ triChanges a p ↔ p i ≠ triSrc a p i ∧ p i = s := by
  classical
  constructor
  · intro hm
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hm
    have hji : j = i := congrArg Prod.fst he
    subst j
    exact ⟨(Finset.mem_filter.mp hj).2, congrArg Prod.snd he⟩
  · rintro ⟨hn, rfl⟩
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩, rfl⟩

theorem tri_changes_injective {S : Type*} [DecidableEq S] {n : ℕ} (a : S) :
    Function.Injective (triChanges (n := n) a) := by
  intro p q h
  have H (k : Fin (n + 1)) : (Fin.cons a p) k = (Fin.cons a q) k := by
    induction k using Fin.induction with
    | zero => simp
    | succ i ih =>
      change triSrc a p i = triSrc a q i at ih
      simp only [Fin.cons_succ]
      by_cases hp : p i = triSrc a p i
      · by_cases hq : q i = triSrc a q i
        · exact hp.trans (ih.trans hq.symm)
        · have hm := (tri_mem_changes a q i (q i)).mpr ⟨hq, rfl⟩
          rw [← h] at hm
          exact ((tri_mem_changes a p i (q i)).mp hm).2
      · have hm := (tri_mem_changes a p i (p i)).mpr ⟨hp, rfl⟩
        rw [h] at hm
        exact ((tri_mem_changes a q i (p i)).mp hm).2.symm
  funext i
  simpa only [Fin.cons_succ] using H i.succ

theorem tri_encode_small {α : Type*} (u : Finset α) {K : ℕ} (h : u.card ≤ K) :
    ∃ g : Fin K → Option α, ∀ x, x ∈ u ↔ ∃ i, g i = some x := by
  classical
  let E := Fintype.equivFin ↥u
  have hu : Fintype.card ↥u ≤ K := by simpa using h
  let g (i : Fin K) : Option α :=
    if hi : i.val < Fintype.card ↥u then some ((E.symm ⟨i.val, hi⟩ : ↥u) : α) else none
  refine ⟨g, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    let z := E ⟨x, hx⟩
    refine ⟨⟨z.val, z.isLt.trans_le hu⟩, ?_⟩
    dsimp only [g]
    rw [dif_pos z.isLt]
    change some ((E.symm (E ⟨x, hx⟩) : ↥u) : α) = some x
    rw [E.symm_apply_apply]
  · rintro ⟨i, hi⟩
    dsimp only [g] at hi
    split at hi
    · rename_i hlt
      exact (Option.some.inj hi) ▸ (E.symm ⟨i.val, hlt⟩).property
    · contradiction

open Classical in
theorem tri_small_graph_count {P α : Type*} [Fintype P] [Fintype α]
    (G : P → Finset α) (hinj : Function.Injective G) (K : ℕ) :
    (Finset.univ.filter (fun p => (G p).card ≤ K)).card ≤ (Fintype.card α + 1) ^ K := by
  classical
  let U := Finset.univ.filter (fun p => (G p).card ≤ K)
  have get (p : ↥U) := tri_encode_small (G p.val) ((Finset.mem_filter.mp p.property).2)
  let C (p : ↥U) : Fin K → Option α := (get p).choose
  have hc : Function.Injective C := by
    intro x y h
    apply Subtype.ext
    apply hinj
    ext z
    rw [(get x).choose_spec z, (get y).choose_spec z]
    change (∃ i, C x i = some z) ↔ ∃ i, C y i = some z
    rw [h]
  simpa [U] using Fintype.card_le_of_injective C hc

theorem tri_few_paths_card {S : Type*} [Fintype S] [DecidableEq S] {r : ℕ} (a : S) (K : ℕ) :
    (Finset.univ.filter (fun p : Fin r → S => (triChanges a p).card ≤ K)).card ≤
      (r * Fintype.card S + 1) ^ K := by
  simpa using tri_small_graph_count (triChanges (n := r) a) (tri_changes_injective a) K

#check Matrix.det_eq_zero_of_row_eq_zero
#check Matrix.det_eq_zero_of_column_eq_zero
#check Finset.sum_subset
#check Finset.sum_filter
#check Finset.filter_subset
```
