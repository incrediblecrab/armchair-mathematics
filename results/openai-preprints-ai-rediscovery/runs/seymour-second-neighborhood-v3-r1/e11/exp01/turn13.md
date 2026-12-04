```lean
namespace PairRepairMerge

open _root_.Problem.Problem
open _root_.Problem.Problem.InsertionRefit
attribute [local instance] Classical.propDecidable

variable {V : Type}

def merge (r : Option V → Option V → Prop) (s i j : V) : Prop :=
  r (some i) (some j) ∨ r (some i) none ∧ j = s

def hits (r : Option V → Option V → Prop) (s i : V) : Prop :=
  r (some i) none ∨ r (some i) (some s)

theorem oriented {r : Option V → Option V → Prop} (hr : IsOriented r) {s : V}
    (hs : ¬ r (some s) none)
    (hc : ¬ ∃ k, r (some s) (some k) ∧ r (some k) none) :
    IsOriented (merge r s) := by
  constructor
  · intro i
    rintro (h | ⟨h, rfl⟩)
    · exact hr.loopless _ h
    · exact hs h
  · intro i j
    rintro (h | ⟨h, rfl⟩) (k | ⟨k, rfl⟩)
    · exact hr.asymmetric h k
    · exact hc ⟨_, h, k⟩
    · exact hc ⟨_, k, h⟩
    · exact hs k

theorem reach_other {r : Option V → Option V → Prop} {s i j : V} (hj : j ≠ s)
    (h : reached (merge r s) i j) :
    reached r (some i) (some j) ∨ r (some i) none ∧ r (some s) (some j) := by
  rcases h with (h | ⟨_, he⟩) | ⟨k, hik, hkj⟩
  · exact Or.inl (Or.inl h)
  · exact (hj he).elim
  · rcases hkj with hkj | ⟨_, he⟩
    · rcases hik with hik | ⟨hid, rfl⟩
      · exact Or.inl (Or.inr ⟨some k, hik, hkj⟩)
      · exact Or.inr ⟨hid, hkj⟩
    · exact (hj he).elim

theorem reach_head {r : Option V → Option V → Prop} {s i : V}
    (hs : ¬ r (some s) none) (hr : IsOriented r)
    (h : reached (merge r s) i s) :
    reached r (some i) none ∨ reached r (some i) (some s) := by
  rcases h with (h | ⟨h, _⟩) | ⟨k, hik, hks⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inl (Or.inl h)
  · rcases hik with hik | ⟨_, rfl⟩
    · rcases hks with hks | ⟨hkd, _⟩
      · exact Or.inr (Or.inr ⟨some k, hik, hks⟩)
      · exact Or.inl (Or.inr ⟨some k, hik, hkd⟩)
    · rcases hks with hloop | ⟨hsd, _⟩
      · exact (hr.loopless _ hloop).elim
      · exact (hs hsd).elim

noncomputable def flag (p : Prop) : ℚ := if p then 1 else 0
noncomputable def score {X : Type} (r : X → X → Prop) (i j : X) : ℚ :=
  2 * flag (r i j) - flag (reached r i j)

theorem score_eq_signed {X : Type} [Fintype X] {r : X → X → Prop}
    (hr : IsOriented r) (i j : X) : score r i j = (signedNeighbor r i j : ℚ) := by
  by_cases h : r i j
  · norm_num [score, flag, reached, signedNeighbor, firstNeighbors, secondNeighbors, h]
  · by_cases hp : ∃ k, r i k ∧ r k j
    · have hne : j ≠ i := by
        rintro rfl
        obtain ⟨k, hik, hki⟩ := hp
        exact hr.asymmetric hik hki
      simp [score, flag, reached, signedNeighbor, firstNeighbors, secondNeighbors, h, hp, hne]
    · simp [score, flag, reached, signedNeighbor, firstNeighbors, secondNeighbors, h, hp]

def novel (r : Option V → Option V → Prop) (s i j : V) : Prop :=
  r (some i) none ∧ r (some s) (some j) ∧ ¬ reached r (some i) (some j)

theorem other_bound (r : Option V → Option V → Prop) (s i j : V) (hj : j ≠ s) :
    score r (some i) (some j) - flag (novel r s i j) ≤ score (merge r s) i j := by
  have hedge : merge r s i j ↔ r (some i) (some j) := by simp [merge, hj]
  have hreach := @reach_other V r s i j hj
  unfold score
  by_cases ho : reached r (some i) (some j) <;>
      by_cases hn : reached (merge r s) i j <;>
      by_cases he : r (some i) (some j)
  all_goals first
    | solve
      | simp [flag, novel, ho, hn, hedge, he]
      | have hp := (hreach hn).resolve_left ho
        simp [flag, novel, hp.1, hp.2, ho, hn, hedge, he]
      | by_cases hv : novel r s i j <;> simp [flag, hv, ho, hn, hedge, he]

theorem head_inside {r : Option V → Option V → Prop} {s i : V} (h : hits r s i) :
    score (merge r s) i s = 1 := by
  have ha : merge r s i s := h.elim (fun h => Or.inr ⟨h, rfl⟩) Or.inl
  have hh : reached (merge r s) i s := Or.inl ha
  norm_num [score, flag, ha, hh]

theorem head_outside {r : Option V → Option V → Prop} {s i : V} (hi : ¬ hits r s i) :
    score (merge r s) i s = if reached (merge r s) i s then -1 else 0 := by
  have hn : ¬ merge r s i s := by
    rintro (h | ⟨h, _⟩)
    · exact hi (Or.inr h)
    · exact hi (Or.inl h)
  by_cases h : reached (merge r s) i s <;> simp [score, flag, hn, h]

variable [Fintype V] [DecidableEq V]

noncomputable def gap {X : Type} [Fintype X] (r : X → X → Prop) (w : X → ℚ)
    (i : X) : ℚ := ∑ j, score r i j * w j

noncomputable def endpoints (r : Option V → Option V → Prop) (s : V) (w : Option V → ℚ)
    (i : V) : ℚ := score r (some i) none * w none + score r (some i) (some s) * w (some s)

noncomputable def bill (r : Option V → Option V → Prop) (s : V) (w : Option V → ℚ)
    (i : V) : ℚ := ∑ j ∈ (Finset.univ : Finset V).erase s, flag (novel r s i j) * w (some j)

noncomputable def base (r : Option V → Option V → Prop) (s : V) (w : Option V → ℚ)
    (i : V) : ℚ := ∑ j ∈ (Finset.univ : Finset V).erase s, score (merge r s) i j * w (some j)

theorem base_bound (r : Option V → Option V → Prop) (s : V) (w : Option V → ℚ)
    (hw : ∀ a, 0 ≤ w a) (i : V) :
    gap r w (some i) ≤ base r s w i + endpoints r s w i + bill r s w i := by
  let f (j : V) := score r (some i) (some j) * w (some j)
  have he : f s + ∑ j ∈ (Finset.univ : Finset V).erase s, f j = ∑ j, f j :=
    Finset.add_sum_erase _ _ (Finset.mem_univ s)
  have hle : (∑ j ∈ (Finset.univ : Finset V).erase s, f j) ≤
      base r s w i + bill r s w i := by
    unfold base bill
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j hj
    have h := mul_le_mul_of_nonneg_right
      (other_bound r s i j (Finset.mem_erase.mp hj).1) (hw (some j))
    dsimp only [f]
    rw [sub_mul] at h
    linarith
  unfold gap
  rw [Fintype.sum_option]
  change score r (some i) none * w none + ∑ j, f j ≤ _
  rw [← he]
  change _ ≤ base r s w i + (score r (some i) none * w none + f s) + bill r s w i
  linarith

theorem exterior_price {r : Option V → Option V → Prop} {s i : V} (w : Option V → ℚ)
    (hw : ∀ a, 0 ≤ w a) (h : ¬ hits r s i) :
    bill r s w i = 0 ∧ endpoints r s w i ≤ 0 := by
  have hd : ¬ r (some i) none := fun hh => h (Or.inl hh)
  have hs : ¬ r (some i) (some s) := fun hh => h (Or.inr hh)
  constructor
  · simp [bill, novel, hd, flag]
  · by_cases a : reached r (some i) none <;> by_cases b : reached r (some i) (some s) <;>
      simp [endpoints, score, flag, hd, hs, a, b] <;> linarith [hw none, hw (some s)]

theorem gap_refit (r : Option V → Option V → Prop) (s : V) (w : Option V → ℚ)
    (t : ℚ) (i : V) :
    gap (merge r s) (fun j => if j = s then t else w (some j)) i =
      score (merge r s) i s * t + base r s w i := by
  let f (j : V) := score (merge r s) i j * (if j = s then t else w (some j))
  change (∑ j, f j) = _
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ s)]
  have he : f s = score (merge r s) i s * t := by simp [f]
  rw [he]
  apply congrArg (fun x : ℚ => score (merge r s) i s * t + x)
  exact Finset.sum_congr rfl fun j hj => by simp [f, (Finset.mem_erase.mp hj).1]

theorem refit_iff (r : Option V → Option V → Prop) (s : V) (w : Option V → ℚ)
    (hw : ∀ a, 0 ≤ w a) (hg : ∀ i : V, 0 < gap r w (some i)) :
    (∃ t : ℚ, 0 < t ∧ ∀ i, 0 < gap (merge r s) (fun j => if j = s then t else w (some j)) i) ↔
      ∀ i k, hits r s i → ¬ hits r s k → reached (merge r s) k s →
        -base r s w i < base r s w k := by
  constructor
  · rintro ⟨t, _, ht⟩ i k hi hk hreach
    have h₁ := ht i
    have h₂ := ht k
    rw [gap_refit, head_inside hi, one_mul] at h₁
    rw [gap_refit, head_outside hk, if_pos hreach, neg_one_mul] at h₂
    linarith
  · intro hsep
    have pos (k : V) (hk : ¬ hits r s k) : 0 < base r s w k := by
      obtain ⟨hb, hp⟩ := exterior_price w hw hk
      have hh := base_bound r s w hw k
      rw [hb] at hh
      linarith [hg k]
    let A := Finset.univ.filter (hits r s)
    let Ls := insert (0 : ℚ) (A.image fun i => -base r s w i)
    obtain ⟨L, hL, hmax⟩ := Finset.exists_max_image Ls id
      (show Ls.Nonempty from ⟨0, Finset.mem_insert_self ..⟩)
    have h0 : 0 ≤ L := hmax 0 (Finset.mem_insert_self ..)
    have hlow (i : V) (hi : hits r s i) : -base r s w i ≤ L :=
      hmax _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (by simpa [A] using hi)))
    let K := Finset.univ.filter fun k => ¬ hits r s k ∧ reached (merge r s) k s
    have high (k : V) (hk : k ∈ K) : L < base r s w k := by
      obtain ⟨hn, hr⟩ := (Finset.mem_filter.mp hk).2
      rcases Finset.mem_insert.mp hL with he | hm
      · rw [he]
        exact pos k hn
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
        exact hsep i k (Finset.mem_filter.mp hi).2 hn hr
    let Us := insert (L+1) (K.image (base r s w))
    obtain ⟨U, hU, hmin⟩ := Finset.exists_min_image Us id
      (show Us.Nonempty from ⟨L+1, Finset.mem_insert_self ..⟩)
    have hLU : L < U := by
      rcases Finset.mem_insert.mp hU with he | hm
      · linarith
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
        exact high k hk
    refine ⟨(L+U)/2, by linarith, fun i => ?_⟩
    rw [gap_refit]
    by_cases hi : hits r s i
    · rw [head_inside hi, one_mul]
      linarith [hlow i hi]
    · rw [head_outside hi]
      by_cases hh : reached (merge r s) i s
      · have hk : i ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hh⟩
        have hu : U ≤ base r s w i :=
          hmin _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hk))
        rw [if_pos hh, neg_one_mul]
        linarith
      · simpa [hh] using pos i hi

theorem failed_redirect_bill (r : Option V → Option V → Prop) (s : V) (w : Option V → ℚ)
    (hw : ∀ a, 0 ≤ w a) (hg : ∀ i : V, 0 < gap r w (some i))
    (fail : ¬ ∃ t : ℚ, 0 < t ∧ ∀ i,
      0 < gap (merge r s) (fun j => if j = s then t else w (some j)) i) :
    ∃ i k, hits r s i ∧ ¬ hits r s k ∧ reached (merge r s) k s ∧
      gap r w (some i) + gap r w (some k) ≤ endpoints r s w i + endpoints r s w k +
        bill r s w i := by
  classical
  by_contra! h
  apply fail
  apply (refit_iff r s w hw hg).mpr
  intro i k hi hk hr
  have hcost := h i k hi hk hr
  obtain ⟨hb, _⟩ := exterior_price w hw hk
  have h₁ := base_bound r s w hw i
  have h₂ := base_bound r s w hw k
  rw [hb] at h₂
  linarith

private theorem score_arc {X : Type} {r : X → X → Prop} {i j : X} (h : r i j) :
    score r i j = 1 := by
  have hr : reached r i j := Or.inl h
  norm_num [score, flag, h, hr]

private theorem score_miss {X : Type} {r : X → X → Prop} {i j : X} (h : ¬ r i j) :
    score r i j = if reached r i j then -1 else 0 := by
  by_cases hp : reached r i j <;> simp [score, flag, h, hp]

theorem head_bill_zero {r : Option V → Option V → Prop} {s i : V}
    (w : Option V → ℚ) (hi : r (some i) (some s)) : bill r s w i = 0 := by
  have hn (j : V) : ¬ novel r s i j := fun ⟨_, hsj, no⟩ => no (Or.inr ⟨some s, hi, hsj⟩)
  simp [bill, flag, hn]

/-- At unit gaps, when the tail is no heavier than the head, failures have
three possible causes: a bill exceeding the head weight by two, a common
predecessor paired with an asymmetric reach, or a head at least two heavier
than the tail paired with a row reaching only the tail. -/
theorem obstruction_types {r : Option V → Option V → Prop} (hr : IsOriented r)
    (s : V) (edge : r none (some s)) (w : Option V → ℚ)
    (hw : ∀ a, 0 ≤ w a) (light : w none ≤ w (some s))
    (unit : ∀ i : V, 1 ≤ gap r w (some i))
    (fail : ¬ ∃ t : ℚ, 0 < t ∧ ∀ i,
      0 < gap (merge r s) (fun j => if j = s then t else w (some j)) i) :
    ∃ i k, ¬ hits r s k ∧ reached (merge r s) k s ∧
      ((r (some i) none ∧ ¬ r (some i) (some s) ∧ w (some s) + 2 ≤ bill r s w i) ∨
       (r (some i) none ∧ r (some i) (some s) ∧
          ¬ (reached r (some k) none ∧ reached r (some k) (some s))) ∨
       (¬ r (some i) none ∧ r (some i) (some s) ∧ w none + 2 ≤ w (some s) ∧
          reached r (some k) none ∧ ¬ reached r (some k) (some s))) := by
  obtain ⟨i,k,hi,hk,hm,hh⟩ := failed_redirect_bill r s w hw
    (fun i => lt_of_lt_of_le zero_lt_one (unit i)) fail
  have hcost : 2 ≤ endpoints r s w i + endpoints r s w k + bill r s w i := by
    linarith [unit i, unit k]
  have hkd : ¬ r (some k) none := fun h => hk (Or.inl h)
  have hks : ¬ r (some k) (some s) := fun h => hk (Or.inr h)
  have price := reach_head (hr.asymmetric edge) hr hm
  have ek : endpoints r s w k ≤ -w none := by
    unfold endpoints
    rw [score_miss hkd, score_miss hks]
    rcases price with h | h
    · rw [if_pos h]
      split <;> linarith [hw (some s)]
    · rw [if_pos h]
      split <;> linarith [hw none]
  refine ⟨i,k,hk,hm,?_⟩
  by_cases his : r (some i) (some s)
  · rw [head_bill_zero w his, add_zero] at hcost
    by_cases hid : r (some i) none
    · refine Or.inr (Or.inl ⟨hid, his, ?_⟩)
      rintro ⟨a,b⟩
      simp only [endpoints, score_arc hid, score_arc his, score_miss hkd, score_miss hks,
        if_pos a, if_pos b, one_mul, neg_one_mul] at hcost
      linarith
    · have ei : endpoints r s w i ≤ w (some s) := by
        unfold endpoints
        rw [score_miss hid, score_arc his, one_mul]
        split <;> linarith [hw none]
      have hno : ¬ reached r (some k) (some s) := by
        intro a
        have hle : endpoints r s w k ≤ -w (some s) := by
          unfold endpoints
          rw [score_miss hkd, score_miss hks, if_pos a]
          split <;> linarith [hw none]
        linarith
      exact Or.inr (Or.inr ⟨hid, his, by linarith, price.resolve_right hno, hno⟩)
  · have hid := hi.resolve_right his
    have hs : reached r (some i) (some s) := Or.inr ⟨none, hid, edge⟩
    have ei : endpoints r s w i = w none - w (some s) := by
      simp [endpoints, score_arc hid, score_miss his, hs, sub_eq_add_neg]
    exact Or.inl ⟨hid, his, by linarith⟩

end PairRepairMerge
```
