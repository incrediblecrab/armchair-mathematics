```lean
namespace PairRepairComparable

open _root_.Problem.Problem
open _root_.Problem.Problem.InsertionRefit
attribute [local instance] Classical.propDecidable

variable {V : Type}

def redirect (r : Option V → Option V → Prop) (s i j : V) : Prop :=
  r (some i) (some j) ∨ r (some i) none ∧ j = s

noncomputable def coeff {X : Type} (r : X → X → Prop) (i j : X) : ℚ :=
  2 * (if r i j then 1 else 0) - (if reached r i j then 1 else 0)

theorem coeff_signed {X : Type} [Fintype X] {r : X → X → Prop}
    (hr : IsOriented r) (i j : X) : coeff r i j = (signedNeighbor r i j : ℚ) := by
  by_cases h : r i j
  · norm_num [coeff, reached, signedNeighbor, firstNeighbors, secondNeighbors, h]
  · by_cases hp : ∃ k, r i k ∧ r k j
    · have hne : j ≠ i := by
        rintro rfl
        obtain ⟨k, hik, hki⟩ := hp
        exact hr.asymmetric hik hki
      simp [coeff, reached, signedNeighbor, firstNeighbors, secondNeighbors, h, hp, hne]
    · simp [coeff, reached, signedNeighbor, firstNeighbors, secondNeighbors, h, hp]

private theorem arc {X : Type} {r : X → X → Prop} {i j : X} (h : r i j) :
    coeff r i j = 1 := by
  have hp : reached r i j := Or.inl h
  norm_num [coeff, h, hp]

private theorem miss {X : Type} {r : X → X → Prop} {i j : X} (h : ¬ r i j) :
    coeff r i j = if reached r i j then -1 else 0 := by
  by_cases hp : reached r i j <;> simp [coeff, h, hp]

variable {r : Option V → Option V → Prop} {s : V}

theorem oriented (hr : IsOriented r) (edge : r none (some s))
    (dom : ∀ j, r (some s) (some j) → r none (some j)) :
    IsOriented (redirect r s) := by
  constructor
  · intro i
    rintro (h | ⟨h, rfl⟩)
    · exact hr.loopless _ h
    · exact hr.asymmetric edge h
  · intro i j
    rintro (h | ⟨h, rfl⟩) (k | ⟨k, rfl⟩)
    · exact hr.asymmetric h k
    · exact hr.asymmetric (dom _ h) k
    · exact hr.asymmetric (dom _ k) h
    · exact hr.asymmetric edge k

private theorem lift_reach (hr : IsOriented r) (edge : r none (some s))
    (dom : ∀ j, r (some s) (some j) → r none (some j)) {i j : V}
    (h : reached (redirect r s) i j) :
    reached r (some i) (some j) ∨ j = s ∧ reached r (some i) none := by
  rcases h with (h | ⟨h, he⟩) | ⟨k, hik, hkj⟩
  · exact Or.inl (Or.inl h)
  · exact Or.inr ⟨he, Or.inl h⟩
  · rcases hik with hik | ⟨hid, rfl⟩
    · rcases hkj with hkj | ⟨hkd, he⟩
      · exact Or.inl (Or.inr ⟨some k, hik, hkj⟩)
      · exact Or.inr ⟨he, Or.inr ⟨some k, hik, hkd⟩⟩
    · rcases hkj with hsj | ⟨hsd, _⟩
      · exact Or.inl (Or.inr ⟨none, hid, dom _ hsj⟩)
      · exact (hr.asymmetric edge hsd).elim

private theorem outside_entry (hr : IsOriented r) (edge : r none (some s))
    (dom : ∀ j, r (some s) (some j) → r none (some j)) (i j : V) (hj : j ≠ s) :
    coeff r (some i) (some j) ≤ coeff (redirect r s) i j := by
  by_cases h : r (some i) (some j)
  · rw [arc h, arc (show redirect r s i j from Or.inl h)]
  · have hn : ¬ redirect r s i j := fun t => t.elim h (fun u => hj u.2)
    rw [miss h, miss hn]
    by_cases hn' : reached (redirect r s) i j
    · have old := (lift_reach hr edge dom hn').resolve_right (fun u => hj u.1)
      simp [hn', old]
    · by_cases old : reached r (some i) (some j) <;> norm_num [hn', old]

private theorem folded_entry (hr : IsOriented r) (edge : r none (some s))
    (dom : ∀ j, r (some s) (some j) → r none (some j))
    (sep : ∀ i, r (some i) none → ¬ r (some i) (some s))
    (i : V) (a b : ℚ) (hb : 0 ≤ b) (lo : b ≤ a) (hi : a ≤ 2*b) :
    coeff r (some i) none * a + coeff r (some i) (some s) * b ≤
      coeff (redirect r s) i s * b := by
  by_cases hd : r (some i) none
  · have hh : reached r (some i) (some s) := Or.inr ⟨none, hd, edge⟩
    rw [arc hd, miss (sep i hd), if_pos hh, arc (show redirect r s i s from Or.inr ⟨hd,rfl⟩)]
    linarith
  · by_cases hs : r (some i) (some s)
    · rw [miss hd, arc hs, arc (show redirect r s i s from Or.inl hs)]
      split <;> linarith
    · have hn : ¬ redirect r s i s := fun t => t.elim hs (fun u => hd u.1)
      rw [miss hd, miss hs, miss hn]
      by_cases hh : reached (redirect r s) i s
      · rw [if_pos hh]
        rcases lift_reach hr edge dom hh with hit | ⟨_, hit⟩
        · rw [if_pos hit]
          split <;> linarith
        · rw [if_pos hit]
          split <;> linarith
      · rw [if_neg hh]
        split <;> split <;> linarith

variable [Fintype V] [DecidableEq V]

/-- Redirect all arcs into the tail to the head; leave even the head's
weight unchanged. The interval includes both endpoints. -/
theorem row_transfer (hr : IsOriented r) (edge : r none (some s))
    (dom : ∀ j, r (some s) (some j) → r none (some j))
    (sep : ∀ i, r (some i) none → ¬ r (some i) (some s))
    (w : Option V → ℚ) (hw : ∀ x, 0 ≤ w x)
    (lo : w (some s) ≤ w none) (hi : w none ≤ 2*w (some s)) (i : V) :
    (∑ j, coeff r (some i) j * w j) ≤ ∑ j, coeff (redirect r s) i j * w (some j) := by
  let f (j : V) := coeff r (some i) (some j) * w (some j)
  let g (j : V) := coeff (redirect r s) i j * w (some j)
  have he : coeff r (some i) none * w none + f s ≤ g s :=
    folded_entry hr edge dom sep i _ _ (hw _) lo hi
  have ht : (∑ j ∈ (Finset.univ : Finset V).erase s, f j) ≤
      ∑ j ∈ (Finset.univ : Finset V).erase s, g j :=
    Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
      (outside_entry hr edge dom i j (Finset.mem_erase.mp hj).1) (hw _)
  rw [Fintype.sum_option]
  change coeff r (some i) none * w none + ∑ j, f j ≤ ∑ j, g j
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ s),
    ← Finset.add_sum_erase _ g (Finset.mem_univ s)]
  linarith only [he, ht]

/-- If the sum-of-columns weights miss the interval, increasing just one
original row gap suffices to attain the nearer endpoint, unless the inverse
rows are ordered columnwise. -/
theorem one_column {J : Type} [Fintype J] (a b : J → ℚ) (hb : ∀ l, 0 ≤ b l)
    (left : ∃ j, b j < a j) (right : ∃ k, a k < 2*b k) :
    ∃ (j : J) (t : ℚ), 0 ≤ t ∧
      (∑ l, b l) + t*b j ≤ (∑ l, a l) + t*a j ∧
      (∑ l, a l) + t*a j ≤ 2*((∑ l, b l) + t*b j) := by
  obtain ⟨j,hj⟩ := left
  obtain ⟨k,hk⟩ := right
  let A := ∑ l, a l
  let B := ∑ l, b l
  have hB : 0 ≤ B := Finset.sum_nonneg fun l _ => hb l
  change ∃ j t, 0 ≤ t ∧ B+t*b j ≤ A+t*a j ∧ A+t*a j ≤ 2*(B+t*b j)
  by_cases low : A < B
  · let t := (B-A)/(a j-b j)
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr low.le) (sub_nonneg.mpr hj.le)
    have he : t*(a j-b j) = B-A := div_mul_cancel₀ _ (sub_pos.mpr hj).ne'
    rw [mul_sub] at he
    have hz := mul_nonneg ht (hb j)
    exact ⟨j,t,ht,by linarith,by linarith⟩
  · by_cases high : 2*B < A
    · let t := (A-2*B)/(2*b k-a k)
      have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr high.le) (sub_nonneg.mpr hk.le)
      have he : t*(2*b k-a k) = A-2*B := div_mul_cancel₀ _ (sub_pos.mpr hk).ne'
      have eq : A+t*a k = 2*(B+t*b k) := by linarith only [show
          t*(2*b k)-t*a k = A-2*B by simpa only [mul_sub] using he,
          show t*(2*b k) = 2*(t*b k) by ring]
      exact ⟨k,t,ht,by rw [eq]; linarith [mul_nonneg ht (hb k)],eq.le⟩
    · exact ⟨j,0,le_rfl,by simpa using le_of_not_gt low,by simpa using le_of_not_gt high⟩

theorem inverse_dichotomy (hr : IsOriented r) (edge : r none (some s))
    (dom : ∀ j, r (some s) (some j) → r none (some j))
    (sep : ∀ i, r (some i) none → ¬ r (some i) (some s))
    (B : Option V → Option V → ℚ) (hB : ∀ i j, 0 ≤ B i j)
    (rowpos : ∀ i, 0 < ∑ j, B i j)
    (inv : ∀ i k, (∑ l, coeff r i l * B l k) = if i = k then 1 else 0)
    (noSmall : ¬ ∃ v : V → ℚ, (∀ i, 0 < v i) ∧
      ∀ i, 0 < ∑ j, coeff (redirect r s) i j * v j) :
    (∀ j, B none j ≤ B (some s) j) ∨ (∀ j, 2*B (some s) j ≤ B none j) := by
  classical
  by_contra! h
  obtain ⟨j,t,ht,lo,hi⟩ := one_column (B none) (B (some s)) (hB _) h.1 h.2
  let w (i : Option V) := (∑ k, B i k) + t*B i j
  have hw (i : Option V) : 0 < w i :=
    add_pos_of_pos_of_nonneg (rowpos i) (mul_nonneg ht (hB i j))
  have norm (i : Option V) : (∑ l, coeff r i l * ∑ k, B l k) = 1 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [inv]
    simp
  have hg (i : Option V) : 0 < ∑ l, coeff r i l * w l := by
    have comm (l : Option V) : coeff r i l * (t*B l j) = t*(coeff r i l * B l j) := by ring
    simp only [w, mul_add, comm, Finset.sum_add_distrib, ← Finset.mul_sum, norm, inv]
    split <;> linarith
  apply noSmall
  exact ⟨fun i => w (some i), fun i => hw _, fun i =>
    (hg (some i)).trans_le (row_transfer hr edge dom sep w (fun x => (hw x).le) lo hi i)⟩

end PairRepairComparable
```
