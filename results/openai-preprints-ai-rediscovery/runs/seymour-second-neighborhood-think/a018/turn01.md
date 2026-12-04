```lean
namespace PooledThreshold

open InsertionRefit
attribute [local instance] Classical.propDecidable

/-- A weighted counterexample descends to an oriented graph on its labels if
each label admits a nonempty multiset of sources whose arc counts depend only
on the target label, and the positive-count label pairs are oriented. The
descended weights are the original fiber masses; no symmetry of the
distance-two relation is required. -/
theorem descend {V I : Type} [Fintype V] [Fintype I]
    (r : V → V → Prop) (hr : IsOriented r) (p : V → I)
    (A : I → Type) [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (src : (i : I) → A i → V) (label : ∀ i z, p (src i z) = i)
    (d : I → I → ℕ)
    (degrees : ∀ i b, ((Finset.univ : Finset (A i)).filter
      (fun z => r (src i z) b)).card = d i (p b))
    (oriented : IsOriented (fun i j => 0 < d i j))
    (w : V → ℕ) (hw : ∀ b, 0 < w b)
    (bad : ∀ i z, (secondNeighbors r (src i z)).sum w <
      (firstNeighbors r (src i z)).sum w) :
    ∃ t : I → ℕ, (∀ i, t i < Fintype.card (A i)) ∧
      let s : I → I → Prop := fun i j => t i < d i j
      let x : I → ℕ := fun j => ∑ b : V, if p b = j then w b else 0
      IsOriented s ∧ (∀ j, 0 < x j) ∧
        ∀ i, (secondNeighbors s i).sum x < (firstNeighbors s i).sum x := by
  classical
  have gap_iff {U : Type} [Fintype U] (R : U → U → Prop) (hR : IsOriented R)
      (v : U) (f : U → ℕ) :
      (secondNeighbors R v).sum f < (firstNeighbors R v).sum f ↔
        (∑ b : U, if reached R v b then f b else 0) <
          2 * (∑ b : U, if R v b then f b else 0) := by
    have hsum : (∑ b : U, if reached R v b then f b else 0) =
        (firstNeighbors R v).sum f + (secondNeighbors R v).sum f := by
      simp only [firstNeighbors, secondNeighbors, Finset.sum_filter,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro b _
      by_cases e : R v b
      · simp [reached, e]
      · by_cases path : ∃ a, R v a ∧ R a b
        · have hb : b ≠ v := by
            rintro rfl
            obtain ⟨a, h₁, h₂⟩ := path
            exact hR.asymmetric h₁ h₂
          simp [reached, e, path, hb]
        · simp [reached, e, path]
    have hfirst : (∑ b : U, if R v b then f b else 0) =
        (firstNeighbors R v).sum f := by
      simp only [firstNeighbors, Finset.sum_filter]
    rw [hsum, hfirst]
    omega
  let c (i : I) (E : V → V → Prop) (b : V) :=
    ((Finset.univ : Finset (A i)).filter (fun z => E (src i z) b)).card
  have direct (i : I) (b : V) : c i r b = d i (p b) := degrees i b
  have layers (i : I) (E : V → V → Prop) :
      (∑ z : A i, ∑ b : V, if E (src i z) b then w b else 0) =
        ∑ t ∈ Finset.range (Fintype.card (A i)), ∑ b : V,
          if t < c i E b then w b else 0 := by
    calc
      _ = ∑ b : V, ∑ z : A i, if E (src i z) b then w b else 0 :=
        Finset.sum_comm
      _ = ∑ b : V, ∑ t ∈ Finset.range (Fintype.card (A i)),
            if t < c i E b then w b else 0 := by
        apply Finset.sum_congr rfl
        intro b _
        have hc : c i E b ≤ Fintype.card (A i) := Finset.card_le_univ _
        have hf : (Finset.range (Fintype.card (A i))).filter
            (fun t => t < c i E b) = Finset.range (c i E b) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨fun h => h.2, fun h => ⟨h.trans_le hc, h⟩⟩
        simp only [← Finset.sum_filter, hf, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul] <;> rfl
      _ = _ := Finset.sum_comm
  have pick (i : I) : ∃ t ∈ Finset.range (Fintype.card (A i)),
      (∑ b : V, if t < c i (reached r) b then w b else 0) <
        2 * (∑ b : V, if t < d i (p b) then w b else 0) := by
    have hg (z : A i) := (gap_iff r hr (src i z) w).mp (bad i z)
    have hlt : (∑ z : A i, ∑ b : V, if reached r (src i z) b then w b else 0) <
        ∑ z : A i, 2 * (∑ b : V, if r (src i z) b then w b else 0) :=
      Finset.sum_lt_sum (fun z _ => (hg z).le)
        ⟨Classical.choice (inferInstance : Nonempty (A i)), Finset.mem_univ _, hg _⟩
    rw [← Finset.mul_sum, layers i (reached r), layers i r, Finset.mul_sum] at hlt
    by_contra hn
    apply hlt.not_ge
    apply Finset.sum_le_sum
    intro t ht
    simp_rw [direct]
    exact le_of_not_gt (fun h => hn ⟨t, ht, h⟩)
  choose t ht hstrict using pick
  let s : I → I → Prop := fun i j => t i < d i j
  have pos {i j : I} (h : s i j) : 0 < d i j :=
    lt_of_le_of_lt (Nat.zero_le (t i)) h
  have hs : IsOriented s :=
    ⟨fun i h => oriented.loopless i (pos h),
      fun {_ _} h h' => oriented.asymmetric (pos h) (pos h')⟩
  have mono (i : I) (E F : V → V → Prop) (b b' : V)
      (h : ∀ z : A i, E (src i z) b → F (src i z) b') :
      c i E b ≤ c i F b' := by
    apply Finset.card_le_card
    intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h z (Finset.mem_filter.mp hz).2⟩
  have reach_bound (i : I) (b : V) (h : reached s i (p b)) :
      t i < c i (reached r) b := by
    rcases h with h | ⟨k, hik, hkb⟩
    · have hh := mono i r (reached r) b b (fun _ e => Or.inl e)
      rw [direct] at hh
      exact lt_of_lt_of_le h hh
    · have he : 0 < c k r b := by rw [direct]; exact pos hkb
      obtain ⟨z, hz⟩ := Finset.card_pos.mp he
      have ez : r (src k z) b := (Finset.mem_filter.mp hz).2
      have hh := mono i r (reached r) (src k z) b
        (fun _ e => Or.inr ⟨src k z, e, ez⟩)
      rw [direct, label] at hh
      exact lt_of_lt_of_le hik hh
  let x : I → ℕ := fun j => ∑ b : V, if p b = j then w b else 0
  have pull (E : I → Prop) :
      (∑ j : I, if E j then x j else 0) =
        ∑ b : V, if E (p b) then w b else 0 := by
    calc
      _ = ∑ j : I, ∑ b : V, if p b = j then (if E j then w b else 0) else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : E j <;> simp [x, h]
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro b _
        simp
  refine ⟨t, fun i => Finset.mem_range.mp (ht i), hs, ?_, ?_⟩
  · intro j
    let z := Classical.choice (inferInstance : Nonempty (A j))
    have hh := Finset.single_le_sum (s := (Finset.univ : Finset V))
      (f := fun b => if p b = j then w b else 0)
      (fun b _ => Nat.zero_le _) (Finset.mem_univ (src j z))
    exact (hw (src j z)).trans_le (by simpa only [if_pos (label j z), x] using hh)
  · intro i
    apply (gap_iff s hs i x).mpr
    rw [pull (reached s i), pull (s i)]
    have hb : (∑ b : V, if reached s i (p b) then w b else 0) ≤
        ∑ b : V, if t i < c i (reached r) b then w b else 0 := by
      apply Finset.sum_le_sum
      intro b _
      by_cases h : reached s i (p b)
      · simp [h, reach_bound i b h]
      · simp [h]
    refine (hb.trans_lt (hstrict i)).trans_le ?_
    apply Nat.mul_le_mul_left
    apply Finset.sum_le_sum
    intro b _
    by_cases h : t i < d i (p b) <;> simp [s, h]

end PooledThreshold
```
