```lean
namespace DemandCuts

@[ext] structure RatEnd where
  side : Bool
  pos : Bool → ℚ
  rise : pos false < pos true

def HasWalk {V : Type*} (R : V → V → Prop) (x y : V) (n : ℕ) : Prop :=
  ∃ v : ℕ → V, v 0 = x ∧ v n = y ∧ ∀ i < n, R (v i) (v (i+1))

def RatEnd.marks (w : RatEnd) : Finset ℚ := {w.pos false, w.pos true}

def RatEnd.evalAt {X : Type*} (F : Bool → ℕ → ℕ → X) (e : ℚ → ℕ) (w : RatEnd) : X :=
  F w.side (e (w.pos false)) (e (w.pos true))

def OrderFit (A : Finset ℚ) (e : ℚ → ℕ) (N : ℕ) : Prop :=
  (∀ a ∈ A, e a < N) ∧ ∀ a ∈ A, ∀ b ∈ A, a < b → e a < e b

theorem OrderFit.restrict {A B : Finset ℚ} {e : ℚ → ℕ} {N : ℕ}
    (h : OrderFit B e N) (hs : A ⊆ B) : OrderFit A e N :=
  ⟨fun a ha => h.1 a (hs ha), fun a ha b hb => h.2 a (hs ha) b (hs hb)⟩

private theorem rank_marks (A : Finset ℚ) : ∃ e, OrderFit A e A.card := by
  classical
  let e (a : ℚ) := (A.filter (· < a)).card
  refine ⟨e, ?_, ?_⟩
  · intro a ha
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
    intro he
    have hh := ha
    rw [← he] at hh
    exact (lt_irrefl a) (Finset.mem_filter.mp hh).2
  · intro a ha b _ hab
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro z hz
      obtain ⟨hzA, hza⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨hzA, hza.trans hab⟩
    · intro he
      have hh : a ∈ A.filter (· < b) := Finset.mem_filter.mpr ⟨ha, hab⟩
      rw [← he] at hh
      exact (lt_irrefl a) (Finset.mem_filter.mp hh).2

theorem no_short_tiny_walk {X : Type*} [PseudoMetricSpace X]
    (F : Bool → ℕ → ℕ → X) (x y : RatEnd) (hne : x ≠ y)
    (R : RatEnd → RatEnd → Prop)
    (realize : ∀ (A : Finset ℚ) (e : ℚ → ℕ), OrderFit A e 324 →
      x.marks ⊆ A → y.marks ⊆ A →
      ∀ u v : RatEnd, u.marks ⊆ A → v.marks ⊆ A → R u v →
        dist (u.evalAt F e) (v.evalAt F e) <
          dist (x.evalAt F e) (y.evalAt F e) / 162) :
    ¬ ∃ m < 162, HasWalk R x y m := by
  classical
  rintro ⟨m, hm, w, hw0, hwm, hw⟩
  have hmpos : 0 < m := by
    by_contra! h
    have h0 : m = 0 := by omega
    exact hne (hw0.symm.trans (h0 ▸ hwm))
  let A := (Finset.range (m+1)).biUnion fun i => (w i).marks
  have mem (i : ℕ) (hi : i ≤ m) : (w i).marks ⊆ A := by
    intro z hz
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega), hz⟩
  have hcard : A.card ≤ 324 := calc
    _ ≤ ∑ i ∈ Finset.range (m+1), (w i).marks.card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ Finset.range (m+1), 2 := by
      apply Finset.sum_le_sum
      intro i _
      unfold RatEnd.marks
      exact Finset.card_le_two
    _ ≤ 324 := by simp; omega
  obtain ⟨e, he, hs⟩ := rank_marks A
  let z (i : ℕ) := (w i).evalAt F e
  let D := dist (z 0) (z m)
  have step (i : ℕ) (hi : i < m) : dist (z i) (z (i+1)) < D/162 := by
    have H := realize A e ⟨fun t ht => (he t ht).trans_le hcard, hs⟩
      (hw0 ▸ mem 0 (Nat.zero_le m)) (hwm ▸ mem m le_rfl) _ _
      (mem i hi.le) (mem (i+1) hi) (hw i hi)
    simpa only [D, z, hw0, hwm] using H
  have bound (i : ℕ) (hi : i ≤ m) : dist (z 0) (z i) ≤ (i : ℝ)*(D/162) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := step i (by omega)
      have t := dist_triangle (z 0) (z i) (z (i+1))
      push_cast
      linarith [ih (by omega)]
  have hpos : 0 < D := by linarith [step 0 hmpos, dist_nonneg (x := z 0) (y := z 1)]
  have hlt : (m : ℝ) < 162 := by exact_mod_cast hm
  have B := bound m le_rfl
  change D ≤ _ at B
  nlinarith only [B, mul_pos (sub_pos.mpr hlt) hpos]

end DemandCuts
```
