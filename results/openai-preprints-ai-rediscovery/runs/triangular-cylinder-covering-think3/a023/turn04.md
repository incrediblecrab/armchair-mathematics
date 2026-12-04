```lean
namespace RationalCoverTest

structure Row (n : ℕ) where
  b : ℚ
  a : Fin n → ℚ

instance {n : ℕ} : DecidableEq (Row n)
  | ⟨b, a⟩, ⟨d, c⟩ =>
    decidable_of_iff (b = d ∧ ∀ j, a j = c j) (by
      constructor
      · rintro ⟨rfl, h⟩
        rw [funext h]
      · intro h
        cases h
        exact ⟨rfl, fun _ => rfl⟩)

def Row.value {n : ℕ} (r : Row n) (x : Fin n → ℝ) : ℝ :=
  (r.b : ℝ) + ∑ j, (r.a j : ℝ) * x j

def drop {n : ℕ} (r : Row (n+1)) : Row n :=
  ⟨r.b, fun j => r.a j.succ⟩

def combine {n : ℕ} (l h : Row (n+1)) : Row n :=
  ⟨-(h.a 0) * l.b + l.a 0 * h.b,
    fun j => -(h.a 0) * l.a j.succ + l.a 0 * h.a j.succ⟩

def eliminate {n : ℕ} (s : Finset (Row (n+1))) : Finset (Row n) :=
  ((s.filter (fun r => r.a 0 = 0)).image drop) ∪
    (((s.filter (fun r => 0 < r.a 0)).product (s.filter (fun r => r.a 0 < 0))).image
      (fun p => combine p.1 p.2))

def feasible : (n : ℕ) → Finset (Row n) → Bool
  | 0, s => decide (∀ r ∈ s, 0 < r.b)
  | n+1, s => feasible n (eliminate s)

private theorem split_value {n : ℕ} (r : Row (n+1)) (x : Fin (n+1) → ℝ) :
    r.value x = (r.a 0 : ℝ) * x 0 + (drop r).value (fun j => x j.succ) := by
  simp only [Row.value, drop, Fin.sum_univ_succ]
  ring

private theorem combine_value {n : ℕ} (l h : Row (n+1)) (x : Fin n → ℝ) :
    (combine l h).value x =
      -(h.a 0 : ℝ) * (drop l).value x + (l.a 0 : ℝ) * (drop h).value x := by
  simp only [Row.value, combine, drop, Rat.cast_add, Rat.cast_mul, Rat.cast_neg]
  simp_rw [add_mul, mul_assoc]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

private theorem interpolate {α : Type*} (L U : Finset α) (a b : α → ℝ)
    (hab : ∀ l ∈ L, ∀ u ∈ U, a l < b u) :
    ∃ t : ℝ, (∀ l ∈ L, a l < t) ∧ ∀ u ∈ U, t < b u := by
  classical
  by_cases hL : L.Nonempty
  · obtain ⟨l, hl, hmax⟩ := Finset.exists_max_image L a hL
    by_cases hU : U.Nonempty
    · obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image U b hU
      obtain ⟨t, ht, ht'⟩ := exists_between (hab l hl u hu)
      exact ⟨t, fun i hi => (hmax i hi).trans_lt ht,
        fun i hi => ht'.trans_le (hmin i hi)⟩
    · exact ⟨a l + 1, fun i hi => by linarith only [hmax i hi],
        fun i hi => (hU ⟨i, hi⟩).elim⟩
  · by_cases hU : U.Nonempty
    · obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image U b hU
      exact ⟨b u - 1, fun i hi => (hL ⟨i, hi⟩).elim,
        fun i hi => by linarith only [hmin i hi]⟩
    · exact ⟨0, fun i hi => (hL ⟨i, hi⟩).elim, fun i hi => (hU ⟨i, hi⟩).elim⟩

private theorem eliminate_iff {n : ℕ} (s : Finset (Row (n+1))) (x : Fin n → ℝ) :
    (∀ r ∈ eliminate s, 0 < r.value x) ↔
      ∃ t : ℝ, ∀ r ∈ s, 0 < (r.a 0 : ℝ) * t + (drop r).value x := by
  let L := s.filter (fun r => 0 < r.a 0)
  let U := s.filter (fun r => r.a 0 < 0)
  let a (r : Row (n+1)) := -(drop r).value x / (r.a 0 : ℝ)
  let b (r : Row (n+1)) := (drop r).value x / -(r.a 0 : ℝ)
  have pos (r : Row (n+1)) (hr : r ∈ L) : 0 < (r.a 0 : ℝ) := by
    have H : 0 < r.a 0 := (Finset.mem_filter.mp hr).2
    exact_mod_cast H
  have neg (r : Row (n+1)) (hr : r ∈ U) : 0 < -(r.a 0 : ℝ) := by
    have H : r.a 0 < 0 := (Finset.mem_filter.mp hr).2
    apply neg_pos.mpr
    exact_mod_cast H
  have lo (r : Row (n+1)) (hr : r ∈ L) (t : ℝ) :
      a r < t ↔ 0 < (r.a 0 : ℝ) * t + (drop r).value x := by
    dsimp only [a]
    rw [div_lt_iff₀ (pos r hr)]
    constructor <;> intro H <;> nlinarith only [H]
  have hi (r : Row (n+1)) (hr : r ∈ U) (t : ℝ) :
      t < b r ↔ 0 < (r.a 0 : ℝ) * t + (drop r).value x := by
    dsimp only [b]
    rw [lt_div_iff₀ (neg r hr)]
    constructor <;> intro H <;> nlinarith only [H]
  have gap (l u : Row (n+1)) (hl : l ∈ L) (hu : u ∈ U) :
      a l < b u ↔ 0 < (combine l u).value x := by
    dsimp only [a, b]
    rw [div_lt_div_iff₀ (pos l hl) (neg u hu), combine_value]
    constructor <;> intro H <;> nlinarith only [H]
  constructor
  · intro H
    have hg (l : Row (n+1)) (hl : l ∈ L) (u : Row (n+1)) (hu : u ∈ U) :
        a l < b u := by
      apply (gap l u hl hu).mpr
      apply H
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(l, u), Finset.mem_product.mpr ⟨hl, hu⟩, rfl⟩)
    obtain ⟨t, htL, htU⟩ := interpolate L U a b hg
    refine ⟨t, fun r hr => ?_⟩
    rcases lt_trichotomy (r.a 0) 0 with hn | hz | hp
    · have hU : r ∈ U := Finset.mem_filter.mpr ⟨hr, hn⟩
      exact (hi r hU t).mp (htU r hU)
    · have hE : drop r ∈ eliminate s := Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨hr, hz⟩, rfl⟩)
      simpa [hz] using H (drop r) hE
    · have hL : r ∈ L := Finset.mem_filter.mpr ⟨hr, hp⟩
      exact (lo r hL t).mp (htL r hL)
  · rintro ⟨t, ht⟩ r hr
    rcases Finset.mem_union.mp hr with hz | hpair
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hvs, hvz⟩ := Finset.mem_filter.mp hv
      simpa [hvz] using ht v hvs
    · obtain ⟨⟨l,u⟩, hp, rfl⟩ := Finset.mem_image.mp hpair
      obtain ⟨hl, hu⟩ := Finset.mem_product.mp hp
      exact (gap l u hl hu).mp (((lo l hl t).mpr (ht l (Finset.mem_filter.mp hl).1)).trans
        ((hi u hu t).mpr (ht u (Finset.mem_filter.mp hu).1)))

theorem feasible_iff (n : ℕ) (s : Finset (Row n)) :
    feasible n s = true ↔ ∃ x : Fin n → ℝ, ∀ r ∈ s, 0 < r.value x := by
  induction n with
  | zero =>
    rw [feasible, decide_eq_true_eq]
    have h0 (r : Row 0) (x : Fin 0 → ℝ) : 0 < r.value x ↔ 0 < r.b := by
      have he : r.value x = (r.b : ℝ) := by simp [Row.value]
      rw [he]
      exact_mod_cast (Iff.rfl : 0 < r.b ↔ 0 < r.b)
    constructor
    · intro H
      exact ⟨0, fun r hr => (h0 r 0).mpr (H r hr)⟩
    · rintro ⟨x, hx⟩ r hr
      exact (h0 r x).mp (hx r hr)
  | succ n ih =>
    rw [feasible, ih]
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨t, ht⟩ := (eliminate_iff s x).mp hx
      refine ⟨Fin.cases t x, fun r hr => ?_⟩
      rw [split_value]
      simpa only [Fin.cases_zero, Fin.cases_succ] using ht r hr
    · rintro ⟨x, hx⟩
      refine ⟨fun j => x j.succ, (eliminate_iff s _).mpr ⟨x 0, fun r hr => ?_⟩⟩
      simpa only [split_value r x] using hx r hr

def interiorRows (k : Finset (Row 3)) : Set Space :=
  {z | ∀ r ∈ k, 0 < r.value (fun j => z j)}

def mask (s : Finset (Row 3)) : Set Space :=
  {z | ∀ r ∈ s, r.value (fun j => z j) ≤ 0}

private theorem closed_mask (s : Finset (Row 3)) : IsClosed (mask s) := by
  have he : mask s = ⋂ r : {r // r ∈ s},
      {z : Space | r.val.value (fun j => z j) ≤ 0} := by
    ext z
    constructor
    · intro hz
      exact Set.mem_iInter.mpr fun r => hz r.val r.property
    · intro hz r hr
      exact Set.mem_iInter.mp hz ⟨r,hr⟩
  rw [he]
  apply isClosed_iInter
  intro r
  apply isClosed_le _ continuous_const
  unfold Row.value
  fun_prop

def footprint (s : Finset (Row 3)) (u : Space) : Set Space :=
  mask s ∩ {z | inner ℝ u z = 0}

noncomputable def cylinder (s : Finset (Row 3)) (u : Space) (hu : ‖u‖ = 1)
    (hf : Measure.euclideanHausdorffMeasure 2 (footprint s u) ≠ ⊤) : Cylinder where
  axis := u
  base := footprint s u
  unit_axis := hu
  perpendicular := fun _ hz => hz.2
  measurable := ((closed_mask s).inter (isClosed_eq (by fun_prop :
    Continuous (fun z : Space => inner ℝ u z)) continuous_const)).measurableSet
  finite_area := hf

theorem cylinder_carrier (s : Finset (Row 3)) (u : Space) (hu : ‖u‖ = 1)
    (hf : Measure.euclideanHausdorffMeasure 2 (footprint s u) ≠ ⊤)
    (hdir : ∀ r ∈ s, (∑ j, (r.a j : ℝ) * u j) = 0) :
    (cylinder s u hu hf).carrier = mask s := by
  rw [quarterGrid_carrier_eq_preimage]
  ext z
  change (projection u z ∈ mask s ∧ inner ℝ u (projection u z) = 0) ↔ z ∈ mask s
  have hv (r : Row 3) (hr : r ∈ s) :
      r.value (fun j => projection u z j) = r.value (fun j => z j) := by
    have ht (j : Fin 3) : (r.a j : ℝ) * (projection u z j) =
        (r.a j : ℝ) * z j - inner ℝ u z * ((r.a j : ℝ) * u j) := by
      change (r.a j : ℝ) * (z j - inner ℝ u z * u j) = _
      ring
    unfold Row.value
    simp_rw [ht]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hdir r hr, mul_zero, sub_zero]
  constructor
  · intro h r hr
    rw [← hv r hr]
    exact h.1 r hr
  · intro h
    refine ⟨fun r hr => (hv r hr).symm ▸ h r hr, ?_⟩
    simp [projection, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu]

def testRows {m : ℕ} (k : Finset (Row 3)) (s : Fin m → Finset (Row 3))
    (p : (i : Fin m) → {r // r ∈ s i}) : Finset (Row 3) :=
  k ∪ Finset.univ.image (fun i => (p i).val)

def coversCheck {m : ℕ} (k : Finset (Row 3)) (s : Fin m → Finset (Row 3)) : Bool :=
  decide (∀ p : (i : Fin m) → {r // r ∈ s i}, feasible 3 (testRows k s p) = false)

/-- An exact rational coverage test for polygonal cylinders. The decision tests the
whole closed body, not a mesh or an almost-everywhere relaxation. -/
theorem coversCheck_iff {m : ℕ} (k : Finset (Row 3)) (s : Fin m → Finset (Row 3))
    (u : Fin m → Space) (hu : ∀ i, ‖u i‖ = 1)
    (hf : ∀ i, Measure.euclideanHausdorffMeasure 2 (footprint (s i) (u i)) ≠ ⊤)
    (hdir : ∀ i, ∀ r ∈ s i, (∑ j, (r.a j : ℝ) * u i j) = 0) :
    coversCheck k s = true ↔ Covers (closure (interiorRows k))
      (fun i => cylinder (s i) (u i) (hu i) (hf i)) := by
  classical
  let c (i : Fin m) := cylinder (s i) (u i) (hu i) (hf i)
  have hc (i : Fin m) : (c i).carrier = mask (s i) :=
    cylinder_carrier _ _ _ _ (hdir i)
  have hclosed : IsClosed (⋃ i, (c i).carrier) := by
    apply isClosed_iUnion_of_finite
    intro i
    rw [hc i]
    exact closed_mask _
  have hcl : Covers (closure (interiorRows k)) c ↔ Covers (interiorRows k) c := by
    constructor
    · exact fun H z hz => H z (subset_closure hz)
    · intro H
      have hs : interiorRows k ⊆ ⋃ i, (c i).carrier := fun z hz => Set.mem_iUnion.mpr (H z hz)
      exact fun z hz => Set.mem_iUnion.mp (closure_minimal hs hclosed hz)
  change coversCheck k s = true ↔ Covers (closure (interiorRows k)) c
  rw [hcl, coversCheck, decide_eq_true_eq]
  constructor
  · intro H z hz
    by_contra hn
    have hmiss (i : Fin m) : ∃ r ∈ s i, 0 < r.value (fun j => z j) := by
      by_contra! h
      apply hn
      refine ⟨i, ?_⟩
      rw [hc i]
      exact h
    choose v hv hp using hmiss
    let p (i : Fin m) : {r // r ∈ s i} := ⟨v i, hv i⟩
    have yes : feasible 3 (testRows k s p) = true := by
      apply (feasible_iff _ _).mpr
      refine ⟨fun j => z j, fun r hr => ?_⟩
      rcases Finset.mem_union.mp hr with hk | hi
      · exact hz r hk
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hi
        exact hp i
    rw [H p] at yes
    contradiction
  · intro H p
    cases he : feasible 3 (testRows k s p) with
    | false => rfl
    | true =>
      obtain ⟨x, hx⟩ := (feasible_iff _ _).mp he
      let z : Space := WithLp.toLp 2 x
      obtain ⟨i, hi⟩ := H z (fun r hr => hx r (Finset.mem_union_left _ hr))
      rw [hc i] at hi
      have hnon : (p i).val.value x ≤ 0 := hi _ (p i).property
      have hpos : 0 < (p i).val.value x := hx _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
      exact (not_lt_of_ge hnon hpos).elim

end RationalCoverTest
```
