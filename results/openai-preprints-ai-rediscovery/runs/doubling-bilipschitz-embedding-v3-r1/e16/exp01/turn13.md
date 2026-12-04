```lean
namespace SlabTrace.Energy

-- Use actual sample chains: changing the time slab can cost energy even
-- when two occurrences have the same vertex. Dense horizontal chains,
-- on the other hand, force the two values to agree up to their energy.
inductive Cost {X : Type*} [PseudoMetricSpace X] (A : Set X) : X → ℝ → Prop
  | start {x : X} : x ∈ A → Cost A x 0
  | step {x y : X} {q : ℝ} : Cost A x q → Cost A y (q + dist x y ^ 2)

theorem cost_nonneg {X : Type*} [PseudoMetricSpace X] {A : Set X}
    {x : X} {q : ℝ} (h : Cost A x q) : 0 ≤ q := by
  induction h with
  | start _ => exact le_rfl
  | step _ ih => exact add_nonneg ih (sq_nonneg _)

theorem cost_exists {X : Type*} [PseudoMetricSpace X] {A : Set X}
    (hA : A.Nonempty) (x : X) : ∃ q, Cost A x q := by
  obtain ⟨a, ha⟩ := hA
  exact ⟨_, Cost.step (x := a) (y := x) (Cost.start ha)⟩

noncomputable def energy {X : Type*} [PseudoMetricSpace X] (A : Set X) (x : X) : ℝ :=
  sInf {q : ℝ | Cost A x q}

theorem energy_le_cost {X : Type*} [PseudoMetricSpace X] {A : Set X}
    {x : X} {q : ℝ} (h : Cost A x q) : energy A x ≤ q :=
  csInf_le (show BddBelow {s : ℝ | Cost A x s} from
    ⟨0, fun _ hs => cost_nonneg hs⟩) h

theorem le_energy {X : Type*} [PseudoMetricSpace X] {A : Set X} (hA : A.Nonempty)
    {x : X} {p : ℝ} (h : ∀ q, Cost A x q → p ≤ q) : p ≤ energy A x :=
  le_csInf (show {q : ℝ | Cost A x q}.Nonempty from cost_exists hA x) h

theorem energy_edge {X : Type*} [PseudoMetricSpace X] {A : Set X} (hA : A.Nonempty)
    (x y : X) : energy A y ≤ energy A x + dist x y ^ 2 := by
  have H : energy A y - dist x y ^ 2 ≤ energy A x := by
    apply le_energy hA
    intro q hq
    have H := energy_le_cost (Cost.step (y := y) hq)
    linarith only [H]
  linarith only [H]

theorem cost_controls {X : Type*} [PseudoMetricSpace X] {A : Set X}
    (g : X → ℝ) (zero : ∀ x ∈ A, g x ≤ 0)
    (lip : ∀ x y, g y - g x ≤ dist x y ^ 2)
    {x : X} {q : ℝ} (h : Cost A x q) : g x ≤ q := by
  induction h with
  | start hx => exact zero _ hx
  | @step p z s _ ih => linarith only [ih, lip p z]

-- Exact one-color criterion: a core A can be assigned value 0 and B
-- value e at scale e iff every sampled chain from A to B costs ≥ e².
theorem cut_iff {X : Type*} [PseudoMetricSpace X] (A B : Set X)
    (hA : A.Nonempty) (e : ℝ) (he : 0 < e) :
    (∃ G : X → ℝ, (∀ x, 0 ≤ G x ∧ G x ≤ e) ∧
      (∀ x ∈ A, G x = 0) ∧ (∀ x ∈ B, G x = e) ∧
      ∀ x y, |G x - G y| ≤ dist x y ^ 2 / e) ↔
    ∀ x ∈ B, ∀ q, Cost A x q → e^2 ≤ q := by
  constructor
  · rintro ⟨G, _, h₀, h₁, hG⟩ x hx q hq
    have H := cost_controls (A := A) (fun z => G z * e)
      (fun z hz => by rw [h₀ z hz, zero_mul])
      (fun p z => by
        have h := (sub_le_abs _ _).trans (hG z p)
        rw [dist_comm z p] at h
        have h' := (le_div_iff₀ he).mp h
        linarith only [h']) hq
    simpa only [h₁ x hx, pow_two] using H
  · intro h
    let M (x : X) := min (energy A x) (e^2)
    have M0 (x : X) : 0 ≤ M x :=
      le_min (le_energy hA (fun _ hq => cost_nonneg hq)) (sq_nonneg _)
    have inc (x y : X) : M y ≤ M x + dist x y ^ 2 := by
      by_cases hx : energy A x ≤ e^2
      · change min _ _ ≤ min _ _ + _
        rw [min_eq_left hx]
        exact (min_le_left ..).trans (energy_edge hA x y)
      · have H := min_le_right (energy A y) (e^2)
        change min _ _ ≤ min _ _ + _
        rw [min_eq_right (le_of_not_ge hx)]
        linarith only [H, sq_nonneg (dist x y)]
    refine ⟨fun x => M x / e, ?_, ?_, ?_, ?_⟩
    · intro x
      exact ⟨div_nonneg (M0 x) he.le, (div_le_iff₀ he).mpr
        (by simpa only [pow_two] using min_le_right (energy A x) (e^2))⟩
    · intro x hx
      have Z : M x = 0 := le_antisymm
        ((min_le_left ..).trans (energy_le_cost (Cost.start hx))) (M0 x)
      rw [Z, zero_div]
    · intro x hx
      have H : e^2 ≤ energy A x := le_energy hA (h x hx)
      change min _ _ / e = e
      rw [min_eq_right H, div_eq_iff (ne_of_gt he), pow_two]
    · intro x y
      rw [← sub_div, abs_div, abs_of_pos he]
      apply div_le_div_of_nonneg_right _ he.le
      have hxy := inc x y
      have hyx := inc y x
      rw [dist_comm y x] at hyx
      exact abs_le.mpr ⟨by linarith only [hxy], by linarith only [hyx]⟩

-- The cost cannot lose any squared vertex displacement. This also applies
-- to cores selected only at particular times, unlike a projected distance
-- to the whole collection of vertex labels.
theorem vertex_witness {X V : Type*} [PseudoMetricSpace X] [PseudoMetricSpace V]
    (v : X → V) (short : ∀ x y, dist (v x) (v y) ≤ dist x y)
    (sqtri : ∀ a x y, dist (v a) (v y)^2 ≤ dist (v a) (v x)^2 + dist (v x) (v y)^2)
    {A : Set X} {x : X} {q : ℝ} (h : Cost A x q) :
    ∃ a ∈ A, dist (v a) (v x)^2 ≤ q := by
  induction h with
  | start ha => exact ⟨_, ha, by simp⟩
  | @step p z s _ ih =>
    obtain ⟨a, ha, hp⟩ := ih
    exact ⟨a, ha, (sqtri a p z).trans (add_le_add hp
      (pow_le_pow_left₀ dist_nonneg (short p z) 2))⟩

end SlabTrace.Energy
```
