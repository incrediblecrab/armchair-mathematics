```lean
namespace SlabTrace.Energy

inductive Cost {X : Type*} [PseudoMetricSpace X] (A : Set X) : X → ℝ → Prop
  | start {x : X} : x ∈ A → Cost A x 0
  | step {x y : X} {q : ℝ} : Cost A x q → Cost A y (q + dist x y ^ 2)

theorem cost_nonneg {X : Type*} [PseudoMetricSpace X] {A : Set X}
    {x : X} {q : ℝ} (h : Cost A x q) : 0 ≤ q := by
  induction h with
  | start _ => exact le_rfl
  | step _ ih => exact add_nonneg ih (sq_nonneg _)

theorem origin {X : Type*} [PseudoMetricSpace X] {A : Set X}
    {x : X} {q : ℝ} (h : Cost A x q) :
    ∃ a ∈ A, Cost ({a} : Set X) x q := by
  induction h with
  | @start a ha => exact ⟨a, ha, .start rfl⟩
  | step _ ih =>
    obtain ⟨a, ha, p⟩ := ih
    exact ⟨a, ha, p.step⟩

noncomputable def energy {X : Type*} [PseudoMetricSpace X] (A : Set X) (x : X) : ℝ :=
  sInf {q : ℝ | Cost A x q}

theorem energy_le_cost {X : Type*} [PseudoMetricSpace X] {A : Set X}
    {x : X} {q : ℝ} (h : Cost A x q) : energy A x ≤ q :=
  csInf_le (show BddBelow {s : ℝ | Cost A x s} from
    ⟨0, fun _ hs => cost_nonneg hs⟩) h

theorem le_energy {X : Type*} [PseudoMetricSpace X] {A : Set X} (hA : A.Nonempty)
    {x : X} {p : ℝ} (h : ∀ q, Cost A x q → p ≤ q) : p ≤ energy A x := by
  obtain ⟨a, ha⟩ := hA
  exact le_csInf (show {q : ℝ | Cost A x q}.Nonempty from
    ⟨_, Cost.step (x := a) (y := x) (Cost.start ha)⟩) h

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
        have h := (le_abs_self (G z - G p)).trans (hG z p)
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
      have U : M x ≤ e^2 := min_le_right .. 
      exact ⟨div_nonneg (M0 x) he.le, (div_le_iff₀ he).mpr (by simpa only [pow_two] using U)⟩
    · intro x hx
      have Z : M x = 0 := le_antisymm
        ((min_le_left ..).trans (energy_le_cost (Cost.start hx))) (M0 x)
      change M x / e = 0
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

-- For directed demands (p i,q i), this is the exact coloring problem
-- for full-height scale detectors. Both cross directions are enforced
-- by quantifying over ordered pairs i,j; self-conflicts are not omitted.
theorem detectors_iff_coloring {X I : Type*} [PseudoMetricSpace X]
    (p q : I → X) (e : ℝ) (he : 0 < e) (K : ℕ) :
    (∃ G : Fin K → X → ℝ,
      (∀ j x, 0 ≤ G j x ∧ G j x ≤ e) ∧
      (∀ j x y, |G j x - G j y| ≤ dist x y ^ 2 / e) ∧
      ∀ i, ∃ j, G j (p i) = 0 ∧ G j (q i) = e) ↔
    ∃ c : I → Fin K, ∀ i j, c i = c j → ∀ s,
      Cost ({p i} : Set X) (q j) s → e^2 ≤ s := by
  classical
  constructor
  · rintro ⟨G, bounds, lip, hit⟩
    choose c L R using hit
    refine ⟨c, fun i j h => ?_⟩
    have cut := (cut_iff ({p i} : Set X) {q j} ⟨p i,rfl⟩ e he).mp
      ⟨G (c i), bounds _, by simpa using L i, by simpa only [Set.mem_singleton_iff,
        forall_eq, h] using R j, lip _⟩
    exact cut _ rfl
  · rintro ⟨c, stable⟩
    let A (k : Fin K) := {x : X | ∃ i, c i = k ∧ p i = x}
    let B (k : Fin K) := {x : X | ∃ i, c i = k ∧ q i = x}
    have single (k : Fin K) :
        ∃ g : X → ℝ, (∀ x, 0 ≤ g x ∧ g x ≤ e) ∧
          (∀ x ∈ A k, g x = 0) ∧ (∀ x ∈ B k, g x = e) ∧
          ∀ x y, |g x - g y| ≤ dist x y ^ 2 / e := by
      by_cases ha : (A k).Nonempty
      · apply (cut_iff _ _ ha e he).mpr
        rintro _ ⟨j, hj, rfl⟩ s chain
        obtain ⟨_, ⟨i, hi, rfl⟩, hcost⟩ := origin chain
        exact stable i j (hi.trans hj.symm) s hcost
      · refine ⟨fun _ => 0, fun _ => ⟨le_rfl,he.le⟩, fun _ _ => rfl, ?_, ?_⟩
        · rintro _ ⟨i, hi, rfl⟩
          exact (ha ⟨p i, i, hi, rfl⟩).elim
        · intro x y
          simpa using div_nonneg (sq_nonneg (dist x y)) he.le
    choose G bounds L R lip using single
    exact ⟨G, bounds, lip, fun i =>
      ⟨c i, L _ _ ⟨i,rfl,rfl⟩, R _ _ ⟨i,rfl,rfl⟩⟩⟩

end SlabTrace.Energy
```
