```lean
theorem quantized_gap_band_chart
    {X I : Type*} [PseudoMetricSpace X]
    (r R D : ℝ) (hr : 0 < r) (hrR : r ≤ R) (hD : 1 ≤ D)
    (lo_gap : ∀ x y : X, dist x y < r → dist x y ≤ r / 8)
    (hi_gap : ∀ x y : X, dist x y ≤ 2 * R → dist x y ≤ R)
    (g : X → I → X → ℝ)
    (upper : ∀ o i x y, dist x o ≤ R → dist y o ≤ R →
      |g o i x - g o i y| ≤ D * dist x y)
    (detect : ∀ o x y, dist x o ≤ R → dist y o ≤ R → r ≤ dist x y →
      ∃ i, dist x y ≤ |g o i x - g o i y|) :
    ∃ F : I → X → ℝ,
      (∀ i x, ∃ z : ℤ, F i x = (z : ℝ) * (r / 8)) ∧
      (∀ x y, dist x y < r → ∀ i, F i x = F i y) ∧
      (∀ i x y, |F i x - F i y| ≤ 3 * D * min R (dist x y)) ∧
      ∀ x y, r ≤ dist x y → dist x y ≤ R →
        ∃ i, dist x y / 2 ≤ |F i x - F i y| := by
  classical
  have cluster (L : ℝ) (hL : 0 ≤ L)
      (closed : ∀ x y : X, dist x y ≤ L + L → dist x y ≤ L) :
      ∃ p : X → X, (∀ x, dist (p x) x ≤ L) ∧
        ∀ x y, dist x y ≤ L → p x = p y := by
    let B (x : X) : Set X := {z | dist z x ≤ L}
    have inhabited (x : X) : (B x).Nonempty := ⟨x, by simpa [B] using hL⟩
    let pick (A : {s : Set X // s.Nonempty}) : X := A.property.choose
    refine ⟨fun x => pick ⟨B x, inhabited x⟩, fun x => (inhabited x).choose_spec, ?_⟩
    intro x y hxy
    apply congrArg pick
    apply Subtype.ext
    change B x = B y
    ext z
    change (dist z x ≤ L) ↔ (dist z y ≤ L)
    have hyx : dist y x ≤ L := by rwa [dist_comm]
    exact ⟨fun h => closed z y ((dist_triangle z x y).trans (add_le_add h hxy)),
      fun h => closed z x ((dist_triangle z y x).trans (add_le_add h hyx))⟩
  let η := r / 8
  have hη : 0 < η := by dsimp [η]; positivity
  have hrη : 8 * η = r := by dsimp [η]; ring
  have hR : 0 ≤ R := hr.le.trans hrR
  have hD₀ : 0 ≤ D := by linarith
  obtain ⟨p, hp, ep⟩ := cluster η hη.le
    (fun x y h => lo_gap x y (by linarith only [h, hrη, hη]))
  obtain ⟨q, hq, eqc⟩ := cluster R hR
    (fun x y h => hi_gap x y (by linarith only [h]))
  have mem (x : X) : dist (p x) (q x) ≤ R := by
    apply hi_gap
    have hx := hq x
    rw [dist_comm] at hx
    linarith only [dist_triangle (p x) x (q x), hp x, hx, hrη, hrR, hη]
  have perturb (x y : X) :
      dist (p x) (p y) ≤ dist x y + 2 * η ∧
      dist x y ≤ dist (p x) (p y) + 2 * η := by
    have hx := hp x
    have hy := hp y
    rw [dist_comm] at hx hy
    constructor
    · linarith only [hp x, hy, dist_triangle (p x) x (p y), dist_triangle x y (p y)]
    · linarith only [hx, hp y, dist_triangle x (p x) y, dist_triangle (p x) (p y) y]
  let raw (i : I) (x : X) := g (q x) i (p x) - g (q x) i (q x)
  have raw_bound (i : I) (x : X) : |raw i x| ≤ D * R :=
    (upper (q x) i (p x) (q x) (mem x) (by simpa using hR)).trans
      (mul_le_mul_of_nonneg_left (mem x) hD₀)
  have raw_diff (i : I) (x y : X) (e : q x = q y) :
      raw i x - raw i y = g (q x) i (p x) - g (q x) i (p y) := by
    dsimp only [raw]
    rw [← e]
    ring
  let Q (s : ℝ) := (⌊s / η⌋ : ℝ) * η
  have cell (s : ℝ) : Q s ≤ s ∧ s < Q s + η := by
    have h := (div_lt_iff₀ hη).mp (Int.lt_floor_add_one (s / η))
    dsimp only [Q]
    exact ⟨(le_div_iff₀ hη).mp (Int.floor_le (s / η)), by linarith only [h]⟩
  let F (i : I) (x : X) := Q (raw i x)
  have error (i : I) (x y : X) :
      |F i x - F i y| ≤ |raw i x - raw i y| + η ∧
      |raw i x - raw i y| ≤ |F i x - F i y| + η := by
    have hx : F i x ≤ raw i x ∧ raw i x < F i x + η := cell _
    have hy : F i y ≤ raw i y ∧ raw i y < F i y + η := cell _
    constructor <;> apply abs_le.mpr <;> constructor <;>
      linarith only [hx.1, hx.2, hy.1, hy.2,
        neg_abs_le (raw i x - raw i y), le_abs_self (raw i x - raw i y),
        neg_abs_le (F i x - F i y), le_abs_self (F i x - F i y)]
  have flat (x y : X) (h : dist x y < r) (i : I) : F i x = F i y := by
    simp only [F, raw, ep x y (lo_gap x y h), eqc x y (h.le.trans hrR)]
  refine ⟨F, fun i x => ⟨⌊raw i x / η⌋, rfl⟩, flat, ?_, ?_⟩
  · intro i x y
    by_cases h : dist x y ≤ R
    · rw [min_eq_right h]
      by_cases hs : dist x y < r
      · rw [flat x y hs i, sub_self, abs_zero]
        positivity
      have hs' : r ≤ dist x y := le_of_not_gt hs
      have e := eqc x y h
      have hy : dist (p y) (q x) ≤ R := by rw [e]; exact mem y
      have u := upper (q x) i (p x) (p y) (mem x) hy
      have w := (error i x y).1
      rw [raw_diff i x y e] at w
      have hd : dist (p x) (p y) ≤ 2 * dist x y := by
        linarith only [(perturb x y).1, hs', hrη, hη]
      have hd' := mul_le_mul_of_nonneg_left hd hD₀
      have hd'' : dist x y ≤ D * dist x y := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hD (dist_nonneg : 0 ≤ dist x y)
      linarith only [w, u, hd', hd'', hs', hrη, hη]
    · rw [min_eq_left (le_of_not_ge h)]
      have hx := abs_le.mp (raw_bound i x)
      have hy := abs_le.mp (raw_bound i y)
      have hb : |raw i x - raw i y| ≤ 2 * (D * R) :=
        abs_le.mpr ⟨by linarith only [hx.1, hy.2], by linarith only [hx.2, hy.1]⟩
      have hDR : R ≤ D * R := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hD hR
      linarith only [(error i x y).1, hb, hDR, hrR, hrη, hη]
  · intro x y hl hu
    have e := eqc x y hu
    have hy : dist (p y) (q x) ≤ R := by rw [e]; exact mem y
    have hl' : r ≤ dist (p x) (p y) := by
      by_contra! h
      have hs : dist (p x) (p y) ≤ η := lo_gap _ _ h
      linarith only [hs, (perturb x y).2, hl, hrη, hη]
    obtain ⟨i, hi⟩ := detect (q x) (p x) (p y) (mem x) hy hl'
    refine ⟨i, ?_⟩
    have w := (error i x y).2
    rw [raw_diff i x y e] at w
    have bound : dist x y ≤ (|F i x - F i y| + η) + 2 * η :=
      (perturb x y).2.trans (add_le_add (hi.trans w) (le_refl (2 * η)))
    linarith only [bound, hl, hrη, hη]
```
