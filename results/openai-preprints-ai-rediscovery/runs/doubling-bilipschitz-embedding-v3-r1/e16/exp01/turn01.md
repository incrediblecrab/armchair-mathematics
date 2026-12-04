```lean
namespace SlabTrace

-- One copy of a vertex bump for each temporally connected component of its support.
def Near (t u : X → ℝ) (r : ℝ) (x y : X) : Prop :=
  0 < u x ∧ 0 < u y ∧ |t x - t y| < r

noncomputable def gate (t u : X → ℝ) (r : ℝ) (seed x : X) : ℝ := by
  classical
  exact if Relation.ReflTransGen (Near t u r) seed x then u x else 0

theorem gate_bounds (t u : X → ℝ) (r : ℝ) (seed x : X) (hx : 0 ≤ u x) :
    0 ≤ gate t u r seed x ∧ gate t u r seed x ≤ u x := by
  classical
  unfold gate
  split_ifs <;> simp [hx]

theorem gate_short (t u : X → ℝ) (r : ℝ) (seed x y : X)
    (hx : 0 ≤ u x) (hy : 0 ≤ u y) (ht : |t x - t y| < r) :
    |gate t u r seed x - gate t u r seed y| ≤ |u x - u y| := by
  classical
  obtain ⟨lx, ux⟩ := gate_bounds t u r seed x hx
  obtain ⟨ly, uy⟩ := gate_bounds t u r seed y hy
  by_cases px : 0 < u x
  · by_cases py : 0 < u y
    · have hxy : Near t u r x y := ⟨px, py, ht⟩
      have hyx : Near t u r y x := ⟨py, px, by rwa [abs_sub_comm]⟩
      have eqc : Relation.ReflTransGen (Near t u r) seed x ↔
          Relation.ReflTransGen (Near t u r) seed y :=
        ⟨fun h => h.tail hxy, fun h => h.tail hyx⟩
      by_cases h : Relation.ReflTransGen (Near t u r) seed x
      · simp [gate, h, eqc.mp h]
      · simp [gate, h, fun h' => h (eqc.mpr h')]
    · have zy : u y = 0 := le_antisymm (le_of_not_gt py) hy
      have gy : gate t u r seed y = 0 := le_antisymm (uy.trans zy.le) ly
      simpa only [zy, gy, sub_zero, abs_of_nonneg lx, abs_of_nonneg hx] using ux
  · have zx : u x = 0 := le_antisymm (le_of_not_gt px) hx
    have gx : gate t u r seed x = 0 := le_antisymm (ux.trans zx.le) lx
    simpa only [zx, gx, zero_sub, abs_neg, abs_of_nonneg ly, abs_of_nonneg hy] using uy

-- The maximum over a color class inherits the short-step estimate,
-- regardless of how its traces were colored.
theorem color_max_short {I X : Type*} (F : I → X → ℝ) (winner : X → I)
    (hw : ∀ i x, F i x ≤ F (winner x) x) (x y : X) (B : ℝ)
    (h : ∀ i, |F i x - F i y| ≤ B) :
    |F (winner x) x - F (winner y) y| ≤ B := by
  have hx := (abs_le.mp (h (winner x))).2
  have hy := (abs_le.mp (h (winner y))).1
  exact abs_le.mpr ⟨by linarith [hw (winner y) x], by linarith [hw (winner x) y]⟩

theorem trace_sum_lipschitz {X : Type*} [PseudoMetricSpace X]
    (t : X → ℝ) (ht : ∀ x y, |t x - t y| ≤ dist x y)
    (vSq : X → X → ℝ) (hv : ∀ x y, vSq x y ≤ (dist x y)^2)
    (n : ℕ) (r : ℕ → ℝ) (hr : ∀ i, 0 < r i) (hd : ∀ i, r (i+1) = 2*r i)
    (G : ℕ → X → ℝ) (hG : ∀ i x, 0 ≤ G i x ∧ G i x ≤ r i)
    (short : ∀ i x y, |t x - t y| < r i → |G i x - G i y| ≤ vSq x y / r i) :
    ∀ x y, |(∑ i ∈ Finset.range n, G i x) - (∑ i ∈ Finset.range n, G i y)|
      ≤ 3 * dist x y := by
  have osc (i : ℕ) (x y : X) : |G i x - G i y| ≤ r i := by
    obtain ⟨lx, ux⟩ := hG i x
    obtain ⟨ly, uy⟩ := hG i y
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  apply route_dyadic_scalar_glue n r hr hd G (fun i _ x y => osc i x y)
  intro i _ x y
  by_cases h : |t x - t y| < r i
  · exact (short i x y h).trans (div_le_div_of_nonneg_right (hv x y) (hr i).le)
  · have H := (le_of_not_gt h).trans (ht x y)
    apply (osc i x y).trans
    apply (le_div_iff₀ (hr i)).mpr
    simpa only [pow_two] using mul_self_le_mul_self (hr i).le H

end SlabTrace
```
