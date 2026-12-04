```lean
open scoped ENNReal

namespace LatticeLineCut

noncomputable section

abbrev Plane := ℝ × ℝ
abbrev Site := (ℤ × ℤ) × ℤ

def window : Set Plane := Ico 0 1 ×ˢ Ico 0 1

def grid (g : ℤ × ℤ) : Plane := ((g.1 : ℝ), (g.2 : ℝ))

private theorem window_meas : MeasurableSet window :=
  measurableSet_Ico.prod measurableSet_Ico

private def mark (B : Set Plane) (d : Plane) (g : ℤ × ℤ) : Set Plane :=
  window ∩ (fun x : Plane => x + (grid g + d)) ⁻¹' B

private def tile (B : Set Plane) (d : Plane) (g : ℤ × ℤ) : Set Plane :=
  ((fun x : Plane => x - (grid g + d)) ⁻¹' window) ∩ B

private theorem mark_meas {B : Set Plane} (hB : MeasurableSet B)
    (d : Plane) (g : ℤ × ℤ) : MeasurableSet (mark B d g) :=
  window_meas.inter (hB.preimage (by fun_prop))

private theorem tile_meas {B : Set Plane} (hB : MeasurableSet B)
    (d : Plane) (g : ℤ × ℤ) : MeasurableSet (tile B d g) :=
  (window_meas.preimage (by fun_prop)).inter hB

private theorem mark_mass {B : Set Plane} (hB : MeasurableSet B)
    (d : Plane) (g : ℤ × ℤ) :
    volume (mark B d g) = volume (tile B d g) := by
  let c := grid g + d
  have he : mark B d g = (fun x : Plane => x + c) ⁻¹' tile B d g := by
    ext x
    change (x ∈ window ∧ x+c ∈ B) ↔ ((x+c)-c ∈ window ∧ x+c ∈ B)
    simp
  have hp : MeasurePreserving (fun x : Plane => x+c) volume volume := by
    first
    | exact measurePreserving_add_right volume c
    | exact measurePreserving_add_right (μ := volume) c
    | exact?
  rw [he]
  have H := congrArg (fun μ : Measure Plane => μ (tile B d g)) hp.map_eq
  simpa only [Measure.map_apply hp.measurable (tile_meas hB d g)] using H

private theorem same_column {a b : ℤ} {x d : ℝ}
    (ha : x - ((a : ℝ)+d) ∈ Ico 0 1)
    (hb : x - ((b : ℝ)+d) ∈ Ico 0 1) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · have H : (a : ℝ)+1 ≤ (b : ℝ) := by
      exact_mod_cast (show a+1 ≤ b by omega)
    linarith only [ha.2,hb.1,H]
  · exact h
  · have H : (b : ℝ)+1 ≤ (a : ℝ) := by
      exact_mod_cast (show b+1 ≤ a by omega)
    linarith only [hb.2,ha.1,H]

private theorem chart_mass {B : Set Plane} (hB : MeasurableSet B)
    (d : Plane) (G : Finset (ℤ × ℤ)) :
    (∑ g ∈ G, volume (mark B d g)) ≤ volume B := by
  classical
  have hd : (↑G : Set (ℤ × ℤ)).PairwiseDisjoint (tile B d) := by
    intro a _ b _ hab
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hab (Prod.ext (same_column (x := x.1) (d := d.1) hx.1.1 hy.1.1)
      (same_column (x := x.2) (d := d.2) hx.1.2 hy.1.2))
  calc
    _ = ∑ g ∈ G, volume (tile B d g) :=
      Finset.sum_congr rfl fun g _ => mark_mass hB d g
    _ = volume (⋃ g ∈ G, tile B d g) := by
      symm
      have hm : ∀ g ∈ G, MeasurableSet (tile B d g) := fun g _ => tile_meas hB d g
      first
      | exact measure_biUnion_finset hd hm
      | exact measure_biUnion_finset G hd hm
      | apply measure_biUnion_finset <;> assumption
    _ ≤ volume B := by
      apply measure_mono
      intro x hx
      obtain ⟨g,hg⟩ := Set.mem_iUnion.mp hx
      obtain ⟨_,h⟩ := Set.mem_iUnion.mp hg
      exact h.2

private theorem meas_sum {T : Type*} (G : Finset T) (f : T → Plane → ℝ≥0∞)
    (hf : ∀ a, Measurable (f a)) : Measurable (fun t => ∑ a ∈ G, f a t) := by
  classical
  induction G using Finset.induction_on with
  | empty => simpa using (measurable_const : Measurable (fun _ : Plane => (0 : ℝ≥0∞)))
  | insert a G ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a).add ih

private theorem integral_sum {T : Type*} (G : Finset T) (f : T → Plane → ℝ≥0∞)
    (hf : ∀ a, Measurable (f a)) :
    (∫⁻ t, ∑ a ∈ G, f a t) = ∑ a ∈ G, ∫⁻ t, f a t := by
  classical
  induction G using Finset.induction_on with
  | empty => simp
  | insert a G ha ih =>
    simp only [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a), ih]

/-- A common planar shift transfers an integral line-cover cut, not just a
fractional packing. The active sites and the certified cut may depend on the
shift. Distinct residue charts need not have disjoint footprints. -/
theorem chart_cut {J : Type*} (S : Finset J) {m : ℕ} (k : Fin m → ℕ)
    (r : ∀ i, J → Fin (k i)) (g : Fin m → J → ℤ × ℤ)
    (off : ∀ i, Fin (k i) → Plane) (active : Plane → Set J)
    (B : Fin m → Set Plane) (hB : ∀ i, MeasurableSet (B i))
    (w : Fin m → ℝ≥0∞) (L : Plane → ℝ≥0∞)
    (hcov : ∀ t ∈ window, ∀ j ∈ S, j ∈ active t →
      ∃ i, t + (grid (g i j) + off i (r i j)) ∈ B i)
    (hcut : ∀ t ∈ window, ∀ A : (∀ i : Fin m, Fin (k i) → Finset (ℤ × ℤ)),
      (∀ j ∈ S, j ∈ active t → ∃ i, g i j ∈ A i (r i j)) →
      L t ≤ ∑ i, ∑ s : Fin (k i), ((A i s).card : ℝ≥0∞) * w i) :
    (∫⁻ t in window, L t) ≤ ∑ i, (k i : ℝ≥0∞) * (w i * volume (B i)) := by
  classical
  let G (i : Fin m) := S.image (g i)
  let f (i : Fin m) (s : Fin (k i)) (z : ℤ × ℤ) :=
    (mark (B i) (off i s) z).indicator (fun _ => w i)
  have hf (i : Fin m) (s : Fin (k i)) (z : ℤ × ℤ) : Measurable (f i s z) :=
    measurable_const.indicator (mark_meas (hB i) _ _)
  have hF (i : Fin m) (s : Fin (k i)) :
      Measurable (fun t => ∑ z ∈ G i, f i s z t) :=
    meas_sum _ _ (hf i s)
  have hp (t : Plane) : window.indicator L t ≤
      ∑ i, ∑ s : Fin (k i), ∑ z ∈ G i, f i s z t := by
    by_cases ht : t ∈ window
    · rw [Set.indicator_of_mem ht]
      let A (i : Fin m) (s : Fin (k i)) :=
        (G i).filter (fun z => t ∈ mark (B i) (off i s) z)
      have hA (j : J) (hj : j ∈ S) (hj' : j ∈ active t) :
          ∃ i, g i j ∈ A i (r i j) := by
        obtain ⟨i,hi⟩ := hcov t ht j hj hj'
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hj,ht,hi⟩⟩
      have he (i : Fin m) (s : Fin (k i)) :
          ((A i s).card : ℝ≥0∞) * w i = ∑ z ∈ G i, f i s z t := by
        calc
          _ = ∑ _z ∈ A i s, w i := by simp [nsmul_eq_mul]
          _ = _ := by
            simp only [A, Finset.sum_filter]
            all_goals
              apply Finset.sum_congr rfl
              intro z _
              by_cases hz : t ∈ mark (B i) (off i s) z <;> simp [f,hz]
      simpa only [he] using hcut t ht A hA
    · simp [ht]
  calc
    (∫⁻ t in window, L t) = ∫⁻ t, window.indicator L t := by
      rw [lintegral_indicator window_meas]
    _ ≤ ∫⁻ t, ∑ i, ∑ s : Fin (k i), ∑ z ∈ G i, f i s z t :=
      lintegral_mono hp
    _ = ∑ i, ∑ s : Fin (k i), ∑ z ∈ G i, ∫⁻ t, f i s z t := by
      rw [integral_sum Finset.univ
        (fun i t => ∑ s : Fin (k i), ∑ z ∈ G i, f i s z t)
        (fun i => meas_sum _ _ (hF i))]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_sum Finset.univ (fun s t => ∑ z ∈ G i, f i s z t) (hF i)]
      exact Finset.sum_congr rfl fun s _ => integral_sum _ _ (hf i s)
    _ ≤ ∑ i, ∑ _s : Fin (k i), w i * volume (B i) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro s _
      calc
        _ = ∑ z ∈ G i, w i * volume (mark (B i) (off i s) z) := by
          apply Finset.sum_congr rfl
          intro z _
          simp [f, lintegral_indicator (mark_meas (hB i) (off i s) z)]
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_left' (chart_mass (hB i) (off i s) (G i)) _
    _ = _ := by simp [nsmul_eq_mul]

def layer (k : ℕ) (hk : 0 < k) (p : Site) : Fin k :=
  ⟨(p.2 % (k : ℤ)).toNat, by
    have h : (0 : ℤ) < k := by exact_mod_cast hk
    have h₁ := Int.emod_nonneg p.2 h.ne'
    have h₂ := Int.emod_lt_of_pos p.2 h
    omega⟩

def column (b : ℤ × ℤ) (k : ℕ) (p : Site) : ℤ × ℤ :=
  (p.1.1 - (p.2 / (k : ℤ))*b.1, p.1.2 - (p.2 / (k : ℤ))*b.2)

def foot (b : ℤ × ℤ) (k : ℕ) (p : Site) : Plane :=
  ((p.1.1 : ℝ) - (p.2 : ℝ)/(k : ℝ)*(b.1 : ℝ),
   (p.1.2 : ℝ) - (p.2 : ℝ)/(k : ℝ)*(b.2 : ℝ))

private def drift (b : ℤ × ℤ) (k : ℕ) (s : Fin k) : Plane :=
  (-((s.val : ℝ)/(k : ℝ))*(b.1 : ℝ), -((s.val : ℝ)/(k : ℝ))*(b.2 : ℝ))

private theorem split_foot (b : ℤ × ℤ) (k : ℕ) (hk : 0 < k) (p : Site) :
    foot b k p = grid (column b k p) + drift b k (layer k hk p) := by
  have h : (0 : ℤ) < k := by exact_mod_cast hk
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hr : ((layer k hk p).val : ℝ) = ((p.2 % (k : ℤ) : ℤ) : ℝ) := by
    change (((p.2 % (k : ℤ)).toNat : ℕ) : ℝ) = _
    exact_mod_cast Int.toNat_of_nonneg (Int.emod_nonneg p.2 h.ne')
  have H : ((p.2 % (k : ℤ) : ℤ) : ℝ) +
      (k : ℝ)*((p.2 / (k : ℤ) : ℤ) : ℝ) = (p.2 : ℝ) := by
    exact_mod_cast Int.emod_add_mul_ediv p.2 (k : ℤ)
  have he : (p.2 : ℝ)/(k : ℝ) =
      ((p.2 / (k : ℤ) : ℤ) : ℝ) + ((layer k hk p).val : ℝ)/(k : ℝ) := by
    rw [hr, div_eq_iff hkR, add_mul, div_mul_cancel₀ _ hkR]
    nlinarith only [H]
  have coord (x y : ℤ) :
      (x : ℝ) - (p.2 : ℝ)/(k : ℝ)*(y : ℝ) =
        ((x - (p.2 / (k : ℤ))*y : ℤ) : ℝ) +
        (-(((layer k hk p).val : ℝ)/(k : ℝ)))*(y : ℝ) := by
    push_cast
    rw [he]
    ring
  exact Prod.ext (coord _ _) (coord _ _)

/-- For axes with integer generators `(b₁,b₂,k)`, `k>0`, the horizontal
intercepts of a translated site's lines are `t + foot b k p`. Each axis costs
exactly `k` charts in the transfer bound, regardless of its horizontal slope.
Taking `w` reciprocal to the generator length gives the perpendicular-area
factor `k / length` on horizontal footprints. -/
theorem integer_axis_shift_cut (S : Finset Site) {m : ℕ}
    (b : Fin m → ℤ × ℤ) (k : Fin m → ℕ) (hk : ∀ i, 0 < k i)
    (active : Plane → Set Site) (B : Fin m → Set Plane)
    (hB : ∀ i, MeasurableSet (B i)) (w : Fin m → ℝ≥0∞) (L : Plane → ℝ≥0∞)
    (hcov : ∀ t ∈ window, ∀ p ∈ S, p ∈ active t →
      ∃ i, t + foot (b i) (k i) p ∈ B i)
    (hcut : ∀ t ∈ window, ∀ A : (∀ i : Fin m, Fin (k i) → Finset (ℤ × ℤ)),
      (∀ p ∈ S, p ∈ active t →
        ∃ i, column (b i) (k i) p ∈ A i (layer (k i) (hk i) p)) →
      L t ≤ ∑ i, ∑ s : Fin (k i), ((A i s).card : ℝ≥0∞) * w i) :
    (∫⁻ t in window, L t) ≤ ∑ i, (k i : ℝ≥0∞) * (w i * volume (B i)) := by
  apply chart_cut S k (fun i => layer (k i) (hk i))
    (fun i => column (b i) (k i)) (fun i => drift (b i) (k i))
    active B hB w L _ hcut
  intro t ht p hp ha
  obtain ⟨i,hi⟩ := hcov t ht p hp ha
  exact ⟨i, (split_foot (b i) (k i) (hk i) p) ▸ hi⟩

end
end LatticeLineCut
```
