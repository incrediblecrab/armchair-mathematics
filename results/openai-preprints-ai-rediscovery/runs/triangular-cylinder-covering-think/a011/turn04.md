```lean
noncomputable def railValue (f : ℝ × ℝ) (t : ℝ) : ℝ := f.1 + t * f.2

def railBefore (a b : ℝ) (f g : ℝ × ℝ) : Prop :=
  railValue f a ≤ railValue g a ∧ railValue f b ≤ railValue g b

private theorem railBefore_at {a b t : ℝ} {f g : ℝ × ℝ}
    (hab : a < b) (h : railBefore a b f g) (ht : t ∈ Icc a b) :
    railValue f t ≤ railValue g t := by
  have A := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h.1)
  have B := mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr h.2)
  by_contra! bad
  have C := mul_pos (sub_pos.mpr hab) (sub_pos.mpr bad)
  unfold railValue at A B C
  nlinarith only [A, B, C]

def railTrap (a b : ℝ) (f g : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Icc a b ∧ z.2 ∈ Icc (railValue f z.1) (railValue g z.1)}

private theorem railTrap_meas (a b : ℝ) (f g : ℝ × ℝ) :
    MeasurableSet (railTrap a b f g) := by
  have hf : Continuous (fun z : ℝ × ℝ => railValue f z.1) := by
    unfold railValue
    fun_prop
  have hg : Continuous (fun z : ℝ × ℝ => railValue g z.1) := by
    unfold railValue
    fun_prop
  exact (measurableSet_Icc.preimage measurable_fst).inter
    ((isClosed_le hf continuous_snd).measurableSet.inter
      (isClosed_le continuous_snd hg).measurableSet)

private theorem railWidth_integral (a b : ℝ) (f g : ℝ × ℝ) :
    (∫ t : ℝ in a..b, railValue g t - railValue f t) =
      (b-a) * (railValue g ((a+b)/2) - railValue f ((a+b)/2)) := by
  calc
    _ = (∫ t : ℝ in a..b, (g.1-f.1) + (g.2-f.2)*t^1) := by
      apply intervalIntegral.integral_congr
      intro t ht
      unfold railValue
      ring
    _ = _ := by
      simp (disch := apply Continuous.intervalIntegrable <;> fun_prop) only
        [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
         intervalIntegral.integral_const, smul_eq_mul, integral_pow] <;>
        norm_num [railValue] <;> ring

private theorem railTrap_price {a b : ℝ} (hab : a < b) {f g : ℝ × ℝ}
    (h : railBefore a b f g) :
    ((volume : Measure ℝ).prod volume) (railTrap a b f g) =
      ENNReal.ofReal ((b-a) * (railValue g ((a+b)/2) - railValue f ((a+b)/2))) := by
  have fiber (t : ℝ) : volume (Prod.mk t ⁻¹' railTrap a b f g) =
      (Icc a b).indicator (fun s => ENNReal.ofReal (railValue g s - railValue f s)) t := by
    by_cases ht : t ∈ Icc a b
    · have he : Prod.mk t ⁻¹' railTrap a b f g =
          Icc (railValue f t) (railValue g t) := by
        ext x
        simp [railTrap, ht]
      rw [he, Real.volume_Icc, Set.indicator_of_mem ht]
    · have he : Prod.mk t ⁻¹' railTrap a b f g = ∅ := by
        ext x
        simp [railTrap, ht]
      rw [he, measure_empty, Set.indicator_of_notMem ht]
  have hc : Continuous (fun t => railValue g t - railValue f t) := by
    unfold railValue
    fun_prop
  have hi := hc.continuousOn.integrableOn_Icc (a := a) (b := b)
  have hh : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Icc a b), t ∈ Icc a b :=
    ae_restrict_mem measurableSet_Icc
  have hnon : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Icc a b)]
      (fun t => railValue g t - railValue f t) := by
    filter_upwards [hh] with t ht
    exact sub_nonneg.mpr (railBefore_at hab h ht)
  rw [Measure.prod_apply (railTrap_meas a b f g)]
  simp_rw [fiber]
  rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal hi hnon,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le, railWidth_integral]

def chosenRails (a b : ℝ) (F : ℕ → ℝ × ℝ) (S : Finset ℕ) : Set (ℝ × ℝ) :=
  {z | ∃ i ∈ S, z ∈ railTrap a b (F i) (F (i+1))}

private theorem chosenRails_insert (a b : ℝ) (F : ℕ → ℝ × ℝ) (i : ℕ) (S : Finset ℕ) :
    chosenRails a b F (insert i S) = railTrap a b (F i) (F (i+1)) ∪ chosenRails a b F S := by
  ext z
  change (∃ j ∈ insert i S, z ∈ railTrap a b (F j) (F (j+1))) ↔
    z ∈ railTrap a b (F i) (F (i+1)) ∨ ∃ j ∈ S, z ∈ railTrap a b (F j) (F (j+1))
  simp only [Finset.mem_insert]
  constructor
  · rintro ⟨j, hj, hz⟩
    rcases hj with rfl | hj
    · exact Or.inl hz
    · exact Or.inr ⟨j, hj, hz⟩
  · rintro (hz | ⟨j, hj, hz⟩)
    · exact ⟨i, Or.inl rfl, hz⟩
    · exact ⟨j, Or.inr hj, hz⟩

private theorem chosenRails_price {a b : ℝ} (hab : a < b)
    (F : ℕ → ℝ × ℝ) (S : Finset ℕ)
    (h : ∀ i ∈ S, railBefore a b (F i) (F (i+1))) :
    MeasurableSet (chosenRails a b F S) ∧
    ((volume : Measure ℝ).prod volume) (chosenRails a b F S) ≤
      ∑ i ∈ S, ENNReal.ofReal ((b-a) *
        (railValue (F (i+1)) ((a+b)/2) - railValue (F i) ((a+b)/2))) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [chosenRails]
  | @insert i S hi ih =>
    have H := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    rw [chosenRails_insert, Finset.sum_insert hi]
    refine ⟨(railTrap_meas _ _ _ _).union H.1, (measure_union_le _ _).trans ?_⟩
    exact add_le_add (railTrap_price hab (h i (Finset.mem_insert_self i S))).le H.2

noncomputable def railSample (a b : ℝ) (f g : ℝ × ℝ) : ℝ :=
  (railValue f ((a+b)/2) + railValue g ((a+b)/2))/2

/-- Neither face of the translating window crosses the open grid bin. -/
def railAligned (a b : ℝ) (f g : ℝ × ℝ) (lo hi v : ℝ) : Prop :=
  (railBefore a b (lo,v) f ∨ railBefore a b g (lo,v)) ∧
  (railBefore a b (hi,v) f ∨ railBefore a b g (hi,v))

private theorem railSample_extends {a b t x lo hi v : ℝ} {f g : ℝ × ℝ}
    (hab : a < b)
    (hgap : railValue f ((a+b)/2) < railValue g ((a+b)/2))
    (align : railAligned a b f g lo hi v)
    (hit : railSample a b f g - ((a+b)/2)*v ∈ Icc lo hi)
    (ht : t ∈ Icc a b) (hx : x ∈ Icc (railValue f t) (railValue g t)) :
    x-t*v ∈ Icc lo hi := by
  have hm : (a+b)/2 ∈ Icc a b := ⟨by linarith, by linarith⟩
  obtain ⟨hlo, hhi⟩ := hit
  unfold railSample at hlo hhi
  have left : railBefore a b (lo,v) f := by
    rcases align.1 with H | H
    · exact H
    · exfalso
      have hh := railBefore_at hab H hm
      change railValue g ((a+b)/2) ≤ lo + ((a+b)/2)*v at hh
      linarith only [hgap, hh, hlo]
  have right : railBefore a b g (hi,v) := by
    rcases align.2 with H | H
    · exfalso
      have hh := railBefore_at hab H hm
      change hi + ((a+b)/2)*v ≤ railValue f ((a+b)/2) at hh
      linarith only [hgap, hh, hhi]
    · exact H
  have L := railBefore_at hab left ht
  have R := railBefore_at hab right ht
  change lo + t*v ≤ railValue f t at L
  change railValue g t ≤ hi + t*v at R
  exact ⟨by linarith only [L, hx.1], by linarith only [R, hx.2]⟩

private theorem rail_find_bin (F : ℕ → ℝ) (x : ℝ) (hx : F 0 ≤ x) :
    ∀ n : ℕ, 0 < n → x ≤ F n → ∃ i, i < n ∧ x ∈ Icc (F i) (F (i+1)) := by
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro hn he
    by_cases h : F n ≤ x
    · exact ⟨n, Nat.lt_succ_self _, h, he⟩
    · have hn' : 0 < n := by
        cases n with
        | zero => exact (h hx).elim
        | succ k => omega
      obtain ⟨i, hi, hi'⟩ := ih hn' (lt_of_not_ge h).le
      exact ⟨i, Nat.lt_trans hi (Nat.lt_succ_self _), hi'⟩

structure RailRepairWindow where
  xlo : ℝ
  xhi : ℝ
  ylo : ℝ
  yhi : ℝ
  vx : ℝ
  vy : ℝ

def RailRepairWindow.hits (r : RailRepairWindow) (t x y : ℝ) : Prop :=
  x-t*r.vx ∈ Icc r.xlo r.xhi ∧ y-t*r.vy ∈ Icc r.ylo r.yhi

/-- On a slab between wall crossings, solve just one finite row/column
cover at the midpoint. The *same* rows and columns give Borel rail bases
covering the whole closed slab together with the prescribed oblique
repairs. Midpoint widths price these bases without quadrature error.
No sampling or enlargement of the oblique bases is needed. -/
theorem midpoint_grid_onefold_rail_certificate
    {a b : ℝ} (hab : a < b) {n m k : ℕ} (hn : 0 < n) (hm : 0 < m)
    (X Y : ℕ → ℝ × ℝ) (S T : Finset ℕ) (R : Fin k → RailRepairWindow)
    (hs : ∀ i ∈ S, i < n) (hts : ∀ j ∈ T, j < m)
    (hx : ∀ i < n, railBefore a b (X i) (X (i+1)) ∧
      railValue (X i) ((a+b)/2) < railValue (X (i+1)) ((a+b)/2))
    (hy : ∀ j < m, railBefore a b (Y j) (Y (j+1)) ∧
      railValue (Y j) ((a+b)/2) < railValue (Y (j+1)) ((a+b)/2))
    (ax : ∀ r i, i < n → railAligned a b (X i) (X (i+1))
      (R r).xlo (R r).xhi (R r).vx)
    (ay : ∀ r j, j < m → railAligned a b (Y j) (Y (j+1))
      (R r).ylo (R r).yhi (R r).vy)
    (samples : ∀ i < n, ∀ j < m, i ∈ S ∨ j ∈ T ∨
      ∃ r, (R r).hits ((a+b)/2) (railSample a b (X i) (X (i+1)))
        (railSample a b (Y j) (Y (j+1)))) :
    let μ := (volume : Measure ℝ).prod volume
    (MeasurableSet (chosenRails a b X S) ∧ μ (chosenRails a b X S) ≤
      ∑ i ∈ S, ENNReal.ofReal ((b-a) *
        (railValue (X (i+1)) ((a+b)/2) - railValue (X i) ((a+b)/2)))) ∧
    (MeasurableSet (chosenRails a b Y T) ∧ μ (chosenRails a b Y T) ≤
      ∑ j ∈ T, ENNReal.ofReal ((b-a) *
        (railValue (Y (j+1)) ((a+b)/2) - railValue (Y j) ((a+b)/2)))) ∧
    ∀ t ∈ Icc a b, ∀ x ∈ Icc (railValue (X 0) t) (railValue (X n) t),
      ∀ y ∈ Icc (railValue (Y 0) t) (railValue (Y m) t),
        (t,x) ∈ chosenRails a b X S ∨ (t,y) ∈ chosenRails a b Y T ∨
          ∃ r, (R r).hits t x y := by
  dsimp only
  refine ⟨chosenRails_price hab X S (fun i hi => (hx i (hs i hi)).1),
    chosenRails_price hab Y T (fun j hj => (hy j (hts j hj)).1), ?_⟩
  intro t ht x hX y hY
  obtain ⟨i, hi, hxi⟩ := rail_find_bin (fun u => railValue (X u) t) x hX.1 n hn hX.2
  obtain ⟨j, hj, hyj⟩ := rail_find_bin (fun u => railValue (Y u) t) y hY.1 m hm hY.2
  rcases samples i hi j hj with hS | hT | ⟨r, hr⟩
  · exact Or.inl ⟨i, hS, ht, hxi⟩
  · exact Or.inr (Or.inl ⟨j, hT, ht, hyj⟩)
  · exact Or.inr (Or.inr ⟨r,
      railSample_extends hab (hx i hi).2 (ax r i hi) hr.1 ht hxi,
      railSample_extends hab (hy j hj).2 (ay r j hj) hr.2 ht hyj⟩)
```
