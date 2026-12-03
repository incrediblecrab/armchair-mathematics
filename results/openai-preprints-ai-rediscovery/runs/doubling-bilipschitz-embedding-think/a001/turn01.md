```lean
-- A route earns the length of each directed demand and pays D times
-- the distance for each jump between demands, including the end jumps.
def demandRouteValue {X : Type*} [PseudoMetricSpace X] {E : Set (X × X)}
    (D : ℝ) (z : X) : List E → X → ℝ
  | [], x => -(D * dist x z)
  | e :: l, x => dist e.val.1 e.val.2 - D * dist x e.val.1 +
      demandRouteValue D z l e.val.2

-- On n points each cycle test has at most n demands: their sources
-- must be distinct. There are no real-valued chart variables in the test.
def SimpleDemandCover (X : Type*) [PseudoMetricSpace X] (k : ℕ) (D : ℝ) : Prop :=
  ∃ E : Fin k → Set (X × X),
    (∀ x y : X, ∃ i, (x, y) ∈ E i ∨ (y, x) ∈ E i) ∧
    ∀ i (z : X) (l : List (E i)), (l.map (fun e => e.val.1)).Nodup →
      demandRouteValue D z l z ≤ 0

private theorem demand_move_start {X : Type*} [PseudoMetricSpace X]
    {E : Set (X × X)} (D : ℝ) (hD : 0 ≤ D) (z : X) (l : List E) (x y : X) :
    demandRouteValue D z l x ≤ demandRouteValue D z l y + D * dist x y := by
  have tri (p : X) : D * dist y p ≤ D * dist x y + D * dist x p := by
    simpa only [dist_comm y x, mul_add] using
      mul_le_mul_of_nonneg_left (dist_triangle y x p) hD
  cases l with
  | nil => simp only [demandRouteValue]; linarith only [tri z]
  | cons e l => simp only [demandRouteValue]; linarith only [tri e.val.1]

private theorem demand_splice {X : Type*} [PseudoMetricSpace X]
    {E : Set (X × X)} (D : ℝ) (z x : X) (p : List E) (b : E) (q : List E) :
    demandRouteValue D z (p ++ b :: q) x =
      demandRouteValue D b.val.1 p x +
        (dist b.val.1 b.val.2 + demandRouteValue D z q b.val.2) := by
  induction p generalizing x with
  | nil => simp only [List.nil_append, demandRouteValue] <;> ring
  | cons e p ih =>
    simp only [List.cons_append, demandRouteValue, ih] <;> ring

private theorem demand_split_key {I X : Type*} (s : I → X) (v : X)
    (l : List I) (hn : (l.map s).Nodup) (hv : v ∈ l.map s) :
    ∃ (p : List I) (b : I) (q : List I), l = p ++ b :: q ∧ s b = v ∧
      (v :: p.map s).Nodup ∧ ((b :: q).map s).Nodup := by
  induction l with
  | nil => simp at hv
  | cons b l ih =>
    simp only [List.map_cons] at hn hv
    obtain ⟨hb, hl⟩ := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hv with h | hv
    · exact ⟨[], b, l, rfl, h.symm, by simp, hn⟩
    · obtain ⟨p, d, q, he, hd, hp, hq⟩ := ih hl hv
      subst l
      have hbv : v ≠ s b := fun h => hb (h ▸ hv)
      have hbp : s b ∉ p.map s := by
        intro h
        apply hb
        rw [List.map_append, List.mem_append]
        exact Or.inl h
      obtain ⟨hvp, hpn⟩ := List.nodup_cons.mp hp
      refine ⟨b :: p, d, q, rfl, hd, ?_, hq⟩
      exact List.nodup_cons.mpr
        ⟨fun h => (List.mem_cons.mp h).elim hbv hvp, List.nodup_cons.mpr ⟨hbp, hpn⟩⟩

private theorem demand_potential {X : Type*} [PseudoMetricSpace X]
    {E : Set (X × X)} (D : ℝ) (hD : 0 ≤ D) (o : X)
    (hc : ∀ z (l : List E), (l.map (fun e => e.val.1)).Nodup →
      demandRouteValue D z l z ≤ 0) :
    ∃ g : X → ℝ, (∀ x y, g x - g y ≤ D * dist x y) ∧
      ∀ e : E, dist e.val.1 e.val.2 ≤ g e.val.1 - g e.val.2 := by
  classical
  let src (e : E) := e.val.1
  let V (x : X) : Set ℝ := {t | ∃ l : List E, (l.map src).Nodup ∧
    t = demandRouteValue D o l x}
  have ne (x : X) : (V x).Nonempty := ⟨_, ([] : List E), by simp, rfl⟩
  have bd (x : X) : BddAbove (V x) := by
    refine ⟨D * dist x o, ?_⟩
    rintro t ⟨l, hl, rfl⟩
    linarith only [demand_move_start D hD o l x o, hc o l hl]
  let g (x : X) := sSup (V x)
  have path (x : X) (l : List E) (hl : (l.map src).Nodup) :
      demandRouteValue D o l x ≤ g x :=
    le_csSup (bd x) (show demandRouteValue D o l x ∈ V x from ⟨l, hl, rfl⟩)
  refine ⟨g, ?_, ?_⟩
  · intro x y
    have H : g x ≤ g y + D * dist x y := by
      apply csSup_le (ne x)
      rintro t ⟨l, hl, rfl⟩
      exact (demand_move_start D hD o l x y).trans (add_le_add_right (path y l hl) _)
    linarith only [H]
  · intro e
    have H : g e.val.2 ≤ g e.val.1 - dist e.val.1 e.val.2 := by
      apply csSup_le (ne _)
      rintro t ⟨l, hl, rfl⟩
      by_cases he : src e ∈ l.map src
      · obtain ⟨p, b, q, rfl, hbe, hp, hq⟩ := demand_split_key src (src e) l hl he
        have hs : b.val.1 = e.val.1 := hbe
        have loop := hc e.val.1 (e :: p) hp
        have tail := path e.val.1 (b :: q) hq
        simp only [demandRouteValue, hs, dist_self, mul_zero, sub_zero] at loop tail
        rw [demand_splice, hs]
        linarith only [loop, tail]
      · have tail := path e.val.1 (e :: l) (List.nodup_cons.mpr ⟨he, hl⟩)
        simp only [demandRouteValue, dist_self, mul_zero, sub_zero] at tail
        linarith only [tail]
    linarith only [H]

private theorem demand_l2_sq {k : ℕ} (u v : EuclideanSpace ℝ (Fin k)) :
    dist u v ^ 2 = ∑ i, dist (u i) (v i) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt] <;> positivity

private theorem demand_coord_le {k : ℕ} (u v : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    dist (u i) (v i) ≤ dist u v := by
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  rw [demand_l2_sq]
  exact Finset.single_le_sum (f := fun j : Fin k => dist (u j) (v j) ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)

private theorem demand_l2_le {k : ℕ} (u v : EuclideanSpace ℝ (Fin k)) (t : ℝ)
    (ht : 0 ≤ t) (h : ∀ i, dist (u i) (v i) ≤ t) :
    dist u v ≤ Real.sqrt (k : ℝ) * t := by
  apply (sq_le_sq₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg _) ht)).mp
  rw [demand_l2_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
  calc
    ∑ i, dist (u i) (v i) ^ 2 ≤ ∑ _i : Fin k, t ^ 2 :=
      Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ dist_nonneg (h i) 2)
    _ = _ := by simp [nsmul_eq_mul]

theorem simple_demand_dimension_test (S : Set RealL2) (k : ℕ) (hk : 0 < k)
    (D : ℝ) (hD : 1 ≤ D) :
    let chart (B : ℝ) := ∃ f : S → EuclideanSpace ℝ (Fin k), ∀ x y : S,
      dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ B * dist x y
    (chart D → SimpleDemandCover S k (Real.sqrt (k : ℝ) * D)) ∧
      (SimpleDemandCover S k D → chart (Real.sqrt (k : ℝ) * D)) := by
  classical
  let σ := Real.sqrt (k : ℝ)
  have hσ : 0 ≤ σ := Real.sqrt_nonneg _
  constructor
  · rintro ⟨f, hf⟩
    let g (i : Fin k) (x : S) := σ * (f x) i
    let E (i : Fin k) : Set (S × S) := {p | dist p.1 p.2 ≤ g i p.1 - g i p.2}
    have lip (i : Fin k) (x y : S) : g i x - g i y ≤ (σ * D) * dist x y := by
      dsimp only [g]
      rw [← mul_sub]
      have h : (f x) i - (f y) i ≤ dist ((f x) i) ((f y) i) := by
        rw [Real.dist_eq]
        exact le_abs_self _
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
        ((h.trans (demand_coord_le _ _ i)).trans (hf x y).2) hσ
    refine ⟨E, ?_, ?_⟩
    · intro x y
      obtain ⟨i, _, hm⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin k))
        (fun j => dist ((f x) j) ((f y) j)) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
      have hu := demand_l2_le (f x) (f y) (dist ((f x) i) ((f y) i)) dist_nonneg
        (fun j => hm j (Finset.mem_univ j))
      have hi : dist x y ≤ |g i x - g i y| := by
        dsimp only [g]
        rw [← mul_sub, abs_mul, abs_of_nonneg hσ]
        simpa only [Real.dist_eq] using (hf x y).1.trans hu
      rcases le_total (g i y) (g i x) with h | h
      · refine ⟨i, Or.inl ?_⟩
        change dist x y ≤ g i x - g i y
        simpa only [abs_of_nonneg (sub_nonneg.mpr h)] using hi
      · refine ⟨i, Or.inr ?_⟩
        change dist y x ≤ g i y - g i x
        rw [dist_comm y x]
        simpa only [abs_of_nonpos (sub_nonpos.mpr h), neg_sub] using hi
    · intro i z l _
      have bound (p : List (E i)) (x : S) :
          demandRouteValue (σ * D) z p x ≤ g i x - g i z := by
        induction p generalizing x with
        | nil =>
          have h := lip i z x
          rw [dist_comm z x] at h
          simp only [demandRouteValue]
          linarith only [h]
        | cons e p ih =>
          have he : dist e.val.1 e.val.2 ≤ g i e.val.1 - g i e.val.2 := e.property
          have h := lip i e.val.1 x
          rw [dist_comm e.val.1 x] at h
          simp only [demandRouteValue]
          linarith only [he, h, ih e.val.2]
      simpa only [sub_self] using bound l z
  · rintro ⟨E, cover, cycles⟩
    by_cases hS : Nonempty S
    · let o : S := Classical.choice hS
      have hD₀ : 0 ≤ D := by linarith
      choose g lip demand using fun i : Fin k => demand_potential D hD₀ o (cycles i)
      let f (x : S) : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun i => g i x)
      have lower {i : Fin k} {x y : S} (he : (x, y) ∈ E i) :
          dist x y ≤ dist (f x) (f y) := by
        calc
          dist x y ≤ g i x - g i y := demand i ⟨(x, y), he⟩
          _ ≤ |g i x - g i y| := le_abs_self _
          _ = dist ((f x) i) ((f y) i) := by rw [Real.dist_eq]; rfl
          _ ≤ _ := demand_coord_le _ _ _
      refine ⟨f, fun x y => ⟨?_, ?_⟩⟩
      · obtain ⟨i, h | h⟩ := cover x y
        · exact lower h
        · simpa only [dist_comm y x, dist_comm (f y) (f x)] using lower h
      · have hcoord (i : Fin k) : dist ((f x) i) ((f y) i) ≤ D * dist x y := by
          change dist (g i x) (g i y) ≤ _
          rw [Real.dist_eq, abs_le]
          have h := lip i y x
          rw [dist_comm y x] at h
          exact ⟨by linarith only [h], lip i x y⟩
        simpa only [mul_assoc] using demand_l2_le (f x) (f y) (D * dist x y)
          (mul_nonneg hD₀ dist_nonneg) hcoord
    · exact ⟨fun _ => 0, fun x => (hS ⟨x⟩).elim⟩
```
