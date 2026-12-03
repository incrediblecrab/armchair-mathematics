```lean
open scoped ENNReal

private theorem horizontal_tile_pack (J : Finset (ℤ × ℤ)) (o : ℝ × ℝ)
    (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) :
    (∑ j : ↥J, volume ((Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) ∩
      (fun t : ℝ × ℝ => t + (((j.val.1 : ℝ), (j.val.2 : ℝ)) + o)) ⁻¹' B)) ≤
      volume B := by
  classical
  let Q := Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1
  let a (j : ↥J) : ℝ × ℝ := ((j.val.1 : ℝ), (j.val.2 : ℝ)) + o
  let G (j : ↥J) := B ∩ (fun y : ℝ × ℝ => y - a j) ⁻¹' Q
  have hQ : MeasurableSet Q := measurableSet_Ico.prod measurableSet_Ico
  have hm (j : ↥J) : MeasurableSet (G j) :=
    hB.inter ((continuous_id.sub continuous_const).measurable hQ)
  have he (j : ↥J) :
      volume (Q ∩ (fun t : ℝ × ℝ => t + a j) ⁻¹' B) = volume (G j) := by
    have hs : Q ∩ (fun t : ℝ × ℝ => t + a j) ⁻¹' B =
        (fun t : ℝ × ℝ => t + a j) ⁻¹' G j := by
      ext t
      change (t ∈ Q ∧ t + a j ∈ B) ↔ (t + a j ∈ B ∧ t + a j - a j ∈ Q)
      simp [and_comm]
    have hp : MeasurePreserving (fun t : ℝ × ℝ => t + a j) volume volume := by
      first | exact measurePreserving_add_right volume (a j) | exact?
    rw [hs, ← Measure.map_apply hp.measurable (hm j), hp.map_eq]
  have coord (x b : ℝ) (k : ℤ) (h : x - ((k : ℝ) + b) ∈ Ico (0 : ℝ) 1) :
      ⌊x - b⌋ = k :=
    Int.floor_eq_iff.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
  have hd : Pairwise fun j k : ↥J => Disjoint (G j) (G k) := by
    intro j k hjk
    apply Set.disjoint_left.mpr
    intro y hj hk
    have key (l : ↥J) (hl : y ∈ G l) :
        (⌊y.1 - o.1⌋, ⌊y.2 - o.2⌋) = l.val :=
      Prod.ext (coord y.1 o.1 l.val.1 hl.2.1) (coord y.2 o.2 l.val.2 hl.2.2)
    exact hjk (Subtype.ext ((key j hj).symm.trans (key k hk)))
  calc
    _ = ∑ j : ↥J, volume (G j) := Finset.sum_congr rfl fun j _ => he j
    _ = volume (⋃ j : ↥J, G j) := by rw [measure_iUnion hd hm, tsum_fintype]
    _ ≤ volume B := measure_mono (iUnion_subset fun _ => inter_subset_left)

/-- Transfer a measurable horizontal-intercept cover to a one-fold lattice-line
cover. A line of direction `(p₁,p₂,d)` is indexed by its height residue `r`
and its integer site at height `r`. All directions use the same horizontal
offset, so rounding preserves every hit, not just its expected multiplicity. -/
theorem horizontal_oneFold_lattice_transfer
    {m : ℕ} (nodes : Finset ((ℤ × ℤ) × ℕ))
    (p : Fin m → ℤ × ℤ) (d : Fin m → ℕ) (hd : ∀ i, 0 < d i)
    (B : Fin m → Set (ℝ × ℝ)) (hB : ∀ i, MeasurableSet (B i))
    (w : Fin m → ℝ≥0∞)
    (hc : ∀ t ∈ (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1), ∀ v ∈ nodes,
      ∃ i : Fin m, t +
        ((v.1.1 : ℝ) - (v.2 : ℝ) * ((p i).1 : ℝ) / (d i : ℝ),
         (v.1.2 : ℝ) - (v.2 : ℝ) * ((p i).2 : ℝ) / (d i : ℝ)) ∈ B i) :
    ∃ A : (i : Fin m) → Fin (d i) → Finset (ℤ × ℤ),
      (∀ v ∈ nodes, ∃ i : Fin m, ∃ r : Fin (d i), ∃ a ∈ A i r, ∃ k : ℕ,
        v.2 = r.val + d i * k ∧
        v.1.1 = a.1 + (k : ℤ) * (p i).1 ∧
        v.1.2 = a.2 + (k : ℤ) * (p i).2) ∧
      (∑ i, ∑ r : Fin (d i), ((A i r).card : ℝ≥0∞) * w i) ≤
        ∑ i, (d i : ℝ≥0∞) * (w i * volume (B i)) := by
  classical
  let Q := Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1
  have hQ : MeasurableSet Q := measurableSet_Ico.prod measurableSet_Ico
  have hvQ : volume Q = 1 := by
    change (volume.prod volume) (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) = _
    rw [Measure.prod_prod]
    norm_num [Real.volume_Ico]
  let row (i : Fin m) (v : (ℤ × ℤ) × ℕ) : Fin (d i) :=
    ⟨v.2 % d i, Nat.mod_lt _ (hd i)⟩
  let site (i : Fin m) (v : (ℤ × ℤ) × ℕ) : ℤ × ℤ :=
    (v.1.1 - ((v.2 / d i : ℕ) : ℤ) * (p i).1,
     v.1.2 - ((v.2 / d i : ℕ) : ℤ) * (p i).2)
  let J (i : Fin m) := nodes.image (site i)
  let tag (i : Fin m) (v : ↥nodes) : ↥(J i) :=
    ⟨site i v.val, Finset.mem_image.mpr ⟨v.val, v.property, rfl⟩⟩
  let o (i : Fin m) (r : Fin (d i)) : ℝ × ℝ :=
    (-((r.val : ℝ)) * ((p i).1 : ℝ) / (d i : ℝ),
     -((r.val : ℝ)) * ((p i).2 : ℝ) / (d i : ℝ))
  let shift (i : Fin m) (r : Fin (d i)) (j : ↥(J i)) : ℝ × ℝ :=
    ((j.val.1 : ℝ), (j.val.2 : ℝ)) + o i r
  let E (i : Fin m) (r : Fin (d i)) (j : ↥(J i)) :=
    Q ∩ (fun t : ℝ × ℝ => t + shift i r j) ⁻¹' B i
  have hE (i : Fin m) (r : Fin (d i)) (j : ↥(J i)) : MeasurableSet (E i r j) :=
    hQ.inter ((continuous_id.add continuous_const).measurable (hB i))
  have alg (a b : ℤ) (D r k : ℕ) (hD : 0 < D) :
      ((a - (k : ℤ) * b : ℤ) : ℝ) + (-(r : ℝ) * (b : ℝ) / (D : ℝ)) =
        (a : ℝ) - ((r + D*k : ℕ) : ℝ) * (b : ℝ) / (D : ℝ) := by
    have h : (D : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [h] <;> ring
  have align (i : Fin m) (v : ↥nodes) :
      shift i (row i v.val) (tag i v) =
        ((v.val.1.1 : ℝ) - (v.val.2 : ℝ) * ((p i).1 : ℝ) / (d i : ℝ),
         (v.val.1.2 : ℝ) - (v.val.2 : ℝ) * ((p i).2 : ℝ) / (d i : ℝ)) := by
    apply Prod.ext
    · simpa only [Nat.mod_add_div] using
        alg v.val.1.1 (p i).1 (d i) (v.val.2 % d i) (v.val.2 / d i) (hd i)
    · simpa only [Nat.mod_add_div] using
        alg v.val.1.2 (p i).2 (d i) (v.val.2 % d i) (v.val.2 / d i) (hd i)
  let Menu := (i : Fin m) → Fin (d i) → Finset ↥(J i)
  let good (A : Menu) := ∀ v : ↥nodes, ∃ i : Fin m, tag i v ∈ A i (row i v.val)
  let cost (A : Menu) : ℝ≥0∞ :=
    ∑ i, ∑ r : Fin (d i), ((A i r).card : ℝ≥0∞) * w i
  let pick (t : ℝ × ℝ) : Menu := fun i r =>
    Finset.univ.filter (fun j => t ∈ E i r j)
  let menus := Finset.univ.filter good
  have valid (t : ℝ × ℝ) (ht : t ∈ Q) : pick t ∈ menus := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro v
    obtain ⟨i, hi⟩ := hc t ht v.val v.property
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, ?_⟩⟩
    change t + shift i (row i v.val) (tag i v) ∈ B i
    rwa [align]
  have hz : (0 : ℝ × ℝ) ∈ Q :=
    ⟨⟨le_rfl, zero_lt_one⟩, ⟨le_rfl, zero_lt_one⟩⟩
  obtain ⟨A, hA, hmin⟩ := Finset.exists_min_image menus cost ⟨pick 0, valid 0 hz⟩
  let f (i : Fin m) (r : Fin (d i)) (j : ↥(J i)) : (ℝ × ℝ) → ℝ≥0∞ :=
    (E i r j).indicator (fun _ => w i)
  let F (i : Fin m) (r : Fin (d i)) (t : ℝ × ℝ) := ∑ j : ↥(J i), f i r j t
  let T (i : Fin m) (t : ℝ × ℝ) := ∑ r : Fin (d i), F i r t
  have hprice (t : ℝ × ℝ) : cost (pick t) = ∑ i, T i t := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro r _
    calc
      _ = ∑ _j ∈ pick t i r, w i := by simp [nsmul_eq_mul]
      _ = F i r t := by simp only [pick, Finset.sum_filter, F, f, Set.indicator]
  have hsum {α : Type} (s : Finset α) (g : α → (ℝ × ℝ) → ℝ≥0∞)
      (hg : ∀ a, Measurable (g a)) :
      Measurable (fun t => ∑ a ∈ s, g a t) ∧
      (∫⁻ t, ∑ a ∈ s, g a t) = ∑ a ∈ s, ∫⁻ t, g a t := by
    induction s using Finset.induction_on with
    | empty => simp [measurable_const]
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact ⟨(hg a).add ih.1, by rw [lintegral_add_left (hg a), ih.2]⟩
  have hf (i : Fin m) (r : Fin (d i)) (j : ↥(J i)) : Measurable (f i r j) :=
    measurable_const.indicator (hE i r j)
  have hF (i : Fin m) (r : Fin (d i)) : Measurable (F i r) :=
    (hsum Finset.univ (f i r) (hf i r)).1
  have hT (i : Fin m) : Measurable (T i) := (hsum Finset.univ (F i) (hF i)).1
  have hconst {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) (c : ℝ≥0∞) :
      (∫⁻ t : ℝ × ℝ, s.indicator (fun _ => c) t) = c * volume s := by
    simp [lintegral_indicator hs]
  have hbound (i : Fin m) (r : Fin (d i)) : (∫⁻ t, F i r t) ≤ w i * volume (B i) := by
    calc
      _ = ∑ j : ↥(J i), ∫⁻ t, f i r j t := (hsum Finset.univ (f i r) (hf i r)).2
      _ = ∑ j : ↥(J i), w i * volume (E i r j) :=
        Finset.sum_congr rfl fun j _ => hconst (hE i r j) (w i)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        gcongr <;> exact horizontal_tile_pack (J i) (o i r) (B i) (hB i)
  have htotal : cost A ≤ ∑ i, (d i : ℝ≥0∞) * (w i * volume (B i)) := by
    calc
      cost A = ∫⁻ t : ℝ × ℝ, Q.indicator (fun _ => cost A) t := by
        rw [hconst hQ, hvQ, mul_one]
      _ ≤ ∫⁻ t, ∑ i, T i t := by
        apply lintegral_mono
        intro t
        by_cases ht : t ∈ Q
        · rw [indicator_of_mem ht, ← hprice]
          exact hmin _ (valid t ht)
        · rw [indicator_of_notMem ht]
          exact zero_le _
      _ = ∑ i, ∫⁻ t, T i t := (hsum Finset.univ T hT).2
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        calc
          _ = ∑ r : Fin (d i), ∫⁻ t, F i r t := (hsum Finset.univ (F i) (hF i)).2
          _ ≤ ∑ _r : Fin (d i), w i * volume (B i) :=
            Finset.sum_le_sum fun r _ => hbound i r
          _ = _ := by simp [nsmul_eq_mul]
  let emb (i : Fin m) : ↥(J i) ↪ (ℤ × ℤ) := ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨fun i r => (A i r).map (emb i), ?_, ?_⟩
  · intro v hv
    let x : ↥nodes := ⟨v, hv⟩
    have hg : good A := (Finset.mem_filter.mp hA).2
    obtain ⟨i, hi⟩ := hg x
    refine ⟨i, row i v, site i v, Finset.mem_map.mpr ⟨tag i x, hi, rfl⟩,
      v.2 / d i, (Nat.mod_add_div _ _).symm, ?_, ?_⟩ <;> simp [site]
  · simpa only [Finset.card_map, cost] using htotal
```
