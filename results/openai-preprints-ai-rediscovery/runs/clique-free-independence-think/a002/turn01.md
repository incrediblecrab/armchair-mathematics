```lean
open scoped BigOperators in
set_option maxHeartbeats 2000000 in
/-- In an available neighborhood `A`, let `L` consist of the vertices with
fewer than `t` neighbors among the blockers `B`. If `Z` and `Z_L` count the
independent sets of `A` and `L`, respectively, then for a uniform independent
set `I` of `A` we have `(E z^|I \ L|)^2 ≤ Z_L / Z`. Thus a neighborhood
with large `log Z` but small mean independent-set size must retain nearly
all its log-count on the low-overlap vertices, for bounded `K`. -/
theorem low_overlap_partition_bound
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.CliqueFree 4)
    (x : V) (A B : Finset V) (hB : B.Nonempty)
    (hA : ∀ v ∈ A, G.Adj x v) (hBx : ∀ w ∈ B, G.Adj x w)
    (t K : ℕ) (ht : 0 < t) (hk : B.card ≤ K * t)
    (z : ℝ) (hz : 0 ≤ z) (hsmall : (1 + z) ^ (2 * K) ≤ 2) :
    let F := fun U : Finset V => U.powerset.filter
      (fun s => ∀ a ∈ s, ∀ b ∈ s, ¬ G.Adj a b)
    let L := A.filter (fun v => (B.filter (G.Adj v)).card < t)
    (∑ s ∈ F A, z ^ (s \ L).card) ^ 2 ≤
      ((F L).card : ℝ) * ((F A).card : ℝ) := by
  classical
  intro F L
  have memF {U s : Finset V} :
      s ∈ F U ↔ s ⊆ U ∧ ∀ a ∈ s, ∀ b ∈ s, ¬ G.Adj a b := by
    simp only [F, Finset.mem_filter, Finset.mem_powerset]
  have link {w a b : V} (hxw : G.Adj x w) (hxa : G.Adj x a)
      (hxb : G.Adj x b) (hwa : G.Adj w a) (hwb : G.Adj w b) :
      ¬ G.Adj a b := by
    intro hab
    apply hG ({x, w, a, b} : Finset V)
    constructor
    · intro i hi j hj hij
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl | rfl | rfl <;>
        rcases hj with rfl | rfl | rfl | rfl <;>
        first | exact False.elim (hij rfl) | assumption | exact G.symm (by assumption)
    · simp [hxw.ne, hxa.ne, hxb.ne, hwa.ne, hwb.ne, hab.ne]
  have count (U : Finset V) (p : V → Prop) [DecidablePred p] :
      (U.filter p).card = ∑ v ∈ U, if p v then 1 else 0 := by
    calc
      _ = ∑ _v ∈ U.filter p, (1 : ℕ) := by simp
      _ = _ := by rw [Finset.sum_filter]
  have binom (U : Finset V) :
      ∑ s ∈ U.powerset, z ^ s.card = (1 + z) ^ U.card := by
    first
    | simpa [add_comm] using
        (Finset.prod_one_add (s := U) (f := fun _ : V => z)).symm
    | simpa [add_comm] using
        (Finset.prod_add (fun _ : V => z) (fun _ : V => (1 : ℝ)) U).symm
    | simpa [add_comm] using
        (Finset.prod_add U (fun _ : V => z) (fun _ : V => (1 : ℝ))).symm
  have local_bound (U : Finset V) (hU : U ⊆ A \ L) :
      (∑ s ∈ F U, z ^ s.card) ^ 2 ≤ ((F U).card : ℝ) := by
    obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image B
      (fun y => (U.filter (G.Adj y)).card) hB
    let C := U.filter (G.Adj w)
    have hct : U.card * t ≤ (K * C.card) * t := calc
      _ = ∑ _v ∈ U, t := by simp [nsmul_eq_mul]
      _ ≤ ∑ v ∈ U, (B.filter (G.Adj v)).card := by
        apply Finset.sum_le_sum
        intro v hv
        obtain ⟨hva, hvl⟩ := Finset.mem_sdiff.mp (hU hv)
        exact Nat.le_of_not_gt (fun h => hvl (Finset.mem_filter.mpr ⟨hva, h⟩))
      _ = ∑ y ∈ B, (U.filter (G.Adj y)).card := by
        simp_rw [count]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro y hy
        apply Finset.sum_congr rfl
        intro v hv
        have h : G.Adj v y ↔ G.Adj y v := ⟨fun e => e.symm, fun e => e.symm⟩
        simp only [h]
      _ ≤ ∑ _y ∈ B, C.card := Finset.sum_le_sum (fun y hy => hmax y hy)
      _ = B.card * C.card := by simp [nsmul_eq_mul]
      _ ≤ (K * t) * C.card := Nat.mul_le_mul_right _ hk
      _ = _ := by ring
    have hsize : U.card ≤ K * C.card := by
      by_contra! h
      exact (not_lt_of_ge hct) (Nat.mul_lt_mul_of_pos_right h ht)
    have hind : C.powerset ⊆ F U := by
      intro s hs
      have hsc := Finset.mem_powerset.mp hs
      have ha {v : V} (hv : v ∈ s) : v ∈ U ∧ G.Adj w v :=
        Finset.mem_filter.mp (hsc hv)
      apply memF.mpr
      refine ⟨fun _ hv => (ha hv).1, ?_⟩
      intro a has b hbs
      exact link (hBx w hw)
        (hA a (Finset.mem_sdiff.mp (hU (ha has).1)).1)
        (hA b (Finset.mem_sdiff.mp (hU (ha hbs).1)).1)
        (ha has).2 (ha hbs).2
    have hn : (2 : ℕ) ^ C.card ≤ (F U).card := by
      simpa only [Finset.card_powerset] using Finset.card_le_card hind
    have hwt : (∑ s ∈ F U, z ^ s.card) ≤ (1 + z) ^ U.card := by
      rw [← binom]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (show F U ⊆ U.powerset from Finset.filter_subset _ _)
        (fun s _ _ => pow_nonneg hz _)
    calc
      _ ≤ ((1 + z) ^ U.card) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => pow_nonneg hz _)) hwt _
      _ = (1 + z) ^ (U.card * 2) := (pow_mul _ _ _).symm
      _ ≤ (1 + z) ^ ((2 * K) * C.card) := by
        apply pow_le_pow_right₀ (by linarith : 1 ≤ 1 + z)
        calc
          _ ≤ (K * C.card) * 2 := Nat.mul_le_mul_right _ hsize
          _ = _ := by ring
      _ = ((1 + z) ^ (2 * K)) ^ C.card := pow_mul _ _ _
      _ ≤ (2 : ℝ) ^ C.card := pow_le_pow_left₀ (by positivity) hsmall _
      _ ≤ _ := by exact_mod_cast hn
  let E := fun J : Finset V => (F A).filter (fun s => s ∩ L = J)
  let g := fun J : Finset V => ∑ s ∈ E J, z ^ (s \ L).card
  have fiber (J : Finset V) (hj : J ∈ F L) :
      (g J) ^ 2 ≤ ((E J).card : ℝ) := by
    let H := (A \ L).filter (fun v => ∀ j ∈ J, ¬ G.Adj v j)
    have hH : H ⊆ A \ L := Finset.filter_subset _ _
    have jl := (memF.mp hj).1
    have la : L ⊆ A := Finset.filter_subset _ _
    have diff (T : Finset V) (hT : T ∈ F H) : (T ∪ J) \ L = T := by
      ext v
      have h₁ : v ∈ T → v ∉ L := fun h =>
        (Finset.mem_sdiff.mp (hH ((memF.mp hT).1 h))).2
      have h₂ : v ∈ J → v ∈ L := fun h => jl h
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto
    have image_eq : E J = (F H).image (fun T => T ∪ J) := by
      ext s
      simp only [E, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hs, he⟩
        have hjs : J ⊆ s := by
          rw [← he]
          exact fun _ h => (Finset.mem_inter.mp h).1
        refine ⟨s \ L, memF.mpr ⟨?_, ?_⟩, ?_⟩
        · intro v hv
          obtain ⟨hvs, hvl⟩ := Finset.mem_sdiff.mp hv
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨(memF.mp hs).1 hvs, hvl⟩,
              fun j h => (memF.mp hs).2 v hvs j (hjs h)⟩
        · intro a ha b hb
          exact (memF.mp hs).2 a (Finset.mem_sdiff.mp ha).1 b (Finset.mem_sdiff.mp hb).1
        · rw [← he]
          ext v
          simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
          tauto
      · rintro ⟨T, hT, rfl⟩
        have th := (memF.mp hT).1
        constructor
        · apply memF.mpr
          constructor
          · intro v hv
            rcases Finset.mem_union.mp hv with h | h
            · exact (Finset.mem_sdiff.mp (hH (th h))).1
            · exact la (jl h)
          · intro a ha b hb
            rcases Finset.mem_union.mp ha with ha | ha <;>
              rcases Finset.mem_union.mp hb with hb | hb
            · exact (memF.mp hT).2 a ha b hb
            · exact (Finset.mem_filter.mp (th ha)).2 b hb
            · exact fun e => (Finset.mem_filter.mp (th hb)).2 a ha e.symm
            · exact (memF.mp hj).2 a ha b hb
        · ext v
          have h₁ : v ∈ T → v ∉ L := fun h => (Finset.mem_sdiff.mp (hH (th h))).2
          have h₂ : v ∈ J → v ∈ L := fun h => jl h
          simp only [Finset.mem_inter, Finset.mem_union]
          tauto
    have sums (f : Finset V → ℝ) :
        ∑ s ∈ E J, f s = ∑ T ∈ F H, f (T ∪ J) := by
      rw [image_eq, Finset.sum_image]
      intro T hT U hU he
      simpa only [diff T hT, diff U hU] using congrArg (fun s : Finset V => s \ L) he
    have cards : ((E J).card : ℝ) = ((F H).card : ℝ) := by
      simpa using sums (fun _ => (1 : ℝ))
    have weights : g J = ∑ T ∈ F H, z ^ T.card := by
      change (∑ s ∈ E J, z ^ (s \ L).card) = _
      rw [sums]
      exact Finset.sum_congr rfl (fun T hT => by rw [diff T hT])
    rw [weights, cards]
    exact local_bound H hH
  have group_sum (f : Finset V → ℝ) :
      ∑ J ∈ F L, ∑ s ∈ E J, f s = ∑ s ∈ F A, f s := by
    simp only [E, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s hs
    have hm : s ∩ L ∈ F L := memF.mpr
      ⟨fun _ h => (Finset.mem_inter.mp h).2, fun a ha b hb =>
        (memF.mp hs).2 a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1⟩
    simp [hm]
  have total : ∑ J ∈ F L, ((E J).card : ℝ) = ((F A).card : ℝ) := by
    simpa using group_sum (fun _ => (1 : ℝ))
  calc
    _ = (∑ J ∈ F L, g J) ^ 2 := by
      rw [show ∑ J ∈ F L, g J = ∑ s ∈ F A, z ^ (s \ L).card from
        group_sum (fun s => z ^ (s \ L).card)]
    _ ≤ ((F L).card : ℝ) * ∑ J ∈ F L, (g J) ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq (F L) (fun _ => (1 : ℝ)) g
    _ ≤ ((F L).card : ℝ) * ∑ J ∈ F L, ((E J).card : ℝ) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fiber) (by positivity)
    _ = _ := by rw [total]
```
