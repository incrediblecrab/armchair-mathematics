```lean
open scoped BigOperators

theorem hyperinvariant_of_compact_multiple_of_small_powers
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (Q B : H →L[ℂ] H) (hBQ : Commute B Q) (u : H) (hu : B (Q u) ≠ 0)
    (hcompact : ∀ r : ℝ, IsCompact (closure ((B * Q) '' Metric.closedBall u r)))
    (hsmall : ∀ C ε : ℝ, 0 < C → 0 < ε →
      ∃ n : ℕ, C ^ n * ‖(Q ^ n) u‖ < ε) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ A : H →L[ℂ] H, Commute A Q → ∀ x ∈ M, A x ∈ M := by
  classical
  by_contra hno
  let D (z : H) : Submodule ℂ H :=
    { carrier := {y | ∃ A : H →L[ℂ] H, Commute A Q ∧ A z = y}
      zero_mem' := ⟨0, by change (0 : H →L[ℂ] H) * Q = Q * 0; simp, rfl⟩
      add_mem' := by
        rintro _ _ ⟨A, hA, rfl⟩ ⟨G, hG, rfl⟩
        exact ⟨A + G, hA.add_left hG, rfl⟩
      smul_mem' := by
        rintro c _ ⟨A, hA, rfl⟩
        refine ⟨c • A, ?_, rfl⟩
        change (c • A) * Q = Q * (c • A)
        rw [smul_mul_assoc, mul_smul_comm, hA.eq] }
  have dense_eval (z : H) (hz : z ≠ 0) : (D z).topologicalClosure = ⊤ := by
    by_contra hp
    apply hno
    let M := (D z).topologicalClosure
    have hc : IsClosed (M : Set H) := isClosed_closure
    have hi : (D z : Set H) ⊆ (M : Set H) := subset_closure
    refine ⟨M, hc, ?_, hp, ?_⟩
    · intro he
      have hzD : z ∈ D z := ⟨1, Commute.one_left Q, rfl⟩
      have hm := hi hzD
      change z ∈ M at hm
      rw [he] at hm
      exact hz (by simpa using hm)
    · intro A hA x hx
      have hs : (D z : Set H) ⊆ A ⁻¹' (M : Set H) := by
        rintro _ ⟨G, hG, rfl⟩
        exact hi (show A (G z) ∈ D z from ⟨A * G, hA.mul_left hG, rfl⟩)
      exact closure_minimal hs (hc.preimage A.continuous) hx

  let L : H →L[ℂ] H := B * Q
  have hLu : L u ≠ 0 := hu
  let d := ‖L u‖ / 2
  have hd : 0 < d := half_pos (norm_pos_iff.mpr hLu)
  have hopen : IsOpen {v : H | d < ‖L v‖} :=
    isOpen_lt continuous_const L.continuous.norm
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen u
    (show d < ‖L u‖ from half_lt_self (norm_pos_iff.mpr hLu))
  let s := r / 2
  have hs : 0 < s := half_pos hr
  let E := Metric.closedBall u s
  let F := closure (L '' E)
  have hF : IsCompact F := hcompact s
  have hsep : F ⊆ {y : H | d ≤ ‖y‖} := by
    refine closure_minimal ?_ (isClosed_le continuous_const continuous_norm)
    rintro _ ⟨v, hv, rfl⟩
    have hv' : dist v u ≤ s := hv
    exact le_of_lt (show d < ‖L v‖ from hball (hv'.trans_lt (half_lt_self hr)))

  have reach (z : F) :
      ∃ A : H →L[ℂ] H, Commute A Q ∧ A (z : H) ∈ Metric.ball u s := by
    have hz : (z : H) ≠ 0 := by
      intro he
      have hh : d ≤ ‖(z : H)‖ := hsep z.property
      exact hd.not_ge (by simpa [he] using hh)
    have hm : u ∈ closure (D (z : H) : Set H) := by
      change u ∈ (D (z : H)).topologicalClosure
      rw [dense_eval _ hz]
      trivial
    obtain ⟨y, hy, hdy⟩ := Metric.mem_closure_iff.mp hm s hs
    obtain ⟨A, hA, hAy⟩ : ∃ A : H →L[ℂ] H, Commute A Q ∧ A (z : H) = y := hy
    refine ⟨A, hA, ?_⟩
    rw [hAy]
    simpa only [Metric.mem_ball, dist_comm] using hdy
  choose A hA hnear using reach
  let U (z : F) := (A z) ⁻¹' Metric.ball u s
  have hU (z : F) : IsOpen (U z) := Metric.isOpen_ball.preimage (A z).continuous
  have hcover : F ⊆ ⋃ z : F, U z := by
    intro y hy
    exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hnear ⟨y, hy⟩⟩
  obtain ⟨t, ht⟩ := hF.elim_finite_subcover U hU hcover
  let C : ℝ := (∑ z ∈ t, ‖A z * B‖) + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have step (v : H) (hv : v ∈ E) :
      ∃ G : H →L[ℂ] H, Commute G Q ∧ ‖G‖ ≤ C ∧ G (Q v) ∈ E := by
    have hy : L v ∈ F := subset_closure ⟨v, hv, rfl⟩
    obtain ⟨z, hz⟩ := Set.mem_iUnion.mp (ht hy)
    obtain ⟨hzt, hmem⟩ := Set.mem_iUnion.mp hz
    refine ⟨A z * B, (hA z).mul_left hBQ, ?_, ?_⟩
    · have hle : ‖A z * B‖ ≤ ∑ j ∈ t, ‖A j * B‖ :=
        Finset.single_le_sum (fun j _ => norm_nonneg (A j * B)) hzt
      dsimp [C]
      linarith
    · exact le_of_lt (show dist (A z (L v)) u < s from hmem)

  have iter (n : ℕ) : ∃ G : H →L[ℂ] H, Commute G Q ∧
      (∀ w : H, ‖G w‖ ≤ C ^ n * ‖w‖) ∧ G ((Q ^ n) u) ∈ E := by
    induction n with
    | zero =>
      refine ⟨1, Commute.one_left Q, ?_, ?_⟩
      · intro w
        change ‖w‖ ≤ C ^ 0 * ‖w‖
        simp
      · change dist u u ≤ s
        simpa only [dist_self] using hs.le
    | succ n ih =>
      obtain ⟨G, hG, hg, hv⟩ := ih
      obtain ⟨J, hJ, hj, hnew⟩ := step _ hv
      refine ⟨J * G, hJ.mul_left hG, ?_, ?_⟩
      · intro w
        calc
          ‖(J * G) w‖ ≤ ‖J‖ * ‖G w‖ := J.le_opNorm _
          _ ≤ C * (C ^ n * ‖w‖) := mul_le_mul hj (hg w) (norm_nonneg _) hC.le
          _ = C ^ (n + 1) * ‖w‖ := by rw [pow_succ', mul_assoc]
      · have he : G (Q ((Q ^ n) u)) = Q (G ((Q ^ n) u)) :=
          congrArg (fun (W : H →L[ℂ] H) => W ((Q ^ n) u)) hG.eq
        rw [pow_succ' Q n]
        change J (G (Q ((Q ^ n) u))) ∈ E
        rw [he]
        exact hnew

  have hpos : 0 < ‖L‖ + 1 := by positivity
  obtain ⟨n, hn⟩ := hsmall C (d / (‖L‖ + 1)) hC (div_pos hd hpos)
  obtain ⟨G, _, hg, hv⟩ := iter n
  have hm : L (G ((Q ^ n) u)) ∈ F := subset_closure ⟨_, hv, rfl⟩
  have low : d ≤ ‖L‖ * (C ^ n * ‖(Q ^ n) u‖) := calc
    d ≤ ‖L (G ((Q ^ n) u))‖ := hsep hm
    _ ≤ ‖L‖ * ‖G ((Q ^ n) u)‖ := L.le_opNorm _
    _ ≤ _ := mul_le_mul_of_nonneg_left (hg _) (norm_nonneg _)
  have htiny := (lt_div_iff₀ hpos).mp hn
  nlinarith only [low, htiny, show 0 ≤ C ^ n * ‖(Q ^ n) u‖ by positivity]
```
