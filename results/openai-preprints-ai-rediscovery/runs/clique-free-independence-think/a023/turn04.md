```lean
namespace TemplateEdgeBudget

noncomputable def seedDarts {A : Type*} [Fintype A] (H : SimpleGraph A) :
    Finset (A × A) := by
  classical
  exact Finset.univ.filter (fun p => H.Adj p.1 p.2)

noncomputable def liveDarts {I V A : Type*} [Fintype A] (H : SimpleGraph A)
    (D : Finset (I × V × V)) (f : V → I → A) : Finset (I × V × V) := by
  classical
  exact D.filter (fun e => (f e.2.1 e.1, f e.2.2 e.1) ∈ seedDarts H)

set_option maxHeartbeats 800000 in
theorem sparse_assignment_budget
    {V I A : Type*} [Fintype V] [Fintype I] [Fintype A]
    [DecidableEq V] [DecidableEq I]
    (H : SimpleGraph A) (D : Finset (I × V × V))
    (hd : ∀ e ∈ D, e.2.1 ≠ e.2.2) :
    (∑ f : V → I → A, (liveDarts H D f).card) * (Fintype.card A)^2 =
        Fintype.card (V → I → A) * (D.card * (seedDarts H).card) ∧
    ∃ B : Finset (V → I → A), Fintype.card (V → I → A) ≤ 2 * B.card ∧
      ∀ f ∈ B, (liveDarts H D f).card * (Fintype.card A)^2 ≤
        2 * (D.card * (seedDarts H).card) := by
  classical
  let read (e : I × V × V) (f : V → I → A) : A × A :=
    (f e.2.1 e.1, f e.2.2 e.1)
  let fiber (e : I × V × V) : Finset (V → I → A) :=
    Finset.univ.filter (fun f => read e f ∈ seedDarts H)
  have count (e : I × V × V) (he : e ∈ D) :
      (fiber e).card * (Fintype.card A)^2 =
        Fintype.card (V → I → A) * (seedDarts H).card := by
    let put (f : V → I → A) (p : A × A) (z : V) (j : I) : A :=
      if j = e.1 then
        if z = e.2.1 then p.1 else if z = e.2.2 then p.2 else f z j
      else f z j
    have read_put (f : V → I → A) (p : A × A) : read e (put f p) = p := by
      apply Prod.ext <;> simp [read, put, (hd e he).symm]
    have restore (f : V → I → A) (p : A × A) : put (put f p) (read e f) = f := by
      funext z j
      by_cases hj : j = e.1
      · subst j
        by_cases hx : z = e.2.1
        · subst z
          simp [read, put]
        by_cases hy : z = e.2.2
        · subst z
          simp [read, put, hx]
        simp [put, hx, hy]
      · simp [put, hj]
    have mem (f : V → I → A) : f ∈ fiber e ↔ read e f ∈ seedDarts H := by
      simp [fiber]
    let exchange : (↥(fiber e) × (A × A)) ≃ ((V → I → A) × ↥(seedDarts H)) :=
      { toFun := fun w =>
          (put w.1.val w.2, ⟨read e w.1.val, (mem _).mp w.1.property⟩)
        invFun := fun w =>
          (⟨put w.1 w.2.val, (mem _).mpr (by simpa only [read_put] using w.2.property)⟩,
            read e w.1)
        left_inv := by
          rintro ⟨f,p⟩
          apply Prod.ext
          · apply Subtype.ext
            exact restore f.val p
          · exact read_put f.val p
        right_inv := by
          rintro ⟨f,p⟩
          apply Prod.ext
          · exact restore f p.val
          · apply Subtype.ext
            exact read_put f p.val }
    simpa [Fintype.card_prod, pow_two] using Fintype.card_congr exchange
  have swap : (∑ f : V → I → A, (liveDarts H D f).card) =
      ∑ e ∈ D, (fiber e).card := by
    change (∑ f : V → I → A, (D.filter (fun e => read e f ∈ seedDarts H)).card) = _
    first
    | simp only [fiber, Finset.card_filter]; rw [Finset.sum_comm]
    | simp only [fiber, Finset.card_eq_sum_ones, Finset.sum_filter]; rw [Finset.sum_comm]
    | simp only [fiber, ← Finset.sum_boole]; rw [Finset.sum_comm]
  have moment : (∑ f : V → I → A, (liveDarts H D f).card) * (Fintype.card A)^2 =
      Fintype.card (V → I → A) * (D.card * (seedDarts H).card) := by
    rw [swap, Finset.sum_mul]
    calc
      _ = ∑ _e ∈ D, Fintype.card (V → I → A) * (seedDarts H).card :=
        Finset.sum_congr rfl count
      _ = _ := by simp [nsmul_eq_mul, Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]
  let M := D.card * (seedDarts H).card
  let cost (f : V → I → A) := (liveDarts H D f).card * (Fintype.card A)^2
  have total : (∑ f : V → I → A, cost f) = Fintype.card (V → I → A) * M := by
    simpa only [M, cost, Finset.sum_mul] using moment
  let B := (Finset.univ : Finset (V → I → A)).filter (fun f => cost f ≤ 2*M)
  refine ⟨moment, B, ?_, fun f hf => (Finset.mem_filter.mp hf).2⟩
  let bad := (Finset.univ : Finset (V → I → A)) \ B
  have sizes : B.card + bad.card = Fintype.card (V → I → A) := by
    have hb := Finset.card_le_card (Finset.subset_univ B)
    rw [Finset.card_univ] at hb
    have hbad : bad.card = Fintype.card (V → I → A) - B.card := by
      simp only [bad, Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ]
    omega
  by_contra! hs
  have hbig : Fintype.card (V → I → A) ≤ 2 * bad.card := by omega
  have hpos : 0 < bad.card := by omega
  have low : bad.card * (2*M + 1) ≤ ∑ f ∈ bad, cost f := by
    calc
      _ = ∑ _f ∈ bad, (2*M + 1) := by simp [nsmul_eq_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro f hf
        have hn : ¬ cost f ≤ 2*M := fun hh =>
          (Finset.mem_sdiff.mp hf).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)
        omega
  have upper : (∑ f ∈ bad, cost f) ≤ ∑ f : V → I → A, cost f := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ bad)
    intros
    exact Nat.zero_le _
  have bound := low.trans upper
  rw [total, Nat.mul_succ] at bound
  have other : Fintype.card (V → I → A) * M ≤ bad.card * (2*M) := by
    calc
      _ ≤ (2 * bad.card) * M := Nat.mul_le_mul_right M hbig
      _ = _ := by ac_rfl
  omega

end TemplateEdgeBudget
```
