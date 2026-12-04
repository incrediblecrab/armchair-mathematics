```lean
noncomputable def mixedFiberLinear {n : ℕ} (a : Fin n → ℝ) (x : Cube n) : ℝ :=
  ∑ i, a i * cubeCoord x i

private inductive mcRep {n : ℕ} (d : ℕ) : (Cube n → ℝ) → Prop where
  | atom (f : Cube n → ℝ) (s : Finset (Fin n)) (hs : s.card ≤ d)
      (hf : ∀ x y : Cube n, (∀ i ∈ s, x i = y i) → f x = f y) :
      mcRep d f
  | add {f g : Cube n → ℝ} : mcRep d f → mcRep d g →
      mcRep d (fun x => f x + g x)

private theorem mcConst {n d : ℕ} (c : ℝ) : mcRep d (fun _ : Cube n => c) :=
  .atom _ ∅ (by simp) (fun _ _ _ => rfl)

private theorem mcSum {α : Type*} {n d : ℕ} (s : Finset α)
    (v : α → Cube n → ℝ) (hv : ∀ i ∈ s, mcRep d (v i)) :
    mcRep d (fun x => ∑ i ∈ s, v i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (mcConst (n := n) (d := d) 0)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact .add (hv a (Finset.mem_insert_self _ _))
      (ih fun i hi => hv i (Finset.mem_insert_of_mem hi))

private theorem mcPolynomial {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    mcRep p.totalDegree (polynomialValue p) := by
  classical
  let v (m : Fin n →₀ ℕ) (x : Cube n) :=
    MvPolynomial.eval (cubeCoord x) (MvPolynomial.monomial m (p.coeff m))
  have he : polynomialValue p = fun x => ∑ m ∈ p.support, v m x := by
    funext x
    calc
      _ = MvPolynomial.eval (cubeCoord x)
          (∑ m ∈ p.support, MvPolynomial.monomial m (p.coeff m)) :=
        congrArg (MvPolynomial.eval (cubeCoord x)) p.as_sum
      _ = _ := by simp only [v, map_sum]
  rw [he]
  apply mcSum
  intro m hm
  apply mcRep.atom _ m.support
  · calc
      m.support.card = ∑ _i ∈ m.support, 1 := by simp
      _ ≤ ∑ i ∈ m.support, m i := by
        exact Finset.sum_le_sum fun i hi =>
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      _ = m.sum (fun _ a => a) := rfl
      _ ≤ p.totalDegree :=
        Finset.le_sup (f := fun u : Fin n →₀ ℕ => u.sum fun _ a => a) hm
  · intro x y hxy
    have heval : m.prod (fun i a => cubeCoord x i ^ a) =
        m.prod (fun i a => cubeCoord y i ^ a) := by
      apply Finset.prod_congr rfl
      intro i hi
      simp only [cubeCoord, hxy i hi]
    simp only [v, MvPolynomial.eval_monomial, heval]

private theorem mcMul {n d r : ℕ} {f g : Cube n → ℝ}
    (hf : mcRep d f) (hg : mcRep r g) : mcRep (d+r) (fun x => f x * g x) := by
  classical
  induction hf with
  | atom f s hs hf =>
    induction hg with
    | atom g t ht hg =>
      apply mcRep.atom _ (s ∪ t) ((Finset.card_union_le _ _).trans (Nat.add_le_add hs ht))
      intro x y hxy
      exact congrArg₂ (· * ·)
        (hf x y fun i hi => hxy i (Finset.mem_union_left _ hi))
        (hg x y fun i hi => hxy i (Finset.mem_union_right _ hi))
    | add _ _ ih₁ ih₂ => simpa only [mul_add] using mcRep.add ih₁ ih₂
  | add _ _ ih₁ ih₂ => simpa only [add_mul] using mcRep.add ih₁ ih₂

private theorem mcConstant {n : ℕ} {f : Cube n → ℝ} (h : mcRep 0 f)
    (x y : Cube n) : f x = f y := by
  induction h with
  | atom f s hs hf =>
    have hz : s = ∅ := Finset.card_eq_zero.mp (by omega)
    exact hf x y (by simp [hz])
  | add _ _ ih₁ ih₂ => exact congrArg₂ (· + ·) ih₁ ih₂

private theorem mcDiff {n k : ℕ} {f : Cube n → ℝ} (hf : mcRep (k+1) f)
    (i : Fin n) (a b : Bool) :
    mcRep k (fun y => f (Function.update y i a) - f (Function.update y i b)) := by
  classical
  induction hf with
  | atom f s hs hf =>
    by_cases hi : i ∈ s
    · apply mcRep.atom _ (s.erase i) (by rw [Finset.card_erase_of_mem hi]; omega)
      intro x y hxy
      have aux (c : Bool) : f (Function.update x i c) = f (Function.update y i c) := by
        apply hf
        intro j hj
        by_cases he : j = i
        · subst j
          simp
        · simpa [Function.update_of_ne he] using hxy j (Finset.mem_erase.mpr ⟨he,hj⟩)
      exact congrArg₂ (· - ·) (aux a) (aux b)
    · have he (x : Cube n) : f (Function.update x i a) = f (Function.update x i b) := by
        apply hf
        intro j hj
        have hji : j ≠ i := by rintro rfl; exact hi hj
        simp [Function.update_of_ne hji]
      simp only [he, sub_self]
      exact mcConst 0
  | add _ _ ih₁ ih₂ =>
    convert mcRep.add ih₁ ih₂ using 1
    funext x
    dsimp only
    ring

private theorem mcPunctured {n r : ℕ} {f : Cube n → ℝ} (hf : mcRep r f)
    (T : Finset (Fin n)) (x : Cube n) (hc : r < T.card)
    (hv : ∀ y : Cube n, (∀ j, j ∉ T → y j = x j) → y ≠ x → f y = 0) :
    f x = 0 := by
  classical
  induction r generalizing f T with
  | zero =>
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hc
    have hne : flipAt i x ≠ x := by
      intro h
      have he := congrFun h i
      cases hx : x i <;> simp [flipAt, hx] at he
    rw [mcConstant hf x (flipAt i x)]
    apply hv _ _ hne
    intro j hj
    have hji : j ≠ i := by rintro rfl; exact hj hi
    simp [flipAt, Function.update_of_ne hji]
  | succ k ih =>
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
    let w (y : Cube n) := Function.update y i (!(x i))
    have hne (y : Cube n) : w y ≠ x := by
      intro h
      have he := congrFun h i
      cases hx : x i <;> simp [w, hx] at he
    have hw (y : Cube n) (hy : ∀ j, j ∉ T.erase i → y j = x j) : f (w y) = 0 := by
      apply hv _ _ (hne y)
      intro j hj
      have hji : j ≠ i := by rintro rfl; exact hj hi
      simpa [w, Function.update_of_ne hji] using
        hy j (fun h => hj (Finset.mem_of_mem_erase h))
    let g (y : Cube n) := f (Function.update y i (x i)) - f (w y)
    have hg : g x = 0 := by
      apply ih (f := g) (T := T.erase i)
      · exact mcDiff hf i (x i) (!(x i))
      · rw [Finset.card_erase_of_mem hi]
        omega
      · intro y hy hne'
        have hiy : y i = x i := hy i (by simp)
        have hu : Function.update y i (x i) = y := by
          funext j
          by_cases he : j = i
          · subst j
            simpa using hiy.symm
          · simp [Function.update_of_ne he]
        have hfy := hv y (fun j hj => hy j (fun h => hj (Finset.mem_of_mem_erase h))) hne'
        simp [g, hu, hfy, hw y hy]
    have hwx := hw x (fun _ _ => rfl)
    simpa [g, hwx] using hg

private theorem mcDescending {n : ℕ} (a : Fin n → ℝ) (T : Finset (Fin n)) (x y : Cube n)
    (hp : ∀ i ∈ T, 0 < a i * cubeCoord x i)
    (hy : ∀ i, i ∉ T → y i = x i) (hne : y ≠ x) :
    mixedFiberLinear a y < mixedFiberLinear a x := by
  have term (i : Fin n) (h : y i ≠ x i) :
      a i * cubeCoord y i < a i * cubeCoord x i := by
    have hi : i ∈ T := by by_contra ht; exact h (hy i ht)
    have he : cubeCoord y i = -cubeCoord x i := by
      cases h₁ : y i <;> cases h₂ : x i <;> simp [cubeCoord, h₁, h₂] at h ⊢
    rw [he, mul_neg]
    linarith [hp i hi]
  apply Finset.sum_lt_sum
  · intro i _
    by_cases h : y i = x i
    · simp [cubeCoord, h]
    · exact (term i h).le
  · have he : ¬ ∀ i, y i = x i := fun h => hne (funext h)
    obtain ⟨i, hi⟩ := not_forall.mp he
    exact ⟨i, Finset.mem_univ _, term i hi⟩

private theorem mcOneLevel {n r : ℕ} {q : Cube n → ℝ} (a : Fin n → ℝ) (t : ℝ)
    (hq : mcRep r q) (hdense : 2*r < (Finset.univ.filter (fun i => a i ≠ 0)).card)
    (hv : ∀ y, mixedFiberLinear a y ≠ t → q y = 0) : ∀ x, q x = 0 := by
  classical
  intro x
  by_cases hx : mixedFiberLinear a x = t
  · let T := Finset.univ.filter (fun i => 0 < a i * cubeCoord x i)
    let U := Finset.univ.filter (fun i => a i * cubeCoord x i < 0)
    have hsub : Finset.univ.filter (fun i => a i ≠ 0) ⊆ T ∪ U := by
      intro i hi
      have ha := (Finset.mem_filter.mp hi).2
      have hc : cubeCoord x i ≠ 0 := by cases h : x i <;> simp [cubeCoord, h]
      rcases lt_or_gt_of_ne (mul_ne_zero ha hc) with hn | hp
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
    have hsize := (Finset.card_le_card hsub).trans (Finset.card_union_le T U)
    have sel : ∃ (s : ℝ) (V : Finset (Fin n)), r < V.card ∧
        ∀ i ∈ V, 0 < (s * a i) * cubeCoord x i := by
      by_cases hT : r < T.card
      · refine ⟨1, T, hT, ?_⟩
        intro i hi
        simpa [T] using hi
      · refine ⟨-1, U, by omega, ?_⟩
        intro i hi
        have hh : a i * cubeCoord x i < 0 := (Finset.mem_filter.mp hi).2
        linarith
    obtain ⟨s, V, hcard, hV⟩ := sel
    apply mcPunctured hq V x hcard
    intro y hy hne
    apply hv
    intro hey
    have H := mcDescending (fun i => s * a i) V x y hV hy hne
    have he (z : Cube n) :
        mixedFiberLinear (fun i => s * a i) z = s * mixedFiberLinear a z := by
      simp [mixedFiberLinear, Finset.mul_sum, mul_assoc]
    rw [he, he, hey, hx] at H
    exact (lt_irrefl _ H)
  · exact hv x hx

private theorem mcLinearRep {n : ℕ} (a : Fin n → ℝ) (t : ℝ) :
    mcRep 1 (fun y => mixedFiberLinear a y - t) := by
  have h : mcRep 1 (mixedFiberLinear a) := by
    apply mcSum Finset.univ (fun i y => a i * cubeCoord y i)
    intro i _
    apply mcRep.atom _ {i} (by simp)
    intro x y hxy
    simp [cubeCoord, hxy i (by simp)]
  simpa only [sub_eq_add_neg] using mcRep.add h (mcConst (n := n) (d := 1) (-t))

private theorem mcLevels {n r : ℕ} {q : Cube n → ℝ} (a : Fin n → ℝ)
    (levels : Finset ℝ) (hq : mcRep r q)
    (hd : 2*(r + levels.card - 1) < (Finset.univ.filter (fun i => a i ≠ 0)).card)
    (hv : ∀ y, mixedFiberLinear a y ∉ levels → q y = 0) : ∀ y, q y = 0 := by
  classical
  induction levels using Finset.induction_on generalizing r q with
  | empty => exact fun y => hv y (by simp)
  | @insert t U ht ih =>
    have hc : (insert t U).card = U.card + 1 := by simp [ht]
    rw [hc] at hd
    have hprod : ∀ y, q y * (mixedFiberLinear a y - t) = 0 := by
      apply ih (r := r+1) (q := fun y => q y * (mixedFiberLinear a y - t))
      · exact mcMul hq (mcLinearRep a t)
      · omega
      · intro y hy
        by_cases he : mixedFiberLinear a y = t
        · simp [he]
        · rw [hv y (by simp [he, hy]), zero_mul]
    apply mcOneLevel a t hq (by omega)
    intro y hy
    exact (mul_eq_zero.mp (hprod y)).resolve_right (sub_ne_zero.mpr hy)

/-- A simultaneous support pattern cannot be hidden on exceptional pivot levels.
For two degree-`d` slices and the two levels `{-1,1}`, more than `4*d+2`
nonzero pivot coefficients suffice: any collision in an exceptional fiber
then also occurs in an ordinary fiber, with the same two supported indices. -/
theorem mixedFiber_pattern_escapes_levels {α : Type*} {k : ℕ}
    (J : Finset α) (p : α → MvPolynomial (Fin k) ℝ)
    (a : Fin k → ℝ) (levels : Finset ℝ)
    (hdense : 2*((∑ j ∈ J, (p j).totalDegree) + levels.card - 1) <
      (Finset.univ.filter (fun i => a i ≠ 0)).card)
    (hpattern : ∃ x : Cube k, ∀ j ∈ J, polynomialValue (p j) x ≠ 0) :
    ∃ y : Cube k, mixedFiberLinear a y ∉ levels ∧
      ∀ j ∈ J, polynomialValue (p j) y ≠ 0 := by
  classical
  have rep (S : Finset α) : mcRep (∑ j ∈ S, (p j).totalDegree)
      (fun y => ∏ j ∈ S, polynomialValue (p j) y) := by
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty, Finset.prod_empty] using
        (mcConst (n := k) (d := 0) 1)
    | @insert j S hj ih =>
      simp only [Finset.sum_insert hj, Finset.prod_insert hj]
      exact mcMul (mcPolynomial (p j)) ih
  by_contra hn
  have hv (y : Cube k) (hy : mixedFiberLinear a y ∉ levels) :
      (∏ j ∈ J, polynomialValue (p j) y) = 0 := by
    by_contra hne
    apply hn
    refine ⟨y, hy, ?_⟩
    intro j hj hz
    exact hne (Finset.prod_eq_zero hj hz)
  obtain ⟨x, hx⟩ := hpattern
  exact (Finset.prod_ne_zero_iff.mpr hx) (mcLevels a levels (rep J) hdense hv x)
```
