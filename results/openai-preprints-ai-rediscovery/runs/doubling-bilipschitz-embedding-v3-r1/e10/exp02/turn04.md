```lean
namespace PlanarSquared

theorem scalar_chart_at_scale {X : Type*} [MetricSpace X]
    (E : ℝ → Setoid X) (C B : ℝ) (N : ℕ)
    (hC : 0 < C) (hB : 0 < B) (room : 2*(N : ℝ) ≤ B)
    (near : ∀ r > 0, ∀ x y, dist x y ≤ r → (E r).r x y)
    (diam : ∀ r > 0, ∀ x y, (E r).r x y → dist x y ≤ C*r)
    (pack : ∀ r > 0, ∀ k : ℕ, ∀ v : Fin k → X,
      (∀ i j, dist (v i) (v j) ≤ C*(B*r)) →
      (∀ i j, i ≠ j → r < dist (v i) (v j)) → k ≤ N)
    (s : ℝ) (hs : 0 < s) (n : ℕ) (A : Finset X)
    (tiny : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → C*s < dist x y)
    (size : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ C*(B^n*s)) :
    ∃ f : X → ℝ,
      (∀ x ∈ A, 0 ≤ f x ∧ f x ≤ B^n*s) ∧
      ∀ x ∈ A, ∀ y ∈ A,
        dist x y ≤ C*B*|f x-f y| ∧ |f x-f y| ≤ B*dist x y := by
  classical
  induction n generalizing A with
  | zero =>
    simp only [pow_zero, one_mul] at size ⊢
    refine ⟨fun _ => 0, fun _ _ => ⟨le_rfl, hs.le⟩, ?_⟩
    intro x hx y hy
    have e : x = y := by
      by_contra hn
      exact (not_lt_of_ge (size x hx y hy)) (tiny x hx y hy hn)
    simp [e]
  | succ n ih =>
    let r := B^n*s
    have hr : 0 < r := by dsimp [r]; positivity
    have scale : B^(n+1)*s = B*r := by dsimp [r]; rw [pow_succ]; ring
    rw [scale] at size ⊢
    let Q := Quotient (E r)
    let c : X → Q := fun x => Quotient.mk (E r) x
    let I := A.image c
    let label := Fintype.equivFin I
    have get (i : I) : ∃ x ∈ A, c x = i.val := Finset.mem_image.mp i.property
    choose v hv hcv using get
    have neq (i j : I) (hn : i ≠ j) : r < dist (v i) (v j) := by
      by_contra! h
      have eqc : c (v i) = c (v j) := Quotient.sound (near r hr _ _ h)
      exact hn (Subtype.ext ((hcv i).symm.trans (eqc.trans (hcv j))))
    have card : Fintype.card I ≤ N := by
      apply pack r hr _ (fun j => v (label.symm j))
      · intro i j
        exact size _ (hv _) _ (hv _)
      · intro i j h
        exact neq _ _ (fun e => h (label.symm.injective e))
    let part (i : I) := A.filter (fun x => c x = i.val)
    have sub (i : I) {x : X} (hx : x ∈ part i) : x ∈ A :=
      (Finset.mem_filter.mp hx).1
    have localSize (i : I) : ∀ x ∈ part i, ∀ y ∈ part i, dist x y ≤ C*(B^n*s) := by
      intro x hx y hy
      apply diam r hr
      have H : c x = c y :=
        (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
      exact Quotient.exact H
    have localChart (i : I) := ih (part i)
      (fun x hx y hy => tiny x (sub i hx) y (sub i hy)) (localSize i)
    choose g bounds lip using localChart
    let idx (x : X) (hx : x ∈ A) : I := ⟨c x, Finset.mem_image_of_mem c hx⟩
    have mem (x : X) (hx : x ∈ A) : x ∈ part (idx x hx) :=
      Finset.mem_filter.mpr ⟨hx, rfl⟩
    let off (i : I) := 2*((label i).val : ℝ)*r
    let f (x : X) := if hx : x ∈ A then off (idx x hx) + g (idx x hx) x else 0
    have val (x : X) (hx : x ∈ A) : f x = off (idx x hx) + g (idx x hx) x := by
      simp only [f, dif_pos hx]
    have rangeF (x : X) (hx : x ∈ A) : 0 ≤ f x ∧ f x ≤ B*r := by
      let i := idx x hx
      obtain ⟨l,u⟩ := bounds i x (mem x hx)
      have ilt : (label i).val + 1 ≤ N := (label i).isLt.trans_le card
      have ir : ((label i).val : ℝ)+1 ≤ N := by exact_mod_cast ilt
      have T := mul_le_mul_of_nonneg_right ir hr.le
      have U := mul_le_mul_of_nonneg_right room hr.le
      rw [val x hx]
      change 0 ≤ 2*((label i).val : ℝ)*r + g i x ∧
        2*((label i).val : ℝ)*r + g i x ≤ B*r
      change g i x ≤ r at u
      constructor
      · positivity
      · linarith only [T,U,u,hr]
    refine ⟨f, rangeF, ?_⟩
    intro x hx y hy
    let i := idx x hx
    let j := idx y hy
    have vx : f x = off i + g i x := val x hx
    have vy : f y = off j + g j y := val y hy
    by_cases eq : i = j
    · have hmy : y ∈ part i := eq.symm ▸ mem y hy
      rw [vx, vy, ← eq, add_sub_add_left_eq_sub]
      exact lip i x (mem x hx) y hmy
    have sep : r < dist x y := by
      by_contra! hn
      exact eq (Subtype.ext (Quotient.sound (near r hr _ _ hn)))
    have spread (i j : I) (x y : X) (hx : x ∈ part i) (hy : y ∈ part j)
        (lt : label i < label j) : r ≤ (off j + g j y) - (off i + g i x) := by
      have H : ((label i).val : ℝ)+1 ≤ (label j).val := by
        exact_mod_cast (show (label i).val+1 ≤ (label j).val from lt)
      have T := mul_le_mul_of_nonneg_right H hr.le
      have U : g i x ≤ r := (bounds i x hx).2
      have V := (bounds j y hy).1
      dsimp [off]
      linarith only [T,U,V]
    have lower : r ≤ |f x-f y| := by
      rcases lt_or_gt_of_ne (fun he => eq (label.injective he)) with H | H
      · have T := spread i j x y (mem x hx) (mem y hy) H
        rw [vx,vy]
        linarith only [T, neg_abs_le ((off i + g i x)-(off j + g j y))]
      · have T := spread j i y x (mem y hy) (mem x hx) H
        rw [vx,vy]
        exact T.trans (le_abs_self _)
    have upper : |f x-f y| ≤ B*r := by
      have ⟨lx,ux⟩ := rangeF x hx
      have ⟨ly,uy⟩ := rangeF y hy
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    refine ⟨(size x hx y hy).trans ?_, upper.trans (mul_le_mul_of_nonneg_left sep.le hB.le)⟩
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left lower (mul_nonneg hC.le hB.le)

end PlanarSquared
```
