```lean
namespace MixedProfiles

private theorem variableNet {X : Type*} [PseudoMetricSpace X]
    (A : Finset X) (h : X → ℝ) (hn : ∀ x, 0 ≤ h x) :
    ∃ C : Finset X, C ⊆ A ∧
      (∀ p ∈ C, ∀ q ∈ C, p ≠ q → max (h p) (h q) / 16 ≤ dist p q) ∧
      ∀ x ∈ A, ∃ p ∈ C, dist x p ≤ max (h x) (h p) / 16 := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp, by simp⟩
  | @insert a A ha ih =>
    obtain ⟨C, hC, sep, cov⟩ := ih
    by_cases hit : ∃ p ∈ C, dist a p ≤ max (h a) (h p) / 16
    · refine ⟨C, fun p hp => Finset.mem_insert_of_mem (hC hp), sep, ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with he | hx
      · simpa only [he] using hit
      · exact cov x hx
    · have far (p : X) (hp : p ∈ C) : max (h a) (h p) / 16 ≤ dist a p :=
        le_of_not_ge (fun hh => hit ⟨p, hp, hh⟩)
      refine ⟨insert a C, Finset.insert_subset_insert _ hC, ?_, ?_⟩
      · intro p hp q hq hne
        rcases Finset.mem_insert.mp hp with he | hp <;>
          rcases Finset.mem_insert.mp hq with he' | hq
        · exact (hne (he.trans he'.symm)).elim
        · rw [he]
          exact far q hq
        · rw [he', max_comm, dist_comm]
          exact far p hp
        · exact sep p hp q hq hne
      · intro x hx
        rcases Finset.mem_insert.mp hx with he | hx
        · subst x
          refine ⟨a, Finset.mem_insert_self .., ?_⟩
          simpa only [dist_self, max_self] using
            div_nonneg (hn a) (by norm_num : (0 : ℝ) ≤ 16)
        · obtain ⟨p, hp, hd⟩ := cov x hx
          exact ⟨p, Finset.mem_insert_of_mem hp, hd⟩

private theorem palette {X : Type*} (C : Finset X) (N : ℕ) (edge : X → X → Prop)
    (sym : ∀ p q, edge p q → edge q p)
    (degree : ∀ p ∈ C, ∀ B : Finset X, B ⊆ C → (∀ q ∈ B, edge p q) → B.card ≤ N) :
    ∃ col : X → Fin (N+1), ∀ p ∈ C, ∀ q ∈ C, p ≠ q → edge p q → col p ≠ col q := by
  classical
  have aux (T : Finset X) : T ⊆ C →
      ∃ col : X → Fin (N+1), ∀ p ∈ T, ∀ q ∈ T, p ≠ q → edge p q → col p ≠ col q := by
    induction T using Finset.induction_on with
    | empty => exact fun _ => ⟨fun _ => 0, by simp⟩
    | @insert a T ha ih =>
      intro hsub
      have hT : T ⊆ C := fun q hq => hsub (Finset.mem_insert_of_mem hq)
      obtain ⟨f, hf⟩ := ih hT
      let B := T.filter (edge a)
      have hB := degree a (hsub (Finset.mem_insert_self ..)) B
        (fun q hq => hT (Finset.mem_filter.mp hq).1)
        (fun q hq => (Finset.mem_filter.mp hq).2)
      have hc : (B.image f).card ≤ N := Finset.card_image_le.trans hB
      obtain ⟨t, ht⟩ : ∃ t : Fin (N+1), t ∉ B.image f := by
        by_contra! H
        have hle := Finset.card_le_card
          (show (Finset.univ : Finset (Fin (N+1))) ⊆ B.image f from fun z _ => H z)
        simp only [Finset.card_univ, Fintype.card_fin] at hle
        omega
      have off (q : X) (hq : q ∈ T) (he : edge a q) : t ≠ f q := by
        intro heq
        exact ht (Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, he⟩, heq.symm⟩)
      refine ⟨fun z => if z = a then t else f z, ?_⟩
      intro p hp q hq hne he
      by_cases hpa : p = a
      · subst p
        simp only [if_pos rfl, if_neg hne.symm]
        exact off q ((Finset.mem_insert.mp hq).resolve_left hne.symm) he
      by_cases hqa : q = a
      · subst q
        simp only [if_pos rfl, if_neg hpa]
        exact (off p ((Finset.mem_insert.mp hp).resolve_left hpa) (sym p a he)).symm
      simp only [if_neg hpa, if_neg hqa]
      exact hf p ((Finset.mem_insert.mp hp).resolve_left hpa)
        q ((Finset.mem_insert.mp hq).resolve_left hqa) hne he
  exact aux C (fun _ hx => hx)

private theorem distanceCoordinate {X : Type*} [PseudoMetricSpace X] (C : Finset X) :
    ∃ g : X → ℝ, (∀ x y, |g x - g y| ≤ dist x y) ∧
      (∀ x, ∀ c ∈ C, g x ≤ dist x c) ∧
      ∀ x t, C.Nonempty → (∀ c ∈ C, t ≤ dist x c) → t ≤ g x := by
  classical
  by_cases hc : C.Nonempty
  · choose p hp hmin using fun x : X => C.exists_min_image (fun c => dist x c) hc
    refine ⟨fun x => dist x (p x), ?_, hmin, fun x t _ h => h _ (hp x)⟩
    intro x y
    have U := (hmin x (p y) (hp y)).trans (dist_triangle x y (p y))
    have V := (hmin y (p x) (hp x)).trans (dist_triangle y x (p x))
    apply abs_le.mpr
    constructor <;> linarith only [U, V, dist_comm x y]
  · refine ⟨fun _ => 0, ?_, fun _ c h => (hc ⟨c, h⟩).elim, fun _ _ H => (hc H).elim⟩
    intro x y
    simpa only [sub_self, abs_zero] using (dist_nonneg : 0 ≤ dist x y)

private theorem heightDetector {S : Set RealL2} {b : ℕ} (hb : DoublingAtMost S b)
    (A : Finset S) (h : S → ℝ) (hn : ∀ x, 0 ≤ h x)
    (lip : ∀ x y, |h x - h y| ≤ dist x y)
    (K : ℝ) (hK : 1 ≤ K) (n : ℕ) (hnn : 1024*(K+1) < (2:ℝ)^n) :
    ∃ g : Option (Fin (b^n+1)) → S → ℝ,
      (∀ i x y, |g i x - g i y| ≤ dist x y) ∧
      ∀ x ∈ A, ∀ y : S, 0 < h x → h x ≤ dist x y → dist x y ≤ K*h x →
        ∃ i, h x ≤ 4*|g i x - g i y| := by
  classical
  obtain ⟨C, hsub, sep, cov⟩ := variableNet (A.filter (fun x => 0 < h x)) h hn
  let edge (p q : S) := max (h p) (h q) ≤ 8*min (h p) (h q) ∧
    dist p q ≤ (4*(K+1))*min (h p) (h q)
  have sym (p q : S) (he : edge p q) : edge q p := by
    simpa only [edge, max_comm (h q) (h p), min_comm (h q) (h p), dist_comm q p] using he
  have degree (p : S) (hp : p ∈ C) (B : Finset S) (hB : B ⊆ C)
      (hedge : ∀ q ∈ B, edge p q) : B.card ≤ b^n := by
    have hp0 : 0 < h p := (Finset.mem_filter.mp (hsub hp)).2
    apply prism_pack_labels hb (fun q : S => q) (h p/256) (by positivity) n p B
    · intro q hq
      have H := (hedge q hq).2
      have M := mul_le_mul_of_nonneg_left (min_le_left (h p) (h q))
        (show 0 ≤ 4*(K+1) by linarith)
      have T := mul_lt_mul_of_pos_right hnn hp0
      change dist q p < _
      rw [dist_comm q p]
      linarith only [H, M, T]
    · intro q hq z hz hne
      have H := (hedge q hq).1
      have M := mul_le_mul_of_nonneg_left (min_le_right (h p) (h q))
        (by norm_num : (0:ℝ) ≤ 8)
      have T := sep q (hB hq) z (hB hz) hne
      change 2*(h p/256) ≤ dist q z
      linarith only [H, M, T, le_max_left (h p) (h q), le_max_left (h q) (h z)]
  obtain ⟨col, proper⟩ := palette C (b^n) edge sym degree
  let T (t : Fin (b^n+1)) := C.filter (fun p => col p = t)
  choose g glip gupper glower using fun t => distanceCoordinate (T t)
  let F : Option (Fin (b^n+1)) → S → ℝ
    | none => h
    | some t => g t
  refine ⟨F, ?_, ?_⟩
  · intro i
    cases i with
    | none => exact lip
    | some t => exact glip t
  · intro x hx y hx0 hxlo hxhi
    by_cases H : h x ≤ 4*|h x - h y|
    · exact ⟨none, H⟩
    obtain ⟨p, hp, hxp⟩ := cov x (Finset.mem_filter.mpr ⟨hx, hx0⟩)
    have L := abs_le.mp (lip x p)
    have near : dist x p ≤ h x/8 := by
      rcases le_total (h x) (h p) with hh | hh
      · rw [max_eq_right hh] at hxp
        linarith only [hxp, L.1, hx0]
      · rw [max_eq_left hh] at hxp
        linarith only [hxp, hx0]
    have hm : |h x - h y| ≤ h x/4 := by linarith only [H]
    have Y := abs_le.mp hm
    have hpT : p ∈ T (col p) := Finset.mem_filter.mpr ⟨hp, rfl⟩
    have low : h x/2 ≤ g (col p) y := by
      apply glower _ _ _ ⟨p, hpT⟩
      intro q hq
      obtain ⟨hqC, eqc⟩ := Finset.mem_filter.mp hq
      by_contra! close
      have Q := abs_le.mp (lip y q)
      have hne : p ≠ q := by
        intro he
        subst q
        have tri := dist_triangle x p y
        rw [dist_comm p y] at tri
        linarith only [near, close, hxlo, tri, hx0]
      have m : h x/4 ≤ min (h p) (h q) :=
        le_min (by linarith only [L.2, near, hx0]) (by linarith only [Y.2, Q.2, close])
      have M : max (h p) (h q) ≤ 2*h x :=
        max_le (by linarith only [L.1, near, hx0]) (by linarith only [Y.1, Q.1, close, hx0])
      have he : edge p q := by
        constructor
        · linarith only [m, M]
        · have e := mul_le_mul_of_nonneg_left m (show 0 ≤ 4*(K+1) by linarith)
          have a := dist_triangle p x q
          rw [dist_comm p x] at a
          linarith only [a, dist_triangle x y q, hxhi, near, close, e, hx0]
      exact proper p hp q hqC hne he eqc.symm
    refine ⟨some (col p), ?_⟩
    change h x ≤ 4*|g (col p) x - g (col p) y|
    linarith only [low, gupper (col p) x p hpT, near, hx0,
      neg_abs_le (g (col p) x - g (col p) y)]

private theorem scalarTri (a b c : ℝ) : |a-c| ≤ |a-b| + |b-c| := by
  simpa only [Real.dist_eq] using dist_triangle a b c

/-- On a finite doubling sample, scalar profiles need not match their indices across a
pair. A mixed gap comparable to the pair distance suffices. The resulting number of
ordinary coordinates is independent of the sample size and the range of scales. -/
theorem mixed_profile_detectors {S : Set RealL2} {b : ℕ} (hb : DoublingAtMost S b)
    (A : Finset S) (m n : ℕ) (R : ℝ) (hR : 1 ≤ R)
    (hn : 1024*(4*R+1) < (2:ℝ)^n)
    (u : Fin m → S → ℝ) (hu : ∀ i x y, |u i x - u i y| ≤ dist x y)
    (mixed : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∃ i j : Fin m,
      dist x y ≤ R*|u i x - u j y| ∧ |u i x - u j y| ≤ dist x y) :
    ∃ g : (Fin m ⊕ (Fin m × Fin m × Option (Fin (b^n+1)))) → S → ℝ,
      (∀ i x y, |g i x - g i y| ≤ dist x y) ∧
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∃ i, dist x y ≤ 16*R*|g i x - g i y| := by
  classical
  let h (i j : Fin m) (x : S) := |u i x - u j x|/2
  have hnon (i j : Fin m) (x : S) : 0 ≤ h i j x := div_nonneg (abs_nonneg _) (by norm_num)
  have upper (i j : Fin m) (x y : S) : h i j x - h i j y ≤ dist x y := by
    change |u i x - u j x|/2 - |u i y - u j y|/2 ≤ dist x y
    linarith only [scalarTri (u i x) (u i y) (u j x),
      scalarTri (u i y) (u j y) (u j x), hu i x y, hu j y x, dist_comm y x]
  have hlip (i j : Fin m) (x y : S) : |h i j x - h i j y| ≤ dist x y :=
    abs_le.mpr ⟨by linarith only [upper i j y x, dist_comm y x], upper i j x y⟩
  choose G Glip Gsep using fun (i j : Fin m) =>
    heightDetector hb A (h i j) (hnon i j) (hlip i j) (4*R) (by linarith) n hn
  refine ⟨Sum.elim u (fun t => G t.1 t.2.1 t.2.2), ?_, ?_⟩
  · intro t
    cases t with
    | inl i => exact hu i
    | inr t => exact Glip t.1 t.2.1 t.2.2
  · intro x hx y hy hne
    obtain ⟨i, j, lo, hi⟩ := mixed x hx y hy hne
    have R0 : 0 ≤ R := by linarith
    by_cases H : dist x y ≤ 2*R*|u j x - u j y|
    · refine ⟨Sum.inl j, ?_⟩
      change dist x y ≤ 16*R*|u j x - u j y|
      linarith only [H, mul_nonneg R0 (abs_nonneg (u j x - u j y))]
    have large : dist x y ≤ 4*R*h i j x := by
      change dist x y ≤ 4*R*(|u i x-u j x|/2)
      have T := mul_le_mul_of_nonneg_left (scalarTri (u i x) (u j x) (u j y)) R0
      linarith only [T, lo, H]
    have small : h i j x ≤ dist x y := by
      change |u i x-u j x|/2 ≤ dist x y
      linarith only [scalarTri (u i x) (u j y) (u j x), hi, hu j y x, dist_comm y x]
    have pos : 0 < h i j x := by
      by_contra! hh
      exact (not_le_of_gt (dist_pos.mpr hne))
        (large.trans (mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 4*R) hh))
    obtain ⟨t, ht⟩ := Gsep i j x hx y pos small large
    refine ⟨Sum.inr (i, j, t), ?_⟩
    change dist x y ≤ 16*R*|G i j t x - G i j t y|
    have T := mul_le_mul_of_nonneg_left ht (show 0 ≤ 4*R by linarith)
    linarith only [large, T]

end MixedProfiles
```
