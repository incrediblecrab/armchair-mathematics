```lean
set_option maxHeartbeats 1600000 in
theorem block_threshold_sum_reduction {b k n : ℕ}
    (e : (Fin (k+1) × Fin b) ≃ Fin n) (g : Cube b → ℝ) :
    ∃ F : ℕ → ℝ → ℝ,
      (∀ j, Monotone (F j)) ∧
      (∀ u, (F 0 u)^2 ≤ 1) ∧
      (∀ j u, F (j+1) u =
        ∑ x : Cube b, ((2 : ℝ)^b)⁻¹ * F j (u + g x)) ∧
      ∀ t : ℝ,
        averageSensitivity (fun x : Cube n => thresholdSign
          (t + ∑ a : Fin (k+1), g (fun i => x (e (a,i))))) =
        ((k : ℝ)+1) * (∑ i : Fin b, ∑ x : Cube b, ((2 : ℝ)^b)⁻¹ *
          |F k (t + g x) - F k (t + g (flipAt i x))|) := by
  classical
  let w : ℝ := ((2 : ℝ)^b)⁻¹
  let T (u : ℝ) : ℝ := if 0 ≤ u then 1 else 0
  let total (j : ℕ) (y : Fin j → Cube b) : ℝ := ∑ l : Fin j, g (y l)
  let F (j : ℕ) (u : ℝ) : ℝ :=
    ∑ y : Fin j → Cube b, w^j * T (u + total j y)
  let cutEquiv (j : ℕ) : (Cube b × (Fin j → Cube b)) ≃ (Fin (j+1) → Cube b) := {
    toFun := fun z => Fin.cons z.1 z.2
    invFun := fun y => (y 0, fun l => y l.succ)
    left_inv := by rintro ⟨x,y⟩; simp
    right_inv := by
      intro y
      funext l
      refine Fin.cases ?_ (fun m => ?_) l <;> simp
  }
  have total_cons (j : ℕ) (x : Cube b) (y : Fin j → Cube b) :
      total (j+1) (Fin.cons x y) = g x + total j y := by
    simp [total, Fin.sum_univ_succ]
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have mT : Monotone T := by
    intro u v huv
    by_cases hu : 0 ≤ u
    · simp [T, hu, hu.trans huv]
    · simp only [T, if_neg hu]
      split <;> norm_num
  have hm (j : ℕ) : Monotone (F j) := by
    intro u v huv
    exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
      (mT (show u + total j y ≤ v + total j y by linarith only [huv]))
      (pow_nonneg hw j)
  refine ⟨F, hm, ?_, ?_, ?_⟩
  · intro u
    have h : (T u)^2 ≤ 1 := by dsimp only [T]; split <;> norm_num
    simpa [F, total] using h
  · intro j u
    change (∑ y : Fin (j+1) → Cube b, w^(j+1) * T (u + total (j+1) y)) = _
    rw [← (cutEquiv j).sum_comp
      (fun y => w^(j+1) * T (u + total (j+1) y)), Fintype.sum_prod_type]
    change (∑ x : Cube b, ∑ y : Fin j → Cube b,
      w^(j+1) * T (u + total (j+1) (Fin.cons x y))) =
      ∑ x : Cube b, w * (∑ y : Fin j → Cube b, w^j * T ((u + g x) + total j y))
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [total_cons, ← add_assoc, pow_succ]
    ring
  · intro t
    let value (x : Cube n) : ℝ :=
      t + ∑ l : Fin (k+1), g (fun i => x (e (l,i)))
    let f (x : Cube n) := thresholdSign (value x)
    let pack (a : Fin (k+1)) : (Fin (k+1) → Cube b) ≃ Cube n := {
      toFun := fun y h => y ((Equiv.swap a 0) (e.symm h).1) (e.symm h).2
      invFun := fun x l i => x (e ((Equiv.swap a 0) l,i))
      left_inv := by intro y; funext l i; simp
      right_inv := by intro x; funext h; simp
    }
    let chart (a : Fin (k+1)) := (cutEquiv k).trans (pack a)
    have ev (a : Fin (k+1)) (z : Cube b × (Fin k → Cube b)) (l : Fin (k+1))
        (i : Fin b) :
        chart a z (e (l,i)) = (cutEquiv k z) ((Equiv.swap a 0) l) i := by
      change (cutEquiv k z) ((Equiv.swap a 0) (e.symm (e (l,i))).1)
        (e.symm (e (l,i))).2 = _
      rw [e.symm_apply_apply]
    have valueChart (a : Fin (k+1)) (z : Cube b × (Fin k → Cube b)) :
        value (chart a z) = (t + g z.1) + total k z.2 := by
      dsimp only [value]
      simp_rw [ev]
      change t + (∑ l : Fin (k+1), g ((cutEquiv k z) ((Equiv.swap a 0) l))) = _
      rw [(Equiv.swap a 0).sum_comp (fun l => g ((cutEquiv k z) l))]
      change t + total (k+1) (Fin.cons z.1 z.2) = _
      rw [total_cons, add_assoc]
    have chartFlip (a : Fin (k+1)) (i : Fin b) (z : Cube b × (Fin k → Cube b)) :
        flipAt (e (a,i)) (chart a z) = chart a (flipAt i z.1, z.2) := by
      funext h
      obtain ⟨⟨l,j⟩,rfl⟩ := e.surjective h
      by_cases hl : l = a
      · subst l
        by_cases hj : j = i
        · subst j
          simp [flipAt, ev, cutEquiv]
        · have hd : e (a,j) ≠ e (a,i) := fun h => hj (congrArg Prod.snd (e.injective h))
          simp [flipAt, ev, cutEquiv, hd, hj]
      · have hd : e (l,j) ≠ e (a,i) := fun h => hl (congrArg Prod.fst (e.injective h))
        have hs : (Equiv.swap a 0) l ≠ 0 := by
          intro h
          apply hl
          apply (Equiv.swap a 0).injective
          simpa using h
        have same : ∀ m : Fin (k+1), m ≠ 0 →
            (cutEquiv k z) m = (cutEquiv k (flipAt i z.1, z.2)) m := by
          intro m
          refine Fin.cases ?_ (fun j => ?_) m
          · intro h; exact (h rfl).elim
          · intro _; simp [cutEquiv]
        change Function.update (chart a z) (e (a,i)) (!(chart a z (e (a,i))))
          (e (l,j)) = _
        rw [Function.update_of_ne hd, ev, ev]
        exact congrFun (same _ hs) j
    have hn : n = (k+1)*b := by
      simpa only [Fintype.card_prod, Fintype.card_fin] using (Fintype.card_congr e).symm
    have hnw : ((2 : ℝ)^n)⁻¹ = w * w^k := by
      rw [hn, Nat.mul_comm (k+1) b, pow_mul, ← inv_pow, pow_succ]
      change w^k * w = w * w^k
      exact mul_comm _ _
    have delta (u v : ℝ) :
        (if thresholdSign u ≠ thresholdSign v then (1 : ℝ) else 0) = |T u - T v| := by
      by_cases hu : 0 ≤ u <;> by_cases hv : 0 ≤ v <;> norm_num [thresholdSign, T, hu, hv]
    have dir (h : Fin n) :
        ((sensitiveVertices f h).card : ℝ) / (2 : ℝ)^n =
        ∑ x : Cube n, ((2 : ℝ)^n)⁻¹ * |T (value x) - T (value (flipAt h x))| := by
      have hc : (∑ x : Cube n, |T (value x) - T (value (flipAt h x))|) =
          ((sensitiveVertices f h).card : ℝ) := by
        calc
          _ = ∑ x : Cube n, if f x ≠ f (flipAt h x) then (1 : ℝ) else 0 := by
            exact Finset.sum_congr rfl fun x _ => (delta _ _).symm
          _ = _ := by simp [sensitiveVertices, ← Finset.sum_filter]
      rw [← Finset.mul_sum, hc, div_eq_mul_inv, mul_comm]
    have ordered (u v : ℝ) (h : v ≤ u) :
        (∑ y : Fin k → Cube b, w^k *
          |T (u + total k y) - T (v + total k y)|) = |F k u - F k v| := by
      rw [abs_of_nonneg (sub_nonneg.mpr (hm k h))]
      change _ = (∑ y : Fin k → Cube b, w^k * T (u + total k y)) -
        ∑ y : Fin k → Cube b, w^k * T (v + total k y)
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro y _
      rw [abs_of_nonneg (sub_nonneg.mpr (mT
        (show v + total k y ≤ u + total k y by linarith only [h]))), mul_sub]
    have avgAbs (u v : ℝ) :
        (∑ y : Fin k → Cube b, w^k *
          |T (u + total k y) - T (v + total k y)|) = |F k u - F k v| := by
      rcases le_total v u with h | h
      · exact ordered u v h
      · calc
          _ = ∑ y : Fin k → Cube b, w^k *
                |T (v + total k y) - T (u + total k y)| := by
            exact Finset.sum_congr rfl fun y _ => congrArg (w^k * ·) (abs_sub_comm _ _)
          _ = _ := (ordered v u h).trans (abs_sub_comm _ _)
    have fiber (a : Fin (k+1)) (i : Fin b) :
        ((sensitiveVertices f (e (a,i))).card : ℝ) / (2 : ℝ)^n =
        ∑ x : Cube b, w * |F k (t + g x) - F k (t + g (flipAt i x))| := by
      rw [dir, ← (chart a).sum_comp (fun x => ((2 : ℝ)^n)⁻¹ *
        |T (value x) - T (value (flipAt (e (a,i)) x))|), Fintype.sum_prod_type]
      change (∑ x : Cube b, ∑ y : Fin k → Cube b, ((2 : ℝ)^n)⁻¹ *
        |T (value (chart a (x,y))) -
         T (value (flipAt (e (a,i)) (chart a (x,y))))|) = _
      apply Finset.sum_congr rfl
      intro x _
      rw [← avgAbs (t + g x) (t + g (flipAt i x)), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      simp only [chartFlip, valueChart, hnw, mul_assoc]
    change (∑ h : Fin n, ((sensitiveVertices f h).card : ℝ) / (2 : ℝ)^n) = _
    rw [← e.sum_comp (fun h => ((sensitiveVertices f h).card : ℝ) / (2 : ℝ)^n),
      Fintype.sum_prod_type]
    change (∑ a : Fin (k+1), ∑ i : Fin b,
      ((sensitiveVertices f (e (a,i))).card : ℝ) / (2 : ℝ)^n) = _
    simp_rw [fiber]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_succ, w]
```
