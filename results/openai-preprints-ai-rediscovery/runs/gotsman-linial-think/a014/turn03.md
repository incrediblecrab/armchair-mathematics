```lean
set_option maxHeartbeats 4000000 in
theorem partialInfluence_of_recoded_reads
    {n : ℕ} {ι : Type*} [Fintype ι] (v : ι → Fin n)
    (q : Cube n → ℝ) (e : Cube n ≃ Cube n) (k : ℕ)
    (hr : ∀ j : Fin n, ∃ s : Finset ι, s.card ≤ k ∧
      ∀ i ∉ s, ∀ x y : Cube n, (∀ l : Fin n, l ≠ j → x l = y l) →
        q (e x) - q (flipAt (v i) (e x)) =
        q (e y) - q (flipAt (v i) (e y))) :
    (∑ i : ι, ((sensitiveVertices (fun x => thresholdSign (q x)) (v i)).card : ℝ) /
      (2 : ℝ)^n) ≤ Real.sqrt ((Fintype.card ι : ℝ) * k) := by
  classical
  have energy (m : ℕ) (g : ι → Cube m → ℝ)
      (hz : ∀ i, (∑ x : Cube m, g i x) = 0)
      (hread : ∀ j : Fin m, ∃ s : Finset ι, s.card ≤ k ∧
        ∀ i ∉ s, ∀ x y : Cube m, (∀ l : Fin m, l ≠ j → x l = y l) →
          g i x = g i y) :
      (∑ x : Cube m, (∑ i, g i x)^2) ≤
        (k : ℝ) * ∑ x : Cube m, ∑ i, (g i x)^2 := by
    induction m with
    | zero =>
      have hzero (i : ι) (x : Cube 0) : g i x = 0 := by
        have hu : (Finset.univ : Finset (Cube 0)) = {x} := by
          ext y
          constructor
          · intro _
            exact Finset.mem_singleton.mpr (Subsingleton.elim y x)
          · intro _
            exact Finset.mem_univ y
        have h := hz i
        rw [hu, Finset.sum_singleton] at h
        exact h
      simp [hzero]
    | succ m ih =>
      have splitSum (F : Cube (m+1) → ℝ) :
          (∑ x, F x) = (∑ x : Cube m, F (Fin.cons false x)) +
            ∑ x : Cube m, F (Fin.cons true x) := by
        rw [← (blockSplitCube m).sum_comp F, Fintype.sum_prod_type, Fintype.sum_bool] <;>
          first | rfl | exact add_comm _ _
      let lo (i : ι) (x : Cube m) := g i (Fin.cons false x)
      let hi (i : ι) (x : Cube m) := g i (Fin.cons true x)
      let a (i : ι) (x : Cube m) := lo i x + hi i x
      let b (i : ι) (x : Cube m) := lo i x - hi i x
      have hza (i : ι) : (∑ x, a i x) = 0 := by
        simpa only [a, lo, hi, Finset.sum_add_distrib] using
          (splitSum (g i)).symm.trans (hz i)
      have hra (j : Fin m) : ∃ s : Finset ι, s.card ≤ k ∧
          ∀ i ∉ s, ∀ x y : Cube m, (∀ l : Fin m, l ≠ j → x l = y l) →
            a i x = a i y := by
        obtain ⟨s, hs, h⟩ := hread j.succ
        refine ⟨s, hs, ?_⟩
        intro i his x y hxy
        have heq (t : Bool) : g i (Fin.cons t x) = g i (Fin.cons t y) := by
          apply h i his
          intro l
          refine Fin.cases ?_ (fun u => ?_) l
          · intro _
            simp
          · intro hu
            simpa using hxy u (fun eq => hu (congrArg Fin.succ eq))
        exact congrArg₂ (· + ·) (heq false) (heq true)
      have ha := ih a hza hra
      obtain ⟨s, hs, h⟩ := hread 0
      have hb0 {i : ι} (his : i ∉ s) (x : Cube m) : b i x = 0 := by
        apply sub_eq_zero.mpr
        apply h i his
        intro l
        refine Fin.cases ?_ (fun u => ?_) l
        · intro hn
          exact (hn rfl).elim
        · intro _
          simp
      have hb1 (x : Cube m) :
          (∑ i, b i x)^2 ≤ (k : ℝ) * ∑ i, (b i x)^2 := by
        have he : (∑ i ∈ s, b i x) = ∑ i, b i x :=
          Finset.sum_subset (Finset.subset_univ s) (fun i _ his => hb0 his x)
        rw [← he]
        calc
          _ ≤ (s.card : ℝ) * ∑ i ∈ s, (b i x)^2 := by
            simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => b i x)
          _ ≤ _ := mul_le_mul (by exact_mod_cast hs)
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
              (fun i _ _ => sq_nonneg (b i x)))
            (Finset.sum_nonneg fun i _ => sq_nonneg _) (by positivity)
      have hb := Finset.sum_le_sum (s := (Finset.univ : Finset (Cube m))) (fun x _ => hb1 x)
      rw [← Finset.mul_sum] at hb
      have id2 (u w : ℝ) : (u+w)^2 + (u-w)^2 = 2*u^2 + 2*w^2 := by ring
      have lhs (x : Cube m) : (∑ i, a i x)^2 + (∑ i, b i x)^2 =
          2*(∑ i, lo i x)^2 + 2*(∑ i, hi i x)^2 := by
        simp only [a, b, Finset.sum_add_distrib, Finset.sum_sub_distrib, id2]
      have rhs (x : Cube m) : (∑ i, (a i x)^2) + (∑ i, (b i x)^2) =
          2*(∑ i, (lo i x)^2) + 2*(∑ i, (hi i x)^2) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => id2 _ _
      have hab := add_le_add ha hb
      rw [← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib] at hab
      simp only [lhs, rhs, Finset.sum_add_distrib, ← Finset.mul_sum] at hab
      rw [splitSum (fun x => (∑ i, g i x)^2), splitSum (fun x => ∑ i, (g i x)^2)]
      change (∑ x, (∑ i, lo i x)^2) + (∑ x, (∑ i, hi i x)^2) ≤
        (k : ℝ) * ((∑ x, ∑ i, (lo i x)^2) + ∑ x, ∑ i, (hi i x)^2)
      linarith only [hab]

  let sg (u : ℝ) : ℝ := if 0 < u then 1 else if u < 0 then -1 else 0
  let f (x : Cube n) := thresholdSign (q x)
  let A (i : ι) (x : Cube n) := sg (q x - q (flipAt (v i) x))
  have pair (a b : ℝ) :
      sg (a-b) + sg (b-a) = 0 ∧
      thresholdSign a * sg (a-b) + thresholdSign b * sg (b-a) =
        (if thresholdSign a ≠ thresholdSign b then (2 : ℝ) else 0) := by
    dsimp only [sg, thresholdSign]
    constructor <;> split_ifs <;> norm_num at * <;> linarith
  have back (j : Fin n) (x : Cube n) : flipAt j (flipAt j x) = x := by
    funext l
    by_cases h : l = j
    · subst l
      simp [flipAt]
    · simp [flipAt, h]
  have flipSum (j : Fin n) (F : Cube n → ℝ) :
      (∑ x : Cube n, F (flipAt j x)) = ∑ x, F x :=
    (show Cube n ≃ Cube n from ⟨flipAt j, flipAt j, back j, back j⟩).sum_comp F
  have hz (i : ι) : (∑ x, A i x) = 0 := by
    have hp (x : Cube n) : A i x + A i (flipAt (v i) x) = 0 := by
      simpa only [A, back] using (pair (q x) (q (flipAt (v i) x))).1
    have h : (∑ x : Cube n, (A i x + A i (flipAt (v i) x))) = 0 := by simp [hp]
    rw [Finset.sum_add_distrib, flipSum (v i) (A i)] at h
    linarith
  have flux (i : ι) :
      ((sensitiveVertices f (v i)).card : ℝ) = ∑ x, f x * A i x := by
    have hp (x : Cube n) :
        f x * A i x + f (flipAt (v i) x) * A i (flipAt (v i) x) =
          (if f x ≠ f (flipAt (v i) x) then (2 : ℝ) else 0) := by
      simpa only [A, f, back] using (pair (q x) (q (flipAt (v i) x))).2
    have h := Finset.sum_congr (s₁ := (Finset.univ : Finset (Cube n))) rfl (fun x _ => hp x)
    rw [Finset.sum_add_distrib, flipSum (v i) (fun x => f x * A i x)] at h
    have hc : (∑ x : Cube n, if f x ≠ f (flipAt (v i) x) then (2 : ℝ) else 0) =
        ((sensitiveVertices f (v i)).card : ℝ) * 2 := by
      rw [← Finset.sum_filter]
      simp [sensitiveVertices, nsmul_eq_mul]
    rw [hc] at h
    linarith only [h]
  have hE := energy n (fun i x => A i (e x))
    (fun i => (e.sum_comp (A i)).trans (hz i)) (by
      intro j
      obtain ⟨s, hs, h⟩ := hr j
      exact ⟨s, hs, fun i his x y hxy => congrArg sg (h i his x y hxy)⟩)
  rw [e.sum_comp (fun x => (∑ i, A i x)^2), e.sum_comp (fun x => ∑ i, (A i x)^2)] at hE
  have hcard : (Fintype.card (Cube n) : ℝ) = (2 : ℝ)^n := by simp [Cube]
  have hA (i : ι) (x : Cube n) : (A i x)^2 ≤ 1 := by
    dsimp only [A, sg]
    split_ifs <;> norm_num
  have hcount : (∑ x : Cube n, ∑ i, (A i x)^2) ≤ (2 : ℝ)^n * Fintype.card ι := by
    calc
      _ ≤ ∑ _x : Cube n, ∑ _i : ι, (1 : ℝ) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ => hA i x
      _ = _ := by simp [nsmul_eq_mul]
  have hf (x : Cube n) : (f x)^2 = 1 := by
    dsimp only [f, thresholdSign]
    split_ifs <;> norm_num
  have hb : (∑ x : Cube n, f x * ∑ i, A i x)^2 ≤
      (Real.sqrt ((Fintype.card ι : ℝ) * k) * (2 : ℝ)^n)^2 := by
    calc
      _ ≤ (∑ x : Cube n, (f x)^2) * ∑ x : Cube n, (∑ i, A i x)^2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ (2 : ℝ)^n * ((k : ℝ) * ((2 : ℝ)^n * Fintype.card ι)) := by
        simp only [hf, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard]
        exact mul_le_mul_of_nonneg_left
          (hE.trans (mul_le_mul_of_nonneg_left hcount (by positivity))) (by positivity)
      _ = _ := by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  rw [← Finset.sum_div]
  apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ)^n)).mpr
  change (∑ i, ((sensitiveVertices f (v i)).card : ℝ)) ≤ _
  simp_rw [flux]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have hpos : 0 ≤ Real.sqrt ((Fintype.card ι : ℝ) * k) * (2 : ℝ)^n := by positivity
  exact (le_abs_self _).trans (by simpa only [abs_of_nonneg hpos] using (sq_le_sq.mp hb))

set_option maxHeartbeats 4000000 in
/-- A linear combination of parity-basis monomials may be perturbed by an
arbitrary function of exceptional coordinates. Only the exceptional coordinates
pay the trivial unit bound; outside them the cost is the square root of the
number of coordinates times the largest active mask size there. -/
theorem influence_parity_basis_with_exceptions
    {n d : ℕ} (M : Fin n → Finset (Fin n)) (a : Fin n → ℝ)
    (bad : Finset (Fin n)) (r : Cube n → ℝ)
    (hsep : ∀ x y : Cube n, (∀ j : Fin n,
      (∏ l ∈ M j, cubeCoord x l) = ∏ l ∈ M j, cubeCoord y l) → x = y)
    (hsize : ∀ j, a j ≠ 0 → (M j \ bad).card ≤ d)
    (hr : ∀ i ∉ bad, ∀ x : Cube n, r (flipAt i x) = r x) :
    averageSensitivity (fun x => thresholdSign
      (r x + ∑ j : Fin n, a j * ∏ l ∈ M j, cubeCoord x l)) ≤
      (bad.card : ℝ) + Real.sqrt (((badᶜ : Finset (Fin n)).card : ℝ) * d) := by
  classical
  let χ (s : Finset (Fin n)) (x : Cube n) := ∏ l ∈ s, cubeCoord x l
  let enc (x : Cube n) : Cube n := fun j => decide (χ (M j) x = 1)
  have spin (x : Cube n) (l : Fin n) : cubeCoord x l = 1 ∨ cubeCoord x l = -1 := by
    cases h : x l <;> simp [cubeCoord, h]
  have binary (s : Finset (Fin n)) (x : Cube n) : χ s x = 1 ∨ χ s x = -1 := by
    induction s using Finset.induction_on with
    | empty => simp [χ]
    | @insert l s hl ih =>
      simp only [χ, Finset.prod_insert hl] at ih ⊢
      rcases spin x l with h | h <;> rcases ih with h' | h' <;> simp [h, h']
  have read (x : Cube n) (j : Fin n) : cubeCoord (enc x) j = χ (M j) x := by
    rcases binary (M j) x with h | h <;> simp [cubeCoord, enc, h]
  have hinj : Function.Injective enc := by
    intro x y he
    apply hsep x y
    intro j
    exact (read x j).symm.trans ((congrArg (fun z : Cube n => cubeCoord z j) he).trans (read y j))
  let E : Cube n ≃ Cube n := Equiv.ofBijective enc ⟨hinj, by
    first | exact Finite.injective_iff_surjective.mp hinj
          | exact Finite.surjective_of_injective enc hinj
          | exact?⟩
  have obs (x : Cube n) (j : Fin n) : χ (M j) (E.symm x) = cubeCoord x j := by
    calc
      _ = cubeCoord (E (E.symm x)) j := (read _ _).symm
      _ = _ := by rw [E.apply_symm_apply]
  have spinFlip (x : Cube n) (i l : Fin n) : cubeCoord (flipAt i x) l =
      (if l = i then (-1 : ℝ) else 1) * cubeCoord x l := by
    by_cases h : l = i
    · subst l
      cases h' : x i <;> simp [cubeCoord, flipAt, h']
    · simp [cubeCoord, flipAt, h]
  have flipχ (x : Cube n) (i : Fin n) (s : Finset (Fin n)) :
      χ s (flipAt i x) = (if i ∈ s then (-1 : ℝ) else 1) * χ s x := by
    induction s using Finset.induction_on with
    | empty => simp [χ]
    | @insert l s hl ih =>
      change (∏ z ∈ insert l s, cubeCoord (flipAt i x) z) =
        _ * (∏ z ∈ insert l s, cubeCoord x z)
      rw [Finset.prod_insert hl, Finset.prod_insert hl]
      change cubeCoord (flipAt i x) l * χ s (flipAt i x) = _
      rw [spinFlip, ih]
      by_cases he : l = i
      · subst l
        simp [hl]
      · by_cases hm : i ∈ s <;> simp [hm, he, Ne.symm he, χ]
  let J : Finset (Fin n) := badᶜ
  let q (x : Cube n) := r x + ∑ t : Fin n, a t * χ (M t) x
  let infl (i : Fin n) := ((sensitiveVertices (fun x => thresholdSign (q x)) i).card : ℝ) /
    (2 : ℝ)^n
  have outside (i : J) : (i : Fin n) ∉ bad := by simpa [J] using i.property
  have delta (i : J) (x : Cube n) :
      q (E.symm x) - q (flipAt i.val (E.symm x)) =
        ∑ t : Fin n, if i.val ∈ M t then 2 * a t * cubeCoord x t else 0 := by
    calc
      _ = (∑ t : Fin n, a t * χ (M t) (E.symm x)) -
          ∑ t : Fin n, a t * χ (M t) (flipAt i.val (E.symm x)) := by
            dsimp only [q]
            rw [hr i.val (outside i)]
            ring
      _ = _ := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro t _
        rw [flipχ, obs]
        by_cases h : i.val ∈ M t <;> simp [h] <;> ring
  have hpartial := partialInfluence_of_recoded_reads (fun i : J => (i : Fin n)) q E.symm d (by
    intro j
    let s : Finset J := Finset.univ.filter fun i => (i : Fin n) ∈ M j ∧ a j ≠ 0
    have hcard : s.card ≤ d := by
      by_cases haj : a j = 0
      · simp [s, haj]
      · have sub : s.image (fun i : J => (i : Fin n)) ⊆ M j \ bad := by
          intro t ht
          obtain ⟨i, his, rfl⟩ := Finset.mem_image.mp ht
          exact Finset.mem_sdiff.mpr ⟨((Finset.mem_filter.mp his).2).1, outside i⟩
        have hb := Finset.card_le_card sub
        rw [Finset.card_image_of_injective _ Subtype.val_injective] at hb
        exact hb.trans (hsize j haj)
    refine ⟨s, hcard, ?_⟩
    intro i his x y hxy
    rw [delta, delta]
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : t = j
    · subst t
      by_cases hin : (i : Fin n) ∈ M j
      · have haz : a j = 0 := by
          by_contra hn
          exact his (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin, hn⟩)
        simp [haz]
      · simp [hin]
    · have hc : cubeCoord x t = cubeCoord y t := by simp only [cubeCoord, hxy t ht]
      rw [hc])
  have hj : (∑ i ∈ J, infl i) ≤ Real.sqrt ((J.card : ℝ) * d) := by
    change (∑ i : J, infl (i : Fin n)) ≤ Real.sqrt ((Fintype.card J : ℝ) * d) at hpartial
    have he : (∑ i : J, infl (i : Fin n)) = ∑ i ∈ J, infl i := by
      change (∑ i ∈ J.attach, infl (i : Fin n)) = _
      exact J.sum_attach infl
    simpa only [he, Fintype.card_coe] using hpartial
  have hbad : (∑ i ∈ bad, infl i) ≤ (bad.card : ℝ) := by
    calc
      _ ≤ ∑ _i ∈ bad, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ)^n)).mpr
        rw [one_mul]
        have hh := Finset.card_le_card
          (Finset.subset_univ (sensitiveVertices (fun x => thresholdSign (q x)) i))
        have hh' : (sensitiveVertices (fun x => thresholdSign (q x)) i).card ≤ 2^n := by
          simpa [Cube] using hh
        exact_mod_cast hh'
      _ = _ := by simp
  change (∑ i : Fin n, infl i) ≤ _
  rw [← Finset.sum_add_sum_compl bad infl]
  exact add_le_add hbad hj
```
