```lean
noncomputable def aiMinor {I J R : Type} [Fintype I] [Fintype J] [CommSemiring R]
    (A : I → J → R) : R := by
  classical
  exact ∑ f : I ↪ J, ∏ i, A i (f i)

def aiInsert {I J R : Type} (A : I → J → R) (b : J → R) : Option I → J → R
  | none => b
  | some i => A i

noncomputable def aiMerge {I J R : Type} [Mul R]
    (A : I → J → R) (b : J → R) (i : I) : I → J → R := by
  classical
  exact fun k j => if k = i then A k j * b j else A k j

private def aiRestrict {I J : Type} (g : Option I ↪ J) : I ↪ J :=
  ⟨fun i => g (some i), fun _ _ h => Option.some.inj (g.injective h)⟩

private def aiExtend {I J : Type} (f : I ↪ J) (j : {j : J // j ∉ Set.range f}) :
    Option I ↪ J where
  toFun
    | none => j.val
    | some i => f i
  inj' := by
    rintro (_ | i) (_ | k) h
    · rfl
    · exact (j.property ⟨k, h.symm⟩).elim
    · exact (j.property ⟨i, h⟩).elim
    · exact congrArg some (f.injective h)

private def aiExtendEquiv (I J : Type) :
    (Σ f : I ↪ J, {j : J // j ∉ Set.range f}) ≃ (Option I ↪ J) where
  toFun t := aiExtend t.1 t.2
  invFun g := ⟨aiRestrict g, ⟨g none, by
    rintro ⟨i, hi⟩
    have hbad : some i = (none : Option I) :=
      g.injective (show g (some i) = g none from hi)
    cases hbad⟩⟩
  left_inv := by
    rintro ⟨⟨f, hf⟩, ⟨j, hj⟩⟩
    rfl
  right_inv := by
    intro g
    ext o
    cases o <;> rfl

private theorem aiSplitSum {I J R : Type} [Fintype I] [Fintype J] [CommSemiring R]
    (f : I ↪ J) [Fintype {j : J // j ∉ Set.range f}] (b : J → R) :
    (∑ j, b j) =
      (∑ j : {j : J // j ∉ Set.range f}, b j.val) + ∑ i, b (f i) := by
  classical
  let h : {j : J // j ∉ Set.range f} ⊕ I → J := Sum.elim Subtype.val f
  have hb : Function.Bijective h := by
    constructor
    · rintro (a | a) (k | k) he
      · exact congrArg Sum.inl (Subtype.ext he)
      · exact (a.property ⟨k, he.symm⟩).elim
      · exact (k.property ⟨a, he⟩).elim
      · exact congrArg Sum.inr (f.injective he)
    · intro j
      by_cases hj : j ∈ Set.range f
      · obtain ⟨i, rfl⟩ := hj
        exact ⟨.inr i, rfl⟩
      · exact ⟨.inl ⟨j, hj⟩, rfl⟩
  have he := (Equiv.ofBijective h hb).sum_comp b
  change (∑ t, b (h t)) = ∑ j, b j at he
  simpa [Fintype.sum_sum_type, h] using he.symm

theorem aiMinor_step {I J R : Type} [Fintype I] [Fintype J] [CommSemiring R]
    (A : I → J → R) (b : J → R) :
    aiMinor A * (∑ j, b j) =
      aiMinor (aiInsert A b) + ∑ i, aiMinor (aiMerge A b i) := by
  classical
  have hfresh : aiMinor (aiInsert A b) =
      ∑ f : I ↪ J, ∑ j : {j : J // j ∉ Set.range f}, (∏ i, A i (f i)) * b j.val := by
    let g (u : Option I ↪ J) := ∏ o, aiInsert A b o (u o)
    calc
      aiMinor (aiInsert A b) = ∑ t, g (aiExtendEquiv I J t) :=
        ((aiExtendEquiv I J).sum_comp g).symm
      _ = _ := by
        rw [Fintype.sum_sigma]
        apply Finset.sum_congr rfl
        intro f _
        apply Finset.sum_congr rfl
        intro j _
        change (∏ o : Option I, aiInsert A b o (aiExtend f j o)) = _
        rw [Fintype.prod_option]
        exact mul_comm (b j.val) (∏ i, A i (f i))
  have hused (i : I) : aiMinor (aiMerge A b i) =
      ∑ f : I ↪ J, (∏ k, A k (f k)) * b (f i) := by
    apply Finset.sum_congr rfl
    intro f _
    calc
      _ = ∏ k, A k (f k) * (if k = i then b (f i) else 1) := by
        apply Finset.prod_congr rfl
        intro k _
        by_cases hk : k = i
        · subst k
          simp [aiMerge]
        · simp [aiMerge, hk]
      _ = _ := by rw [Finset.prod_mul_distrib]; simp
  calc
    _ = ∑ f : I ↪ J, (∏ i, A i (f i)) * (∑ j, b j) := by
      rw [aiMinor, Finset.sum_mul]
    _ = (∑ f : I ↪ J, ∑ j : {j : J // j ∉ Set.range f}, (∏ i, A i (f i)) * b j.val) +
        ∑ f : I ↪ J, ∑ i, (∏ k, A k (f k)) * b (f i) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro f _
      rw [aiSplitSum f b, mul_add, Finset.mul_sum, Finset.mul_sum]
    _ = _ := by
      rw [hfresh]
      simp_rw [hused]
      exact congrArg (_ + ·) Finset.sum_comm

def aiMask {I J R : Type} [Zero R] (e : J → Bool) (A : I → J → R) : I → J → R :=
  fun i j => if e j then A i j else 0

noncomputable def aiState {I J R : Type} [Fintype I] [Fintype J] [CommSemiring R]
    (A : I → J → R) (t : List (R × (J → R))) : R := by
  classical
  exact ∑ e : J → Bool, aiMinor (aiMask e A) *
    (t.map (fun v => v.1 + ∑ j, if e j then v.2 j else 0)).prod

theorem aiState_cons {I J R : Type} [Fintype I] [Fintype J] [CommSemiring R]
    (A : I → J → R) (c : R) (b : J → R) (t : List (R × (J → R))) :
    aiState A ((c,b) :: t) = c * aiState A t + aiState (aiInsert A b) t +
      ∑ i, aiState (aiMerge A b i) t := by
  classical
  let W (e : J → Bool) := (t.map (fun v => v.1 + ∑ j, if e j then v.2 j else 0)).prod
  have step (e : J → Bool) :
      aiMinor (aiMask e A) * (c + ∑ j, if e j then b j else 0) =
        c * aiMinor (aiMask e A) + aiMinor (aiMask e (aiInsert A b)) +
          ∑ i, aiMinor (aiMask e (aiMerge A b i)) := by
    let d (j : J) := if e j then b j else 0
    have hi : aiInsert (aiMask e A) d = aiMask e (aiInsert A b) := by
      funext o j
      cases o <;> rfl
    have hm (i : I) : aiMerge (aiMask e A) d i = aiMask e (aiMerge A b i) := by
      funext k j
      by_cases hk : k = i <;> cases hj : e j <;> simp [aiMerge, aiMask, d, hk, hj]
    change aiMinor (aiMask e A) * (c + ∑ j, d j) = _
    rw [mul_add, aiMinor_step, hi]
    simp_rw [hm]
    ring
  change (∑ e, aiMinor (aiMask e A) * ((c + ∑ j, if e j then b j else 0) * W e)) =
    c * (∑ e, aiMinor (aiMask e A) * W e) + (∑ e, aiMinor (aiMask e (aiInsert A b)) * W e) +
      ∑ i, ∑ e, aiMinor (aiMask e (aiMerge A b i)) * W e
  calc
    _ = ∑ e, (c * (aiMinor (aiMask e A) * W e) + aiMinor (aiMask e (aiInsert A b)) * W e +
            ∑ i, aiMinor (aiMask e (aiMerge A b i)) * W e) := by
      apply Finset.sum_congr rfl
      intro e _
      rw [← mul_assoc, step, add_mul, add_mul, Finset.sum_mul, mul_assoc]
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      exact congrArg (_ + ·) Finset.sum_comm

theorem aiState_nil {I J R : Type} [Fintype I] [Fintype J] [CommRing R] [CharP R 2]
    (A : I → J → R) :
    aiState A [] = if Fintype.card I = Fintype.card J then aiMinor A else 0 := by
  classical
  unfold aiState
  simp only [List.map_nil, List.prod_nil, mul_one]
  unfold aiMinor
  rw [Finset.sum_comm]
  by_cases h : Fintype.card I = Fintype.card J
  · rw [if_pos h]
    apply Finset.sum_congr rfl
    intro f _
    let k : J ≃ I := Fintype.equivOfCardEq h.symm
    have hs := Finite.surjective_of_injective (k.injective.comp f.injective)
    calc
      _ = ∏ i, aiMask (fun _ : J => true) A i (f i) := by
        apply Finset.sum_eq_single (fun _ => true)
        · intro e _ he
          obtain ⟨j, hj⟩ : ∃ j, e j = false := by
            by_contra! hh
            apply he
            funext j
            cases heq : e j <;> simp_all
          obtain ⟨i, hi⟩ := hs (k j)
          have hij : f i = j := k.injective hi
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          simp [aiMask, hij, hj]
        · simp
      _ = _ := by simp [aiMask]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro f _
    have hm : ∃ j, ∀ i, f i ≠ j := by
      by_contra! hs
      exact h (Fintype.card_congr (Equiv.ofBijective f ⟨f.injective, hs⟩))
    obtain ⟨j, hj⟩ := hm
    let flip (e : J → Bool) := Function.update e j (!e j)
    apply Finset.sum_ninvolution flip
    · intro e
      have hh : (∏ i, aiMask (flip e) A i (f i)) = ∏ i, aiMask e A i (f i) := by
        apply Finset.prod_congr rfl
        intro i _
        simp [aiMask, flip, Function.update_of_ne (hj i)]
      rw [hh, CharTwo.add_self_eq_zero]
    · intro e _ he
      have hh := congrFun he j
      cases hb : e j <;> simp [flip, hb] at hh
    · simp
    · intro e
      funext k
      by_cases hk : k = j
      · subst k
        simp [flip]
      · simp [flip, Function.update_of_ne hk]

theorem aiState_prune {I J R : Type} [Fintype I] [Fintype J] [CommRing R] [CharP R 2]
    (A : I → J → R) (t : List (R × (J → R)))
    (h : Fintype.card I + t.length < Fintype.card J) : aiState A t = 0 := by
  classical
  induction t generalizing I with
  | nil =>
    rw [aiState_nil, if_neg (by simp at h; omega)]
  | cons v t ih =>
    obtain ⟨c,b⟩ := v
    simp only [List.length_cons] at h
    have h₀ : Fintype.card I + t.length < Fintype.card J := by omega
    have h₁ : Fintype.card (Option I) + t.length < Fintype.card J := by
      simp only [Fintype.card_option]
      omega
    rw [aiState_cons, ih A h₀, ih (aiInsert A b) h₁]
    simp [fun i => ih (aiMerge A b i) h₀]

private theorem aiState_over {I J R : Type} [Fintype I] [Fintype J] [CommSemiring R]
    (A : I → J → R) (t : List (R × (J → R)))
    (h : Fintype.card J < Fintype.card I) : aiState A t = 0 := by
  classical
  have hm (B : I → J → R) : aiMinor B = 0 := by
    apply Finset.sum_eq_zero
    intro f _
    exact (h.not_ge (Fintype.card_le_of_injective _ f.injective)).elim
  simp [aiState, hm]

noncomputable def aiSquare {I J R : Type} [Fintype I] [Fintype J]
    (A : I → J → R) (h : Fintype.card I = Fintype.card J) : Matrix J J R :=
  fun j i => A ((Fintype.equivOfCardEq h.symm) i) j

theorem aiMinor_det {I J R : Type} [Fintype I] [Fintype J] [DecidableEq J]
    [CommRing R] [CharP R 2] (A : I → J → R) (h : Fintype.card I = Fintype.card J) :
    aiMinor A = (aiSquare A h).det := by
  classical
  let e : J ≃ I := Fintype.equivOfCardEq h.symm
  let u (π : Equiv.Perm J) : I ↪ J := e.symm.toEmbedding.trans π.toEmbedding
  have hb : Function.Bijective u := by
    constructor
    · intro π τ he
      apply Equiv.ext
      intro j
      have hh := congrArg (fun f : I ↪ J => f (e j)) he
      change π (e.symm (e j)) = τ (e.symm (e j)) at hh
      simpa using hh
    · intro f
      let g : J → J := fun j => f (e j)
      have hg : Function.Injective g := f.injective.comp e.injective
      let π : Equiv.Perm J :=
        Equiv.ofBijective g ⟨hg, Finite.surjective_of_injective hg⟩
      refine ⟨π, ?_⟩
      ext i
      change f (e (e.symm i)) = f i
      simp
  calc
    aiMinor A = ∑ π : Equiv.Perm J, ∏ i, A i (u π i) :=
      ((Equiv.ofBijective u hb).sum_comp (fun f : I ↪ J => ∏ i, A i (f i))).symm
    _ = ∑ π : Equiv.Perm J, ∏ j, A (e j) (π j) := by
      apply Finset.sum_congr rfl
      intro π _
      calc
        _ = ∏ j, A (e j) (u π (e j)) :=
          (e.prod_comp (fun i => A i (u π i))).symm
        _ = _ := by
          apply Finset.prod_congr rfl
          intro j _
          change A (e j) (π (e.symm (e j))) = A (e j) (π j)
          rw [e.symm_apply_apply]
    _ = _ := by
      rw [Matrix.det_apply]
      apply Finset.sum_congr rfl
      intro π _
      let x : R := ∏ j, A (e j) (π j)
      change x = Equiv.Perm.sign π • x
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
      · simp [hs]
      · have hn : -x = x := by
          calc
            -x = -x + (x + x) := by rw [CharTwo.add_self_eq_zero, add_zero]
            _ = x := by simp [← add_assoc]
        symm
        simpa [hs, Units.smul_def] using hn

-- With `leaf := det` this evaluates the sum. With unit weights and unit
-- leaves in ℕ it counts the determinant calls in the very same recursion.
noncomputable def aiRun {J R S : Type} [Fintype J] [CommSemiring R] [CommSemiring S]
    (weight : R → S) (leaf : Matrix J J R → S) :
    List (R × (J → R)) → {I : Type} → [Fintype I] → (I → J → R) → S
  | [], I, _, A =>
    if h : Fintype.card I = Fintype.card J then leaf (aiSquare A h) else 0
  | v :: t, I, _, A =>
    if Fintype.card J < Fintype.card I ∨ Fintype.card I + (t.length + 1) < Fintype.card J
    then 0
    else weight v.1 * aiRun weight leaf t A + aiRun weight leaf t (aiInsert A v.2) +
      ∑ i, aiRun weight leaf t (aiMerge A v.2 i)

theorem aiRun_det {I J R : Type} [Fintype I] [Fintype J] [DecidableEq J]
    [CommRing R] [CharP R 2] (A : I → J → R) (t : List (R × (J → R))) :
    aiRun id (fun M => M.det) t A = aiState A t := by
  classical
  induction t generalizing I with
  | nil =>
    rw [aiRun, aiState_nil]
    by_cases h : Fintype.card I = Fintype.card J
    · simpa only [dif_pos h, if_pos h] using (aiMinor_det A h).symm
    · rw [dif_neg h, if_neg h]
  | cons v t ih =>
    obtain ⟨c,b⟩ := v
    rw [aiRun]
    split_ifs with h
    · rcases h with h | h
      · exact (aiState_over A _ h).symm
      · exact (aiState_prune A _ h).symm
    · rw [aiState_cons]
      simp only [id_eq, ih]

private theorem aiRun_deficit {I J R S : Type} [Fintype I] [Fintype J]
    [CommSemiring R] [CommSemiring S] (weight : R → S) (leaf : Matrix J J R → S)
    (t : List (R × (J → R))) (A : I → J → R)
    (h : Fintype.card I + t.length < Fintype.card J) :
    aiRun weight leaf t A = 0 := by
  cases t with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at h
    simp [aiRun, h.ne]
  | cons v t =>
    rw [aiRun, if_pos (Or.inr h)]

theorem aiRun_count_le {J R : Type} [Fintype J] [CommSemiring R]
    (t : List (R × (J → R))) {I : Type} [Fintype I] (A : I → J → R)
    (k : ℕ) (hk : Fintype.card I + t.length = Fintype.card J + k) :
    aiRun (fun _ : R => (1 : ℕ)) (fun _ => 1) t A ≤
      t.length.choose k * (Fintype.card J + 1)^k := by
  classical
  induction t generalizing I k with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at hk
    by_cases h : Fintype.card I = Fintype.card J
    · have hk0 : k = 0 := by omega
      subst k
      simp [aiRun, h]
    · simp [aiRun, h]
  | cons v t ih =>
    simp only [List.length_cons] at hk ⊢
    rw [aiRun]
    split_ifs with hx
    · exact Nat.zero_le _
    · have hi : Fintype.card I ≤ Fintype.card J := by omega
      have hnew : Fintype.card (Option I) + t.length = Fintype.card J + k := by
        rw [Fintype.card_option]
        omega
      have hins := ih (aiInsert A v.2) k hnew
      cases k with
      | zero =>
        have hd : Fintype.card I + t.length < Fintype.card J := by omega
        have hzero (B : I → J → R) :
            aiRun (fun _ : R => (1 : ℕ)) (fun _ => 1) t B = 0 :=
          aiRun_deficit _ _ t B hd
        simpa [hzero] using hins
      | succ k =>
        have hsame : Fintype.card I + t.length = Fintype.card J + k := by omega
        let B := t.length.choose k * (Fintype.card J + 1)^k
        let D := t.length.choose (k+1) * (Fintype.card J + 1)^(k+1)
        have h₀ : aiRun (fun _ : R => (1 : ℕ)) (fun _ => 1) t A ≤ B := ih A k hsame
        have hsum :
            (∑ i, aiRun (fun _ : R => (1 : ℕ)) (fun _ => 1) t (aiMerge A v.2 i)) ≤
              Fintype.card I * B := by
          calc
            _ ≤ ∑ _i : I, B :=
              Finset.sum_le_sum fun i _ => ih (aiMerge A v.2 i) k hsame
            _ = _ := by simp
        calc
          _ ≤ B + D + Fintype.card I * B := by
            simpa only [one_mul] using Nat.add_le_add (Nat.add_le_add h₀ hins) hsum
          _ ≤ B + D + Fintype.card J * B :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _
          _ = _ := by
            simp only [B, D, Nat.choose_succ_succ, pow_succ]
            ring

private theorem aiMinor_empty {J R : Type} [Fintype J] [CommSemiring R]
    (A : Fin 0 → J → R) : aiMinor A = 1 := by
  classical
  let z : Fin 0 ↪ J := ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  calc
    aiMinor A = ∏ i, A i (z i) := by
      apply Finset.sum_eq_single z
      · intro f _ hf
        exact (hf (by ext i <;> exact Fin.elim0 i)).elim
      · simp
    _ = _ := by simp

theorem aiBoolean_sum_via_det {J R : Type} [Fintype J] [DecidableEq J]
    [CommRing R] [CharP R 2] (t : List (R × (J → R))) :
    (∑ e : J → Bool, (t.map (fun v => v.1 + ∑ j, if e j then v.2 j else 0)).prod) =
      aiRun id (fun M => M.det) t (fun (i : Fin 0) (_ : J) => (Fin.elim0 i : R)) := by
  classical
  rw [aiRun_det]
  simp [aiState, aiMinor_empty]
```
