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
    exact Option.noConfusion (g.injective (show g (some i) = g none from hi))⟩⟩
  left_inv := by
    rintro ⟨⟨f, hf⟩, ⟨j, hj⟩⟩
    rfl
  right_inv := by
    intro g
    ext o
    cases o <;> rfl

private theorem aiSplitSum {I J R : Type} [Fintype I] [Fintype J] [CommSemiring R]
    (f : I ↪ J) (b : J → R) :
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
        simp [g, Fintype.prod_option, aiExtendEquiv, aiExtend, aiInsert, mul_comm]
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
```
