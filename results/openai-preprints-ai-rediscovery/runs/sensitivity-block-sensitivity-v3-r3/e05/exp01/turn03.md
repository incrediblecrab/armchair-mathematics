```lean
namespace WidthAmp

noncomputable def bits {I : Type} (S : Finset I) : I → Bool :=
  fun i => decide (i ∈ S)

def MinRow {I : Type} (f : (I → Bool) → Bool) (S : Finset I) : Prop :=
  ∀ T ⊆ S, f (bits T) = decide (T = S)

def comp {I J : Type} (f : (I → Bool) → Bool) (g : (J → Bool) → Bool)
    (x : I × J → Bool) : Bool := f fun i => g fun j => x (i,j)

noncomputable def slice {I J : Type} [Fintype J] (T : Finset (I × J)) (i : I) :
    Finset J := Finset.univ.filter fun j => (i,j) ∈ T

@[simp] theorem mem_slice {I J : Type} [Fintype J] (T : Finset (I × J))
    (i : I) (j : J) : j ∈ slice T i ↔ (i,j) ∈ T := by
  classical
  simp [slice]

theorem rect_min {I J : Type} [Fintype J]
    {f : (I → Bool) → Bool} {g : (J → Bool) → Bool}
    {B : Finset I} {A : Finset J} (hf : MinRow f B) (hg : MinRow g A)
    (gz : g (bits ∅) = false) : MinRow (comp f g) (B.product A) := by
  classical
  intro T hT
  let D := B.filter fun i => slice T i = A
  have hD : D ⊆ B := Finset.filter_subset _ _
  have row (i : I) : (fun j => bits T (i,j)) = bits (slice T i) := by
    funext j
    simp [bits]
  have decoded : (fun i => g fun j => bits T (i,j)) = bits D := by
    funext i
    rw [row]
    by_cases hi : i ∈ B
    · have hsub : slice T i ⊆ A := by
        intro j hj
        exact (Finset.mem_product.mp (hT (by simpa using hj))).2
      rw [hg _ hsub]
      simp [bits, D, hi]
    · have he : slice T i = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro j hj
        exact hi (Finset.mem_product.mp (hT (by simpa using hj))).1
      simp [he, gz, bits, D, hi]
  have iff_full : D = B ↔ T = B.product A := by
    constructor
    · intro h
      apply Finset.Subset.antisymm hT
      rintro ⟨i,j⟩ hij
      obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
      have him : i ∈ D := h.symm ▸ hi
      have hs := (Finset.mem_filter.mp him).2
      exact (mem_slice T i j).mp (hs.symm ▸ hj)
    · intro h
      apply Finset.Subset.antisymm hD
      intro i hi
      apply Finset.mem_filter.mpr
      refine ⟨hi, ?_⟩
      ext j
      simp [h, hi]
  unfold comp
  rw [decoded, hf _ hD]
  simp [iff_full]

noncomputable def dirs {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) := Finset.univ.filter fun i => f (flip x {i}) ≠ f x

@[simp] theorem mem_dirs {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) (i : I) : i ∈ dirs f x ↔ f (flip x {i}) ≠ f x := by
  simp [dirs]

theorem dirs_le {I : Type} [Fintype I] (f : (I → Bool) → Bool) (x : I → Bool) :
    (dirs f x).card ≤ sensitivity f :=
  Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ x)

theorem bool_neg_of_ne {u v : Bool} (h : u ≠ v) : u = !v := by
  cases u <;> cases v <;> simp_all

theorem comp_sens {I J : Type} [Fintype I] [Fintype J]
    (f : (I → Bool) → Bool) (g : (J → Bool) → Bool) :
    sensitivity (comp f g) ≤ sensitivity f * sensitivity g := by
  classical
  apply Finset.sup_le
  intro x _
  let r (i : I) := fun j : J => x (i,j)
  let y (i : I) := g (r i)
  let E (i : I) := (dirs g (r i)).image (Prod.mk i)
  have sub : dirs (comp f g) x ⊆ (dirs f y).biUnion E := by
    rintro ⟨a,b⟩ h
    let t (i : I) := g fun j : J => flip x {(a,b)} (i,j)
    have hne : f t ≠ f y := (mem_dirs _ _ _).mp h
    have ha : t a = g (flip (r a) {b}) :=
      congrArg g (funext fun j => by simp [r, flip])
    have ho (i : I) (hi : i ≠ a) : t i = y i :=
      congrArg g (funext fun j => by simp [r, flip, hi])
    have hd : t a ≠ y a := by
      intro e
      apply hne
      apply congrArg f
      funext i
      by_cases hi : i = a
      · simpa [hi] using e
      · exact ho _ hi
    have he : t = flip y {a} := by
      funext i
      by_cases hi : i = a
      · subst i
        simpa [flip] using bool_neg_of_ne hd
      · simpa [flip, hi] using ho i hi
    apply Finset.mem_biUnion.mpr
    refine ⟨a, (mem_dirs _ _ _).mpr (he ▸ hne), ?_⟩
    apply Finset.mem_image.mpr
    exact ⟨b, (mem_dirs _ _ _).mpr (ha ▸ hd), rfl⟩
  change (dirs (comp f g) x).card ≤ _
  calc
    _ ≤ _ := Finset.card_le_card sub
    _ ≤ ∑ i ∈ dirs f y, (E i).card := by apply Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ dirs f y, sensitivity g := by
      apply Finset.sum_le_sum
      intro i _
      exact Finset.card_image_le.trans (dirs_le g (r i))
    _ = (dirs f y).card * sensitivity g := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (dirs_le f y)

theorem word_packing {b : ℕ} {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (B : Fin b → Finset I)
    (hz : f (bits ∅) = false)
    (hne : ∀ i, (B i).Nonempty)
    (hd : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hm : ∀ i, MinRow f (B i))
    (k : ℕ) :
    ∃ (J : Type) (inst : Fintype J) (g : (J → Bool) → Bool)
        (A : (Fin (k+1) → Fin b) → Finset J),
      g (bits ∅) = false ∧ @sensitivity J inst g ≤ sensitivity f ^ (k+1) ∧
      (∀ w, (A w).Nonempty) ∧ (∀ w v, w ≠ v → Disjoint (A w) (A v)) ∧
      (∀ w, MinRow g (A w)) ∧
      (∀ w, (A w).card = ∏ j, (B (w j)).card) := by
  classical
  induction k with
  | zero =>
    refine ⟨I, inferInstance, f, fun w => B (w 0), hz, by simp,
      fun w => hne _, ?_, fun w => hm _, ?_⟩
    · intro w v hw
      apply hd
      intro he
      apply hw
      funext i
      fin_cases i
      exact he
    · intro w
      simp
  | succ k ih =>
    obtain ⟨J, inst, g, A, gz, gs, an, ad, am, ac⟩ := ih
    letI : Fintype J := inst
    let R (w : Fin (k+1+1) → Fin b) := (B (w 0)).product (A (Fin.tail w))
    refine ⟨I × J, inferInstance, comp f g, R, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hrow (i : I) : (fun j : J => bits (∅ : Finset (I × J)) (i,j)) =
            bits (∅ : Finset J) := by ext j; simp [bits]
      unfold comp
      have hh : (fun i : I => g fun j : J => bits (∅ : Finset (I × J)) (i,j)) =
          bits (∅ : Finset I) := by
        funext i
        rw [hrow i, gz]
        simp [bits]
      rw [hh, hz]
    · calc
        _ ≤ _ := comp_sens f g
        _ ≤ sensitivity f * sensitivity f ^ (k+1) := Nat.mul_le_mul_left _ gs
        _ = _ := by rw [pow_succ (sensitivity f) (k+1), Nat.mul_comm]
    · intro w
      exact (hne _).product (an _)
    · intro w v h
      apply Finset.disjoint_left.mpr
      rintro ⟨i,j⟩ hw hv
      obtain ⟨iw,jw⟩ := Finset.mem_product.mp hw
      obtain ⟨iv,jv⟩ := Finset.mem_product.mp hv
      by_cases he : w 0 = v 0
      · have ht : Fin.tail w ≠ Fin.tail v := by
          intro e
          apply h
          funext u
          exact Fin.cases he (fun t => congrFun e t) u
        exact Finset.disjoint_left.mp (ad _ _ ht) jw jv
      · exact Finset.disjoint_left.mp (hd _ _ he) iw iv
    · intro w
      exact rect_min (hm _) (am _) gz
    · intro w
      rw [Fin.prod_univ_succ (fun j => (B (w j)).card)]
      calc
        (R w).card = (B (w 0)).card * (A (Fin.tail w)).card := by
          apply Finset.card_product
        _ = _ := congrArg ((B (w 0)).card * ·) (ac (Fin.tail w))

end WidthAmp
```
