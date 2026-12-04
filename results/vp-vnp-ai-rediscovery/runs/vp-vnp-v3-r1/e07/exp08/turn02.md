```lean
noncomputable section

def fcLit {A : Type} [CommRing A] (b : Bool) (x : A) : A :=
  if b then x else 1 - x

def fcBit {A : Type} [CommRing A] (b : Bool) : A := if b then 1 else 0

def fcHit {A : Type} [CommRing A] {n : ℕ}
    (s : Finset (Fin n)) (b : Fin n → Bool) (y : Fin n → A) : A :=
  ∏ i ∈ s, fcLit (b i) (y i)

def fcRest {A : Type} [CommRing A] {n : ℕ}
    (s : Finset (Fin n)) (x y : Fin n → A) : A :=
  ∏ i ∈ Finset.univ \ s, (y i * x i + (1 - y i) * (1 - x i))

def fcScan {A J : Type} [CommRing A] {n : ℕ}
    (s : J → Finset (Fin n)) (b : J → Fin n → Bool)
    (x : Fin n → A) (u : J → A) (y : Fin n → A) : List J → A
  | [] => 0
  | j :: js =>
    fcHit (s j) (b j) y * (u j * fcRest (s j) x y) +
      (1 - fcHit (s j) (b j) y) * fcScan s b x u y js

theorem fcHit_bits {A : Type} [CommRing A] {n : ℕ}
    (s : Finset (Fin n)) (b e : Fin n → Bool) :
    fcHit s b (fun i => (fcBit (e i) : A)) =
      if ∀ i ∈ s, e i = b i then 1 else 0 := by
  classical
  by_cases h : ∀ i ∈ s, e i = b i
  · rw [if_pos h]
    apply Finset.prod_eq_one
    intro i hi
    change fcLit (b i) (fcBit (e i) : A) = 1
    rw [h i hi]
    cases b i <;> simp [fcLit, fcBit]
  · rw [if_neg h]
    push Not at h
    obtain ⟨i, hi, hne⟩ := h
    apply Finset.prod_eq_zero hi
    change fcLit (b i) (fcBit (e i) : A) = 0
    cases he : e i <;> cases hb : b i <;> simp_all [fcLit, fcBit]

theorem fc_clause_split {A : Type} [CommRing A] {n : ℕ}
    (s : Finset (Fin n)) (b e : Fin n → Bool) (x : Fin n → A)
    (h : ∀ i ∈ s, e i = b i) :
    fcHit s b x * fcRest s x (fun i => fcBit (e i)) =
      ∏ i, fcLit (e i) (x i) := by
  classical
  have hh : fcHit s b x = ∏ i ∈ s, fcLit (e i) (x i) :=
    Finset.prod_congr rfl fun i hi => by rw [h i hi]
  have hr : fcRest s x (fun i => fcBit (e i)) =
      ∏ i ∈ Finset.univ \ s, fcLit (e i) (x i) := by
    apply Finset.prod_congr rfl
    intro i _
    change fcBit (e i) * x i + (1 - fcBit (e i)) * (1 - x i) = fcLit (e i) (x i)
    cases e i <;> simp [fcLit, fcBit]
  rw [hh, hr, mul_comm, Finset.prod_sdiff (Finset.subset_univ s)]

theorem fcScan_subst {A J : Type} [CommRing A] {n : ℕ}
    (s : J → Finset (Fin n)) (b : J → Fin n → Bool)
    (x : Fin n → A) (e : Fin n → Bool) (js : List J)
    (h : ∃ j ∈ js, ∀ i ∈ s j, e i = b j i) :
    fcScan s b x (fun j => fcHit (s j) (b j) x) (fun i => fcBit (e i)) js =
      ∏ i, fcLit (e i) (x i) := by
  classical
  induction js with
  | nil => simp at h
  | cons j js ih =>
    simp only [fcScan, fcHit_bits]
    by_cases hj : ∀ i ∈ s j, e i = b j i
    · rw [if_pos hj]
      simpa only [one_mul, sub_self, zero_mul, add_zero] using
        fc_clause_split (s j) (b j) e x hj
    · rw [if_neg hj]
      simp only [zero_mul, sub_zero, one_mul, zero_add]
      apply ih
      obtain ⟨k, hk, hm⟩ := h
      rcases List.mem_cons.mp hk with rfl | hk
      · exact (hj hm).elim
      · exact ⟨k, hk, hm⟩

theorem fc_partition {A : Type} [CommRing A] {n : ℕ} (x : Fin n → A) :
    (∑ e : Fin n → Bool, ∏ i, fcLit (e i) (x i)) = 1 := by
  classical
  have h : (∏ i, ∑ b : Bool, fcLit b (x i)) =
      ∑ e : Fin n → Bool, ∏ i, fcLit (e i) (x i) := by apply Fintype.prod_sum
  rw [← h]
  apply Finset.prod_eq_one
  intro i _
  simp [fcLit]

@[simp] theorem fcBit_map {A B : Type} [CommRing A] [CommRing B]
    (φ : A →+* B) (b : Bool) : φ (fcBit b) = fcBit b := by
  cases b <;> simp [fcBit]

theorem fcLit_map {A B : Type} [CommRing A] [CommRing B]
    (φ : A →+* B) (b : Bool) (x : A) : φ (fcLit b x) = fcLit b (φ x) := by
  cases b <;> simp [fcLit]

theorem fcScan_map {A B J : Type} [CommRing A] [CommRing B] (φ : A →+* B) {n : ℕ}
    (s : J → Finset (Fin n)) (b : J → Fin n → Bool)
    (x : Fin n → A) (u : J → A) (y : Fin n → A) (js : List J) :
    φ (fcScan s b x u y js) =
      fcScan s b (fun i => φ (x i)) (fun j => φ (u j)) (fun i => φ (y i)) js := by
  induction js with
  | nil => simp [fcScan]
  | cons j js ih =>
    simp only [fcScan, fcHit, fcRest, map_add, map_mul, map_prod, fcLit_map,
      map_sub, map_one, ih]

def fcG (R : Type) [CommRing R] {J : Type} {n : ℕ}
    (s : J → Finset (Fin n)) (b : J → Fin n → Bool) (js : List J) :
    MvPolynomial ((Fin n ⊕ J) ⊕ Fin n) R :=
  fcScan s b (fun i => X (.inl (.inl i))) (fun j => X (.inl (.inr j)))
    (fun i => X (.inr i)) js

def fcH (R : Type) [CommRing R] {J : Type} {n : ℕ}
    (s : J → Finset (Fin n)) (b : J → Fin n → Bool) (js : List J) :
    MvPolynomial (Fin n ⊕ J) R :=
  ∑ e : Fin n → Bool, fcScan s b (fun i => X (.inl i)) (fun j => X (.inr j))
    (fun i => fcBit (e i)) js

theorem fcG_sum (R : Type) [CommRing R] {J : Type} {n : ℕ}
    (s : J → Finset (Fin n)) (b : J → Fin n → Bool) (js : List J) :
    fcH R s b js = ∑ e : Fin n → Bool,
      aeval (Sum.elim X fun i => if e i then 1 else 0) (fcG R s b js) := by
  classical
  unfold fcH
  apply Finset.sum_congr rfl
  intro e _
  let φ : MvPolynomial ((Fin n ⊕ J) ⊕ Fin n) R →ₐ[R] MvPolynomial (Fin n ⊕ J) R :=
    aeval (Sum.elim X fun i => if e i then 1 else 0)
  simpa [φ, fcG, fcBit] using
    (fcScan_map φ.toRingHom s b (fun i => X (.inl (.inl i)))
      (fun j => X (.inl (.inr j))) (fun i => X (.inr i)) js).symm

theorem fcH_subst (R : Type) [CommRing R] {J : Type} {n : ℕ}
    (s : J → Finset (Fin n)) (b : J → Fin n → Bool) (js : List J)
    (hu : ∀ e : Fin n → Bool, ∃ j ∈ js, ∀ i ∈ s j, e i = b j i) :
    aeval (Sum.elim (X : Fin n → MvPolynomial (Fin n) R)
      (fun j => fcHit (s j) (b j) X)) (fcH R s b js) = 1 := by
  classical
  let φ : MvPolynomial (Fin n ⊕ J) R →ₐ[R] MvPolynomial (Fin n) R :=
    aeval (Sum.elim X fun j => fcHit (s j) (b j) X)
  change φ (fcH R s b js) = 1
  unfold fcH
  rw [map_sum, ← fc_partition (X : Fin n → MvPolynomial (Fin n) R)]
  apply Finset.sum_congr rfl
  intro e _
  calc
    _ = fcScan s b X (fun j => fcHit (s j) (b j) X) (fun i => fcBit (e i)) js := by
      simpa [φ, fcBit, apply_ite] using
        fcScan_map φ.toRingHom s b (fun i => X (.inl i)) (fun j => X (.inr j))
          (fun i => fcBit (e i)) js
    _ = _ := fcScan_subst s b X e js (hu e)

end
```
