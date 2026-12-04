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
    rw [h i hi]
    cases b i <;> simp [fcLit, fcBit]
  · rw [if_neg h]
    push_neg at h
    obtain ⟨i, hi, hne⟩ := h
    apply Finset.prod_eq_zero hi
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
  | nil => simpa using h
  | cons j js ih =>
    simp only [fcScan, fcHit_bits]
    by_cases hj : ∀ i ∈ s j, e i = b j i
    · simpa [hj] using fc_clause_split (s j) (b j) e x hj
    · simp only [if_neg hj, zero_mul, sub_zero, one_mul, zero_add]
      apply ih
      obtain ⟨k, hk, hm⟩ := h
      rcases List.mem_cons.mp hk with rfl | hk
      · exact (hj hm).elim
      · exact ⟨k, hk, hm⟩

theorem fc_partition {A : Type} [CommRing A] {n : ℕ} (x : Fin n → A) :
    (∑ e : Fin n → Bool, ∏ i, fcLit (e i) (x i)) = 1 := by
  classical
  have h : (∏ i, ∑ b : Bool, fcLit b (x i)) =
      ∑ e : Fin n → Bool, ∏ i, fcLit (e i) (x i) := by
    first | apply Fintype.prod_sum | apply Finset.prod_univ_sum | exact?
  rw [← h]
  apply Finset.prod_eq_one
  intro i _
  simp [Fintype.sum_bool, fcLit]

end
```
