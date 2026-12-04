```lean
noncomputable section
open Classical

def fcLit {A : Type} [CommRing A] (b : Bool) (x : A) : A := if b then x else 1 - x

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

def fcH (R : Type) [CommRing R] {J : Type} {n : ℕ}
    (s : J → Finset (Fin n)) (b : J → Fin n → Bool) (js : List J) :
    MvPolynomial (Fin n ⊕ J) R :=
  ∑ e : Fin n → Bool, fcScan s b (fun i => X (.inl i)) (fun j => X (.inr j))
    (fun i => fcBit (e i)) js

theorem fcScan_sum {A J K : Type} [CommRing A] [Fintype K] {n : ℕ}
    (s : J → Finset (Fin n)) (b : J → Fin n → Bool)
    (x : Fin n → A) (u : K → J → A) (y : Fin n → A) (js : List J) :
    fcScan s b x (fun j => ∑ k, u k j) y js = ∑ k, fcScan s b x (u k) y js := by
  induction js with
  | nil => simp [fcScan]
  | cons j js ih =>
    simp [fcScan, ih, Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib]

theorem fcScan_scale {A J : Type} [CommRing A] {n : ℕ}
    (s : J → Finset (Fin n)) (b : J → Fin n → Bool)
    (x : Fin n → A) (u : J → A) (y : Fin n → A) (js : List J) (c : A) :
    fcScan s b x (fun j => c * u j) y js = c * fcScan s b x u y js := by
  induction js with
  | nil => simp [fcScan]
  | cons j js ih => rw [fcScan, fcScan, ih]; ring

theorem fcScan_basis {A J : Type} [CommRing A] [Fintype J] [DecidableEq J] {n : ℕ}
    (s : J → Finset (Fin n)) (b : J → Fin n → Bool)
    (x : Fin n → A) (u : J → A) (y : Fin n → A) (js : List J) :
    fcScan s b x u y js =
      ∑ k, u k * fcScan s b x (fun j => if j = k then 1 else 0) y js := by
  calc
    _ = fcScan s b x (fun j => ∑ k, u k * (if j = k then 1 else 0)) y js := by
      simp [mul_ite]
    _ = ∑ k, fcScan s b x (fun j => u k * (if j = k then 1 else 0)) y js :=
      fcScan_sum s b x (fun k j => u k * (if j = k then 1 else 0)) y js
    _ = _ := Finset.sum_congr rfl fun k _ => fcScan_scale s b x _ y js (u k)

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

def fcPass {J : Type} {n : ℕ} (s : J → Finset (Fin n)) (b : J → Fin n → Bool)
    (js : List J) (e : Fin n → Bool) : Prop :=
  ∀ j ∈ js, ¬ (∀ i ∈ s j, e i = b j i)

theorem fcRest_empty {A : Type} [CommRing A] {n : ℕ}
    (x : Fin n → A) (e : Fin n → Bool) :
    fcRest ∅ x (fun i => fcBit (e i)) = ∏ i, fcLit (e i) (x i) := by
  unfold fcRest
  rw [Finset.sdiff_empty]
  apply Finset.prod_congr rfl
  intro i _
  change fcBit (e i) * x i + (1 - fcBit (e i)) * (1 - x i) = fcLit (e i) (x i)
  cases e i <;> simp [fcBit, fcLit]

theorem fcScan_tail {A J : Type} [CommRing A] {n : ℕ}
    (s : J → Finset (Fin n)) (b : J → Fin n → Bool)
    (x : Fin n → A) (u : J → A) (e : Fin n → Bool) (js : List J) (last : J)
    (hs : s last = ∅) (ho : u last = 1) (hz : ∀ j ∈ js, u j = 0) :
    fcScan s b x u (fun i => fcBit (e i)) (js ++ [last]) =
      if fcPass s b js e then ∏ i, fcLit (e i) (x i) else 0 := by
  induction js with
  | nil => simp [fcScan, hs, fcHit, ho, fcPass, fcRest_empty]
  | cons j js ih =>
    have hiff : fcPass s b (j :: js) e ↔
        (¬ (∀ i ∈ s j, e i = b j i)) ∧ fcPass s b js e := by simp [fcPass]
    rw [List.cons_append, fcScan, fcHit_bits, hz j (by simp)]
    by_cases hj : ∀ i ∈ s j, e i = b j i
    · rw [if_pos hj, if_neg (fun h => (hiff.mp h).1 hj)]
      simp
    · rw [if_neg hj]
      simp only [zero_mul, sub_zero, one_mul, zero_add]
      rw [ih (fun k hk => hz k (List.mem_cons_of_mem _ hk))]
      simp [hiff, hj]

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

theorem fcH_tail (R : Type) [CommRing R] {J : Type} [DecidableEq J] {n : ℕ}
    (s : J → Finset (Fin n)) (b : J → Fin n → Bool) (js : List J) (last : J)
    (hs : s last = ∅) (hfresh : last ∉ js) :
    aeval (Sum.elim (X : Fin n → MvPolynomial (Fin n) R)
      (fun j => if j = last then 1 else 0)) (fcH R s b (js ++ [last])) =
      ∑ e : Fin n → Bool, if fcPass s b js e then ∏ i, fcLit (e i) (X i) else 0 := by
  let U : J → MvPolynomial (Fin n) R := fun j => if j = last then 1 else 0
  let φ : MvPolynomial (Fin n ⊕ J) R →ₐ[R] MvPolynomial (Fin n) R := aeval (Sum.elim X U)
  change φ (fcH R s b (js ++ [last])) = _
  unfold fcH
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro e _
  calc
    _ = fcScan s b X U (fun i => fcBit (e i)) (js ++ [last]) := by
      simpa [φ, fcBit, apply_ite] using fcScan_map φ.toRingHom s b
        (fun i => X (.inl i)) (fun j => X (.inr j)) (fun i => fcBit (e i)) (js ++ [last])
    _ = _ := fcScan_tail s b X U e js last hs (by simp [U])
      (fun j hj => if_neg (fun he => hfresh (he ▸ hj)))

end
```
