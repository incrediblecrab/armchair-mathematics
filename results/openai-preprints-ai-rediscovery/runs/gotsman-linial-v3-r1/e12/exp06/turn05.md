```lean
set_option maxHeartbeats 1500000

abbrev raSpace (n : ℕ) := Fin n → ZMod 2

def raBit : Bool ≃ ZMod 2 where
  toFun b := if b then 0 else 1
  invFun z := decide (z = 0)
  left_inv b := by cases b <;> decide
  right_inv := (by decide : ∀ z : ZMod 2,
    (if decide (z = 0) then (0 : ZMod 2) else 1) = z)

def raVec (n : ℕ) : Cube n ≃ raSpace n :=
  Equiv.piCongrRight (fun _ => raBit)

def raGauge {n k m : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2)) (b : Fin m → Fin k)
    (p : raSpace n × raSpace k) : raSpace m :=
  fun a => M.mulVec p.1 a + p.2 (b a)

def raLift {n k m : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2)) (b : Fin m → Fin k)
    (x : Cube n) (r : Cube k) : Cube m :=
  (raVec m).symm (raGauge M b (raVec n x, raVec k r))

theorem raUniform_sum {A B : Type*} [Fintype A] [Fintype B]
    [AddCommGroup A] [AddCommGroup B] (L : A → B)
    (ha : ∀ p q, L (p+q) = L p + L q) (hs : Function.Surjective L) (H : B → ℝ) :
    (∑ p : A, H (L p)) * (Fintype.card B : ℝ) =
    (∑ y : B, H y) * (Fintype.card A : ℝ) := by
  classical
  have h₁ (y : B) : (∑ p : A, H (L p + y)) = ∑ p : A, H (L p) := by
    obtain ⟨q, rfl⟩ := hs y
    simp_rw [← ha]
    exact Equiv.sum_comp (Equiv.addRight q) (fun p => H (L p))
  have h₂ (p : A) : (∑ y : B, H (L p + y)) = ∑ y : B, H y :=
    Equiv.sum_comp (Equiv.addLeft (L p)) H
  calc
    _ = ∑ y : B, ∑ p : A, H (L p + y) := by simp only [h₁]; simp [mul_comm]
    _ = ∑ p : A, ∑ y : B, H (L p + y) := Finset.sum_comm
    _ = _ := by simp only [h₂]; simp [mul_comm]

theorem raGauge_surjective {n k m : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2))
    (b : Fin m → Fin k) (anchor : Fin k → Fin m) (hb : ∀ j, b (anchor j) = j)
    (hr : ∀ t : raSpace m, (∀ j, t (anchor j) = 0) → ∃ x, M.mulVec x = t) :
    Function.Surjective (raGauge M b) := by
  intro y
  let r : raSpace k := fun j => y (anchor j)
  let t : raSpace m := fun a => y a - r (b a)
  obtain ⟨x, hx⟩ := hr t (fun j => by simp [t, r, hb])
  refine ⟨(x, r), ?_⟩
  funext a
  simp [raGauge, hx, t]

theorem raLift_uniform {n k m : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2))
    (b : Fin m → Fin k) (hs : Function.Surjective (raGauge M b)) (H : Cube m → ℝ) :
    (∑ x : Cube n, ((∑ r : Cube k, H (raLift M b x r)) / (2 : ℝ)^k)) / (2 : ℝ)^n =
      (∑ y : Cube m, H y) / (2 : ℝ)^m := by
  classical
  let e := (raVec n).prodCongr (raVec k)
  let J : raSpace m → ℝ := fun y => H ((raVec m).symm y)
  have h := raUniform_sum (raGauge M b) (by
    intro p q
    funext a
    simp [raGauge, Matrix.mulVec_add, add_add_add_comm]) hs J
  have he : (∑ x : Cube n, ∑ r : Cube k, H (raLift M b x r)) =
      ∑ p : raSpace n × raSpace k, J (raGauge M b p) := by
    calc
      _ = ∑ p : Cube n × Cube k, H (raLift M b p.1 p.2) := (Fintype.sum_prod_type _).symm
      _ = _ := e.sum_comp (fun p => J (raGauge M b p))
  have hj : (∑ y : raSpace m, J y) = ∑ y : Cube m, H y :=
    (raVec m).symm.sum_comp H
  have hc (j : ℕ) : Fintype.card (raSpace j) = 2^j := by
    rw [← Fintype.card_congr (raVec j)]
    simp [Cube]
  rw [← he, hj, Fintype.card_prod, hc n, hc k, hc m] at h
  push_cast at h
  rw [← Finset.sum_div]
  field_simp
  linarith only [h]

theorem raBit_shift : ∀ z w : ZMod 2, raBit.symm (z+w) =
    if w ≠ 0 then !(raBit.symm z) else raBit.symm z := by decide

theorem raLift_flip {n k m : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2))
    (b : Fin m → Fin k) (i : Fin n) (x : Cube n) (r : Cube k) (a : Fin m) :
    raLift M b (flipAt i x) r a =
      if M a i ≠ 0 then !(raLift M b x r a) else raLift M b x r a := by
  let v : raSpace n := fun j => if j = i then 1 else 0
  have hx : raVec n (flipAt i x) = raVec n x + v := by
    funext j
    by_cases h : j = i
    · subst j
      change raBit ((flipAt i x) i) = raBit (x i) + v i
      simp only [flipAt, Function.update_self, v, if_pos rfl]
      cases x i <;> decide
    · change raBit ((flipAt i x) j) = raBit (x j) + v j
      simp [v, flipAt, h]
  have hv : M.mulVec v a = M a i := by
    simp [Matrix.mulVec, dotProduct, v, mul_ite]
  change raBit.symm (M.mulVec (raVec n (flipAt i x)) a + raBit (r (b a))) = _
  rw [hx, Matrix.mulVec_add]
  simp only [Pi.add_apply, hv]
  rw [add_right_comm]
  exact raBit_shift _ _

theorem raRows_surj {ι : Type*} [Fintype ι] {n : ℕ}
    (T : Matrix ι (Fin n) (ZMod 2))
    (hi : LinearIndependent (ZMod 2) (fun j => T j)) :
    Function.Surjective T.mulVec := by
  classical
  have he : T.rank = Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (Set.range (fun j => T j))) := by
    first | exact T.rank_eq_finrank_span_row | exact T.rank_eq_finrank_span_rows | exact?
  have hd : Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (Set.range (fun j => T j))) = Fintype.card ι := by
    first | exact finrank_span_eq_card hi | exact hi.finrank_span_eq_card | exact?
  change Function.Surjective T.mulVecLin
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  change T.rank = _
  rw [he, hd]
  simp

theorem raGauge_of_independent {n k m : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2))
    (b : Fin m → Fin k) (anchor : Fin k → Fin m) (hb : ∀ j, b (anchor j) = j)
    (hz : ∀ j i, M (anchor j) i = 0)
    (hi : LinearIndependent (ZMod 2)
      (fun a : {a : Fin m // a ≠ anchor (b a)} => M a.1)) :
    Function.Surjective (raGauge M b) := by
  classical
  apply raGauge_surjective M b anchor hb
  intro t ht
  let T : Matrix {a : Fin m // a ≠ anchor (b a)} (Fin n) (ZMod 2) := fun a => M a.1
  obtain ⟨x, hx⟩ := raRows_surj T hi (fun a => t a.1)
  refine ⟨x, ?_⟩
  funext a
  by_cases ha : a = anchor (b a)
  · calc
      M.mulVec x a = M.mulVec x (anchor (b a)) := congrArg _ ha
      _ = 0 := by simp [Matrix.mulVec, dotProduct, hz]
      _ = t (anchor (b a)) := (ht _).symm
      _ = t a := congrArg t ha.symm
  · exact congrFun hx ⟨a, ha⟩
```
