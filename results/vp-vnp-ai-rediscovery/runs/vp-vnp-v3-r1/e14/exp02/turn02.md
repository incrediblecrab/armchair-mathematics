```lean
namespace WireRows

abbrev Row (R : Type) (K n : ℕ) := Fin n → Fin K → R
abbrev Wires (R Ω : Type) (n : ℕ) := Fin n → Ω → R

def term {R : Type} [CommSemiring R] {K n : ℕ}
    (u : Row R K n) (d : Fin n → Fin K) : R := ∏ j, u j (d j)

def point {R Ω : Type} [CommSemiring R] {K n : ℕ}
    (z : Wires R Ω n) (o : Ω) (d : Fin n → Fin K) : R :=
  ∏ j, z j o ^ (d j).val

def Correct {R Ω A : Type} [CommSemiring R] [Fintype Ω] [Fintype A]
    {K n : ℕ} (z : Wires R Ω n) (u : A → Row R K n) : Prop :=
  ∀ d : Fin n → Fin K, (∑ o, point z o d) = ∑ a, term (u a) d

section
variable {R Ω A : Type} [CommSemiring R] [Fintype Ω] [Fintype A] {K n : ℕ}

theorem term_cons (x : Fin K → R) (u : Row R K n) (d : Fin (n+1) → Fin K) :
    term (Fin.cons x u) d = x (d 0) * term u (fun j => d j.succ) := by
  simp [term, Fin.prod_univ_succ]

theorem point_cons (x : Ω → R) (z : Wires R Ω n) (o : Ω) (d : Fin (n+1) → Fin K) :
    point (Fin.cons x z) o d = x o ^ (d 0).val * point z o (fun j => d j.succ) := by
  simp [point, Fin.prod_univ_succ]

theorem copy (red : ℕ → Fin K) (x : Ω → R) (z : Wires R Ω n)
    (hx : ∀ o j, x o ^ j = x o ^ (red j).val)
    (v : A → Fin K → R) (u : A → Row R K n)
    (h : Correct (Fin.cons x z) (fun a => Fin.cons (v a) (u a))) :
    Correct (Fin.cons x (Fin.cons x z))
      (fun p : A × Fin K => Fin.cons (fun i => if p.2 = i then (1 : R) else 0)
        (Fin.cons (fun j => v p.1 (red (p.2.val + j.val))) (u p.1))) := by
  classical
  intro d
  let i := d 0
  let j := d (Fin.succ 0)
  let ds : Fin n → Fin K := fun k => d k.succ.succ
  have H := h (Fin.cons (red (i.val + j.val)) ds)
  simp only [point_cons, term_cons, Fin.cons_zero, Fin.cons_succ] at H
  simp only [point_cons, term_cons, Fintype.sum_prod_type]
  change (∑ o, x o ^ i.val * (x o ^ j.val * point z o ds)) =
    ∑ a, ∑ h : Fin K, (if h = i then (1 : R) else 0) *
      (v a (red (h.val + j.val)) * term (u a) ds)
  calc
    _ = ∑ o, x o ^ (red (i.val + j.val)).val * point z o ds := by
      apply Finset.sum_congr rfl
      intro o _
      rw [← mul_assoc, ← pow_add, hx o (i.val + j.val)]
    _ = ∑ a, v a (red (i.val + j.val)) * term (u a) ds := H
    _ = _ := by simp [ite_mul]

theorem product (x y : Ω → R) (z : Wires R Ω n)
    (v w : A → Fin K → R) (u : A → Row R K n)
    (h : Correct (Fin.cons x (Fin.cons y z))
      (fun a => Fin.cons (v a) (Fin.cons (w a) (u a)))) :
    Correct (Fin.cons (fun o => x o * y o) z)
      (fun a => Fin.cons (fun i => v a i * w a i) (u a)) := by
  intro d
  simpa only [point_cons, term_cons, Fin.cons_zero, Fin.cons_succ, mul_pow, mul_assoc]
    using h (Fin.cons (d 0) (Fin.cons (d 0) (fun j => d j.succ)))

def blend (red : ℕ → Fin K) (v w : Fin K → R) (i : Fin K) : R :=
  ∑ j ∈ Finset.range (i.val+1),
    (i.val.choose j : R) * (v (red j) * w (red (i.val-j)))

theorem addition (red : ℕ → Fin K) (x y : Ω → R) (z : Wires R Ω n)
    (hx : ∀ o j, x o ^ j = x o ^ (red j).val)
    (hy : ∀ o j, y o ^ j = y o ^ (red j).val)
    (v w : A → Fin K → R) (u : A → Row R K n)
    (h : Correct (Fin.cons x (Fin.cons y z))
      (fun a => Fin.cons (v a) (Fin.cons (w a) (u a)))) :
    Correct (Fin.cons (fun o => x o + y o) z)
      (fun a => Fin.cons (blend red (v a) (w a)) (u a)) := by
  classical
  intro d
  let i := d 0
  let ds : Fin n → Fin K := fun j => d j.succ
  have H (p q : Fin K) := h (Fin.cons p (Fin.cons q ds))
  simp only [point_cons, term_cons, Fin.cons_zero, Fin.cons_succ] at H
  simp only [point_cons, term_cons]
  change (∑ o, (x o + y o)^i.val * point z o ds) =
    ∑ a, blend red (v a) (w a) i * term (u a) ds
  let c (j : ℕ) : R := i.val.choose j
  calc
    _ = ∑ o, ∑ j ∈ Finset.range (i.val+1), c j *
        (x o ^ (red j).val * (y o ^ (red (i.val-j)).val * point z o ds)) := by
      apply Finset.sum_congr rfl
      intro o _
      rw [add_pow, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [hx o j, hy o (i.val-j)]
      dsimp [c]
      ac_rfl
    _ = ∑ j ∈ Finset.range (i.val+1), ∑ o, c j *
        (x o ^ (red j).val * (y o ^ (red (i.val-j)).val * point z o ds)) :=
      Finset.sum_comm
    _ = ∑ j ∈ Finset.range (i.val+1), ∑ a, c j *
        (v a (red j) * (w a (red (i.val-j)) * term (u a) ds)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.mul_sum, ← Finset.mul_sum, H]
    _ = ∑ a, ∑ j ∈ Finset.range (i.val+1), c j *
        (v a (red j) * (w a (red (i.val-j)) * term (u a) ds)) := Finset.sum_comm
    _ = _ := by simp only [blend, Finset.sum_mul, mul_assoc, c]

theorem reorder (e : Fin n ≃ Fin n) (z : Wires R Ω n) (u : A → Row R K n)
    (h : Correct z u) :
    Correct (fun j => z (e j)) (fun a j => u a (e j)) := by
  classical
  intro d
  have hp (o : Ω) : point (fun j => z (e j)) o d =
      point z o (fun j => d (e.symm j)) := by
    unfold point
    simpa using e.prod_comp (fun j => z j o ^ (d (e.symm j)).val)
  have ht (a : A) : term (fun j => u a (e j)) d =
      term (u a) (fun j => d (e.symm j)) := by
    unfold term
    simpa using e.prod_comp (fun j => u a j (d (e.symm j)))
  simpa only [hp, ht] using h (fun j => d (e.symm j))

end

theorem scalar_bit (c : ZMod 2) : c = 0 ∨ c = 1 :=
  (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) c

end WireRows
```
