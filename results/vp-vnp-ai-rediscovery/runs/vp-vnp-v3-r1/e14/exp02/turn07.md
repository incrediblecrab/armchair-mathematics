```lean
namespace WireContract

abbrev Row (R : Type) (K n : ℕ) := Fin n → Fin K → R

def merge {β : Type} {n : ℕ} (f : β → β → β) (z : Fin (n+2) → β) :
    Fin (n+1) → β :=
  Fin.cons (f (z 0) (z (Fin.succ 0))) (fun j => z j.succ.succ)

def split {R : Type} [Zero R] [One R] {K n : ℕ} (red : ℕ → Fin K) (h : Fin K)
    (u : Row R K (n+1)) : Row R K (n+2) :=
  Fin.cons (fun i => if h = i then 1 else 0)
    (Fin.cons (fun j => u 0 (red (h.val + j.val))) (fun j => u j.succ))

def blend {R : Type} [CommSemiring R] {K : ℕ} (red : ℕ → Fin K)
    (v w : Fin K → R) (i : Fin K) : R :=
  ∑ j ∈ Finset.range (i.val+1),
    (i.val.choose j : R) * (v (red j) * w (red (i.val-j)))

inductive Tape : ℕ → Type where
  | out : Tape 1
  | perm {n} (e : Fin n ≃ Fin n) (t : Tape n) : Tape n
  | copy {n} (t : Tape (n+2)) : Tape (n+1)
  | plus {n} (t : Tape (n+1)) : Tape (n+2)
  | times {n} (t : Tape (n+1)) : Tape (n+2)

def Tape.run {α : Type} [Add α] [Mul α] :
    {n : ℕ} → Tape n → (Fin n → α) → α
  | _, .out, z => z 0
  | _, .perm e t, z => t.run (fun j => z (e j))
  | _, .copy t, z => t.run (Fin.cons (z 0) z)
  | _, .plus t, z => t.run (merge (· + ·) z)
  | _, .times t, z => t.run (merge (· * ·) z)

def Tape.contract {R : Type} [CommSemiring R] {K : ℕ} (red : ℕ → Fin K) (one : Fin K) :
    {n : ℕ} → Tape n → Row R K n → R
  | _, .out, u => u 0 one
  | _, .perm e t, u => t.contract red one (fun j => u (e j))
  | _, .copy t, u => ∑ h : Fin K, t.contract red one (split red h u)
  | _, .plus t, u => t.contract red one (merge (blend red) u)
  | _, .times t, u => t.contract red one (merge (· * ·) u)

section
variable {α R Ω : Type} [CommSemiring α] [CommSemiring R] [Fintype Ω]
variable (φ : Ω → α →+* R) {K n : ℕ}

def joint (z : Fin n → α) (o : Ω) (d : Fin n → Fin K) : R :=
  ∏ j, φ o (z j) ^ (d j).val

def term (u : Row R K n) (d : Fin n → Fin K) : R :=
  ∏ j, u j (d j)

def Represents {A : Type} [Fintype A] (z : Fin n → α) (u : A → Row R K n) : Prop :=
  ∀ d, (∑ o, joint φ z o d) = ∑ a, term (u a) d

variable {A : Type} [Fintype A] (red : ℕ → Fin K)
variable (cap : ∀ (o : Ω) (x : α) (j : ℕ), φ o x ^ j = φ o x ^ (red j).val)

private theorem copy_ok (z : Fin (n+1) → α) (u : A → Row R K (n+1))
    (ok : Represents φ z u) :
    Represents φ (Fin.cons (z 0) z) (fun a : A × Fin K => split red a.2 (u a.1)) := by
  classical
  intro d
  let i := d 0
  let j := d (Fin.succ 0)
  let ds : Fin n → Fin K := fun b => d b.succ.succ
  let Z (o : Ω) := ∏ b : Fin n, φ o (z b.succ) ^ (ds b).val
  let U (a : A) := ∏ b : Fin n, u a b.succ (ds b)
  have H := ok (Fin.cons (red (i.val+j.val)) ds)
  simp only [joint, term, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ] at H
  simp only [joint, term, split, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fintype.sum_prod_type]
  change (∑ o, φ o (z 0)^i.val * (φ o (z 0)^j.val * Z o)) =
    ∑ a, ∑ h : Fin K, (if h = i then (1 : R) else 0) *
      (u a 0 (red (h.val + j.val)) * U a)
  calc
    _ = ∑ o, φ o (z 0) ^ (red (i.val+j.val)).val * Z o := by
      apply Finset.sum_congr rfl
      intro o _
      rw [← mul_assoc, ← pow_add, cap o (z 0) (i.val+j.val)]
    _ = ∑ a, u a 0 (red (i.val+j.val)) * U a := H
    _ = _ := by simp [ite_mul]

private theorem times_ok (z : Fin (n+2) → α) (u : A → Row R K (n+2))
    (ok : Represents φ z u) :
    Represents φ (merge (· * ·) z) (fun a => merge (· * ·) (u a)) := by
  intro d
  simpa only [joint, term, merge, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    map_mul, mul_pow, Pi.mul_apply, mul_assoc] using
    ok (Fin.cons (d 0) (Fin.cons (d 0) (fun j => d j.succ)))

private theorem plus_ok (z : Fin (n+2) → α) (u : A → Row R K (n+2))
    (ok : Represents φ z u) :
    Represents φ (merge (· + ·) z) (fun a => merge (blend red) (u a)) := by
  classical
  intro d
  let i := d 0
  let ds : Fin n → Fin K := fun b => d b.succ
  let x := z 0
  let y := z (Fin.succ 0)
  let Z (o : Ω) := ∏ b : Fin n, φ o (z b.succ.succ) ^ (ds b).val
  let U (a : A) := ∏ b : Fin n, u a b.succ.succ (ds b)
  let v (a : A) := u a 0
  let w (a : A) := u a (Fin.succ 0)
  let c (j : ℕ) : R := i.val.choose j
  have H (p q : Fin K) :
      (∑ o, φ o x ^ p.val * (φ o y ^ q.val * Z o)) =
        ∑ a, v a p * (w a q * U a) := by
    simpa only [joint, term, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      using ok (Fin.cons p (Fin.cons q ds))
  simp only [joint, term, merge, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, map_add]
  change (∑ o, (φ o x + φ o y)^i.val * Z o) =
    ∑ a, blend red (v a) (w a) i * U a
  calc
    _ = ∑ o, ∑ j ∈ Finset.range (i.val+1), c j *
        (φ o x ^ (red j).val * (φ o y ^ (red (i.val-j)).val * Z o)) := by
      apply Finset.sum_congr rfl
      intro o _
      rw [add_pow, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [cap o x j, cap o y (i.val-j)]
      dsimp [c]
      ac_rfl
    _ = ∑ j ∈ Finset.range (i.val+1), ∑ o, c j *
        (φ o x ^ (red j).val * (φ o y ^ (red (i.val-j)).val * Z o)) :=
      Finset.sum_comm
    _ = ∑ j ∈ Finset.range (i.val+1), ∑ a, c j *
        (v a (red j) * (w a (red (i.val-j)) * U a)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.mul_sum, ← Finset.mul_sum, H]
    _ = ∑ a, ∑ j ∈ Finset.range (i.val+1), c j *
        (v a (red j) * (w a (red (i.val-j)) * U a)) := Finset.sum_comm
    _ = _ := by simp only [blend, Finset.sum_mul, mul_assoc, c]

private theorem perm_ok (e : Fin n ≃ Fin n) (z : Fin n → α) (u : A → Row R K n)
    (ok : Represents φ z u) :
    Represents φ (fun j => z (e j)) (fun a j => u a (e j)) := by
  classical
  intro d
  have hp (o : Ω) : joint φ (fun j => z (e j)) o d =
      joint φ z o (fun j => d (e.symm j)) := by
    unfold joint
    simpa using e.prod_comp (fun j => φ o (z j) ^ (d (e.symm j)).val)
  have ht (a : A) : term (fun j => u a (e j)) d =
      term (u a) (fun j => d (e.symm j)) := by
    unfold term
    simpa using e.prod_comp (fun j => u a j (d (e.symm j)))
  simpa only [hp, ht] using ok (fun j => d (e.symm j))

theorem Tape.contract_correct (one : Fin K) (h1 : one.val = 1) (t : Tape n) :
    ∀ (A : Type) [Fintype A] (z : Fin n → α) (u : A → Row R K n),
      Represents φ z u → (∑ o, φ o (t.run z)) = ∑ a, t.contract red one (u a) := by
  induction t with
  | out =>
    intro A _ z u ok
    simpa [Tape.run, Tape.contract, joint, term, h1, Fin.prod_univ_succ] using
      ok (fun _ => one)
  | perm e t ih =>
    intro A _ z u ok
    exact ih A _ _ (perm_ok φ e z u ok)
  | copy t ih =>
    intro A _ z u ok
    simpa only [Tape.run, Tape.contract, Fintype.sum_prod_type] using
      ih (A × Fin K) _ _ (copy_ok φ red cap z u ok)
  | plus t ih =>
    intro A _ z u ok
    exact ih A _ _ (plus_ok φ red cap z u ok)
  | times t ih =>
    intro A _ z u ok
    exact ih A _ _ (times_ok φ z u ok)

end

-- Scalar work for contract with materialized rows: reindexing an existing
-- entry is free. Copy charges K additions to sum its K branch results.
def Tape.work (K : ℕ) : {n : ℕ} → Tape n → ℕ
  | _, .out => 0
  | _, .perm _ t => t.work K
  | _, .copy t => K * (1 + t.work K)
  | _, .plus t => 4*K*K+K + t.work K
  | _, .times t => K + t.work K

def Tape.copies : {n : ℕ} → Tape n → ℕ
  | _, .out => 0
  | _, .perm _ t => t.copies
  | _, .copy t => t.copies + 1
  | _, .plus t => t.copies
  | _, .times t => t.copies

def Tape.steps : {n : ℕ} → Tape n → ℕ
  | _, .out => 0
  | _, .perm _ t => t.steps
  | _, .copy t => t.steps + 1
  | _, .plus t => t.steps + 1
  | _, .times t => t.steps + 1

theorem Tape.work_bound {n : ℕ} (t : Tape n) (K : ℕ) (hK : 0 < K) :
    t.work K ≤ (t.steps * (4*K*K+K+1)) * K^t.copies := by
  let C := 4*K*K+K+1
  change t.work K ≤ (t.steps*C) * K^t.copies
  have hC : 1 ≤ C := by dsimp [C]; omega
  induction t with
  | out => simp [Tape.work, Tape.steps]
  | perm e t ih => exact ih
  | copy t ih =>
    simp only [Tape.work, Tape.steps, Tape.copies, pow_succ, Nat.add_mul]
    have hpos : 1 ≤ C * K^t.copies := Nat.mul_pos (by omega) (pow_pos hK _)
    calc
      _ ≤ K * (1 + t.steps*C*K^t.copies) := by gcongr
      _ ≤ K * (C*K^t.copies + t.steps*C*K^t.copies) := by gcongr
      _ = _ := by ring
  | plus t ih =>
    simp only [Tape.work, Tape.steps, Tape.copies, Nat.add_mul, one_mul]
    have hp : 1 ≤ K^t.copies := pow_pos hK _
    have hle : 4*K*K+K ≤ C*K^t.copies := by
      calc
        _ ≤ C := by dsimp [C]; omega
        _ = C*1 := by simp
        _ ≤ _ := Nat.mul_le_mul_left _ hp
    omega
  | times t ih =>
    simp only [Tape.work, Tape.steps, Tape.copies, Nat.add_mul, one_mul]
    have hp : 1 ≤ K^t.copies := pow_pos hK _
    have hle : K ≤ C*K^t.copies := by
      calc
        _ ≤ C := by dsimp [C]; omega
        _ = C*1 := by simp
        _ ≤ _ := Nat.mul_le_mul_left _ hp
    omega

end WireContract
```
