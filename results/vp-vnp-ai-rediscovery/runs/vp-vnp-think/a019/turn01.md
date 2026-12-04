```lean
namespace MomentCubature

variable {R S : Type} [CommRing R] [CommRing S]

-- At m = -1 over ZMod 3, a power x^j is defective exactly when j is positive and even.
noncomputable def momentDefects {n : ℕ} (m : R) (u : Fin n → R → R) : ℕ := by
  classical
  exact ∑ i, if u i 0 + u i 1 = 2 * u i m then 0 else 1

private abbrev Probes (R : Type) (n : ℕ) := List (R × (Fin n → R))

private def pushNode {n : ℕ} (a x : R) (q : Probes R n) : Probes R (n+1) :=
  q.map fun z => (a * z.1, Fin.cons x z.2)

private def probes (m : R) : (n t : ℕ) → Probes R n
  | 0, _ => [(1, Fin.elim0)]
  | n+1, 0 => pushNode 2 m (probes m n 0)
  | n+1, t+1 =>
      pushNode 2 m (probes m n (t+1)) ++
      pushNode 1 0 (probes m n t) ++
      pushNode 1 1 (probes m n t) ++
      pushNode (-2) m (probes m n t)

private theorem probes_length (m : R) (n t : ℕ) :
    (probes m n t).length ≤ (1 + 3*n)^t := by
  induction n generalizing t with
  | zero => simp [probes]
  | succ n ih =>
    cases t with
    | zero => simpa [probes, pushNode] using ih 0
    | succ t =>
      simp only [probes, List.length_append, pushNode, List.length_map]
      have h₀ := ih t
      have h₁ := ih (t+1)
      have hp : (1 + 3*n)^t ≤ (1 + 3*(n+1))^t :=
        Nat.pow_le_pow_left (by omega) _
      calc
        _ ≤ (1 + 3*n)^(t+1) + (1 + 3*n)^t + (1 + 3*n)^t + (1 + 3*n)^t := by
          omega
        _ = (1 + 3*n)^t * (1 + 3*(n+1)) := by rw [pow_succ]; ring
        _ ≤ _ := by rw [pow_succ]; exact Nat.mul_le_mul_right _ hp

private def measure {n : ℕ} (φ : R →+* S) (q : Probes R n)
    (f : (Fin n → R) → S) : S :=
  (q.map fun z => φ z.1 * f z.2).sum

private def sample {n : ℕ} (q : Probes R n) (f : (Fin n → R) → R) : R :=
  measure (RingHom.id R) q f

private def tensor {n : ℕ} (u : Fin n → R → R) (z : Fin n → R) : R :=
  ∏ i, u i (z i)

private theorem sample_append {n : ℕ} (q l : Probes R n) (f : (Fin n → R) → R) :
    sample (q ++ l) f = sample q f + sample l f := by
  simp [sample, measure]

private theorem sample_pushNode {n : ℕ} (a x : R) (q : Probes R n)
    (u : Fin (n+1) → R → R) :
    sample (pushNode a x q) (tensor u) =
      (a * u 0 x) * sample q (tensor (fun i => u i.succ)) := by
  induction q with
  | nil => simp [pushNode, sample, measure]
  | cons z q ih =>
    change (a * z.1) * tensor u (Fin.cons x z.2) +
        sample (pushNode a x q) (tensor u) =
      (a * u 0 x) * (z.1 * tensor (fun i => u i.succ) z.2 +
        sample q (tensor (fun i => u i.succ)))
    have hh : tensor u (Fin.cons x z.2) = u 0 x * tensor (fun i => u i.succ) z.2 := by
      simp only [tensor, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [ih, hh]
    ring

private theorem sparse_tensor (m : R) (n t : ℕ) (u : Fin n → R → R)
    (h : momentDefects m u ≤ t) :
    sample (probes m n t) (tensor u) = ∏ i, (u i 0 + u i 1) := by
  classical
  induction n generalizing t with
  | zero => simp [probes, sample, measure, tensor]
  | succ n ih =>
    let v : Fin n → R → R := fun i => u i.succ
    have hs : momentDefects m u =
        (if u 0 0 + u 0 1 = 2 * u 0 m then 0 else 1) + momentDefects m v := by
      simp only [momentDefects, Fin.sum_univ_succ, v]
    have ht : momentDefects m v ≤ t := by omega
    rw [Fin.prod_univ_succ]
    cases t with
    | zero =>
      have good : u 0 0 + u 0 1 = 2 * u 0 m := by
        by_contra hb
        rw [if_neg hb] at hs
        omega
      rw [probes, sample_pushNode]
      change (2 * u 0 m) * sample (probes m n 0) (tensor v) = _
      rw [ih 0 v ht, good]
    | succ t =>
      have step : sample (probes m (n+1) (t+1)) (tensor u) =
          (2 * u 0 m) * sample (probes m n (t+1)) (tensor v) +
          ((u 0 0 + u 0 1) - 2 * u 0 m) * sample (probes m n t) (tensor v) := by
        simp only [probes, sample_append, sample_pushNode, v]
        ring
      rw [step, ih (t+1) v ht]
      by_cases good : u 0 0 + u 0 1 = 2 * u 0 m
      · rw [good, sub_self, zero_mul, add_zero]
      · rw [if_neg good] at hs
        have ht' : momentDefects m v ≤ t := by omega
        rw [ih t v ht']
        ring

private theorem cube_tensor {n : ℕ} (u : Fin n → R → R) :
    (∑ e : Fin n → Bool, tensor u (fun i => if e i then 1 else 0)) =
      ∏ i, (u i 0 + u i 1) := by
  classical
  let a (i : Fin n) (b : Bool) : R := u i (if b then 1 else 0)
  have hu : (Finset.univ : Finset Bool) = {false, true} := by
    ext b
    cases b <;> simp
  have ha (i : Fin n) : u i 0 + u i 1 = ∑ b : Bool, a i b := by
    simp [hu, a, add_comm]
  simp only [ha]
  change (∑ e : Fin n → Bool, ∏ i, a i (e i)) = ∏ i, ∑ b : Bool, a i b
  symm
  first
  | exact Fintype.prod_sum _
  | exact Finset.prod_univ_sum _
  | exact?

private theorem measure_factor {n : ℕ} (φ : R →+* S) (q : Probes R n)
    (c : S) (g : (Fin n → R) → R) :
    measure φ q (fun z => c * φ (g z)) = c * φ (sample q g) := by
  induction q with
  | nil => simp [measure, sample]
  | cons z q ih =>
    change φ z.1 * (c * φ (g z.2)) + measure φ q (fun z => c * φ (g z)) =
      c * φ (z.1 * g z.2 + sample q g)
    rw [ih, map_add, map_mul]
    ring

private theorem measure_sum {n : ℕ} {ι : Type} (φ : R →+* S) (q : Probes R n)
    (s : Finset ι) (f : ι → (Fin n → R) → S) :
    measure φ q (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, measure φ q (f i) := by
  induction q with
  | nil => simp [measure]
  | cons z q ih =>
    change φ z.1 * (∑ i ∈ s, f i z.2) + measure φ q (fun y => ∑ i ∈ s, f i y) =
      ∑ i ∈ s, (φ z.1 * f i z.2 + measure φ q (f i))
    rw [ih, Finset.mul_sum, Finset.sum_add_distrib]

private theorem monomial_tensor {V : Type} [Fintype V] {n : ℕ} (z : Fin n → R)
    (d : (V ⊕ Fin n) →₀ ℕ) (c : R) :
    aeval (Sum.elim (X : V → MvPolynomial V R) (fun i => C (z i))) (monomial d c) =
      (C c * ∏ j : V, X j ^ d (.inl j)) *
        C (tensor (fun i x => x ^ d (.inr i)) z) := by
  classical
  let w : V ⊕ Fin n → MvPolynomial V R := Sum.elim X (fun i => C (z i))
  change aeval w (monomial d c) = _
  rw [aeval_monomial]
  have hp : d.prod (fun j k => w j ^ k) = ∏ j, w j ^ d j := by
    apply Finset.prod_subset (Finset.subset_univ _)
    intro j _ hj
    have hz : d j = 0 := by simpa [Finsupp.mem_support_iff] using hj
    simp [hz]
  change C c * d.prod (fun j k => w j ^ k) = _
  rw [hp, Fintype.prod_sum_type]
  simp [w, tensor, mul_assoc]

-- The same polynomial-size list works for every verifier at this arity and
-- defect budget. The exceptional indices need not be shared by its monomials.
theorem sparse_boolean_cubature (m : R) (n t : ℕ) :
    ∃ q : List (R × (Fin n → R)), q.length ≤ (1 + 3*n)^t ∧
      ∀ {V : Type} [Fintype V] (p : MvPolynomial (V ⊕ Fin n) R),
        (∀ d ∈ p.support, momentDefects m (fun i x => x ^ d (.inr i)) ≤ t) →
        (∑ e : Fin n → Bool, aeval (Sum.elim (X : V → MvPolynomial V R)
          (fun i => if e i then 1 else 0)) p) =
          (q.map fun z => C z.1 * aeval (Sum.elim (X : V → MvPolynomial V R)
            (fun i => C (z.2 i))) p).sum := by
  classical
  refine ⟨probes m n t, probes_length m n t, ?_⟩
  intro V inst p h
  let φ : R →+* MvPolynomial V R := C
  let A (z : Fin n → R) : MvPolynomial (V ⊕ Fin n) R →ₐ[R] MvPolynomial V R :=
    aeval (Sum.elim X (fun i => C (z i)))
  let B (e : Fin n → Bool) (i : Fin n) : R := if e i then 1 else 0
  let c : ((V ⊕ Fin n) →₀ ℕ) → R := by
    first | exact fun d => p.coeff d | exact fun d => coeff d p
  let W (d : (V ⊕ Fin n) →₀ ℕ) : MvPolynomial V R :=
    C (c d) * ∏ j : V, X j ^ d (.inl j)
  let u (d : (V ⊕ Fin n) →₀ ℕ) (i : Fin n) (x : R) := x ^ d (.inr i)
  let term (d : (V ⊕ Fin n) →₀ ℕ) (z : Fin n → R) := W d * φ (tensor (u d) z)
  have expand (z : Fin n → R) : A z p = ∑ d ∈ p.support, term d z := by
    calc
      _ = A z (∑ d ∈ p.support, monomial d (c d)) := congrArg (A z) p.as_sum
      _ = _ := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun d _ => monomial_tensor z d (c d)
  have bits (e : Fin n → Bool) :
      aeval (Sum.elim (X : V → MvPolynomial V R) (fun i => if e i then 1 else 0)) p =
        A (B e) p := by
    have hh : (fun i : Fin n => if e i then (1 : MvPolynomial V R) else 0) =
        fun i => C (B e i) := by
      funext i
      cases he : e i <;> simp [B, he]
    rw [hh]
  change (∑ e : Fin n → Bool, _) = measure φ (probes m n t) (fun z => A z p)
  simp_rw [bits, expand]
  rw [Finset.sum_comm, measure_sum]
  apply Finset.sum_congr rfl
  intro d hd
  change (∑ e : Fin n → Bool, W d * φ (tensor (u d) (B e))) =
    measure φ (probes m n t) (fun z => W d * φ (tensor (u d) z))
  rw [← Finset.mul_sum, ← map_sum, measure_factor, sparse_tensor m n t (u d) (h d hd)]
  exact congrArg (fun x : R => W d * φ x) (cube_tensor (u d))

end MomentCubature
```
