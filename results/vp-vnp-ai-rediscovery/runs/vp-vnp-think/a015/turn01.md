```lean
namespace FiniteScalarDescent

open MvPolynomial

variable {K L V : Type} [Field K] [Field L] [Algebra K L]

private def Seen (l : ℕ → MvPolynomial V K) (n : ℕ) : Set (MvPolynomial V K) :=
  {p | ∃ i < n, l i = p}

private def Gate (T : Set (MvPolynomial V K)) (p : MvPolynomial V K) : Prop :=
  (∃ v, p = X v) ∨ (∃ a, p = C a) ∨
  (∃ x ∈ T, ∃ y ∈ T, p = x + y) ∨ (∃ x ∈ T, ∃ y ∈ T, p = x * y)

private def Pool (n : ℕ) (T : Set (MvPolynomial V K)) : Prop :=
  ∃ l, (∀ j, Gate (Seen l j) (l j)) ∧ T ⊆ Seen l n

private theorem gateMono {T U : Set (MvPolynomial V K)} {p} (h : T ⊆ U)
    (hp : Gate T p) : Gate U p := by
  rcases hp with hx | hc | ⟨x, hx, y, hy, e⟩ | ⟨x, hx, y, hy, e⟩
  · exact Or.inl hx
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr (Or.inl ⟨x, h hx, y, h hy, e⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨x, h hx, y, h hy, e⟩))

private theorem emptyPool : Pool 0 (∅ : Set (MvPolynomial V K)) :=
  ⟨fun _ => C 0, fun _ => Or.inr (Or.inl ⟨0, rfl⟩), Set.empty_subset _⟩

private theorem relax {n m : ℕ} {T U : Set (MvPolynomial V K)}
    (h : Pool n T) (hn : n ≤ m) (hu : U ⊆ T) : Pool m U := by
  obtain ⟨l, hl, hT⟩ := h
  refine ⟨l, hl, ?_⟩
  intro p hp
  obtain ⟨i, hi, e⟩ := hT (hu hp)
  exact ⟨i, hi.trans_le hn, e⟩

private theorem appendGate {n : ℕ} {T : Set (MvPolynomial V K)} {p}
    (h : Pool n T) (hp : Gate T p) : Pool (n + 1) (insert p T) := by
  obtain ⟨l, hl, hT⟩ := h
  let f (j : ℕ) := if j < n then l j else if j = n then p else C 0
  have old (j : ℕ) (hj : j ≤ n) : Seen l j ⊆ Seen f j := by
    rintro q ⟨i, hi, e⟩
    exact ⟨i, hi, by simpa [f, hi.trans_le hj] using e⟩
  refine ⟨f, ?_, ?_⟩
  · intro j
    by_cases hj : j < n
    · simpa only [f, if_pos hj] using gateMono (old j hj.le) (hl j)
    · by_cases he : j = n
      · subst j
        simpa [f] using gateMono (hT.trans (old n le_rfl)) hp
      · exact Or.inr (Or.inl ⟨0, by simp [f, hj, he]⟩)
  · intro q hq
    rcases Set.mem_insert_iff.mp hq with rfl | hq
    · exact ⟨n, by omega, by simp [f]⟩
    · obtain ⟨i, hi, e⟩ := old n le_rfl (hT hq)
      exact ⟨i, by omega, e⟩

private theorem readPool {n : ℕ} {T : Set (MvPolynomial V K)} {p}
    (h : Pool n T) (hp : p ∈ T) : Computes p n := by
  obtain ⟨l, hl, hT⟩ := h
  refine ⟨l, ?_, hT hp⟩
  intro j _
  rcases hl j with hx | hc |
    ⟨x, ⟨a, ha, ea⟩, y, ⟨b, hb, eb⟩, e⟩ |
    ⟨x, ⟨a, ha, ea⟩, y, ⟨b, hb, eb⟩, e⟩
  · exact Or.inl hx
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr (Or.inl ⟨a, ha, b, hb, by simpa only [ea, eb] using e⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a, ha, b, hb, by simpa only [ea, eb] using e⟩))

private def Emit (T : Set (MvPolynomial V K)) (c : ℕ) (p : MvPolynomial V K) : Prop :=
  ∀ {n U}, Pool n U → T ⊆ U → Pool (n + c) (insert p U)

private theorem eBound {T : Set (MvPolynomial V K)} {a b p}
    (h : Emit T a p) (hab : a ≤ b) : Emit T b p := by
  intro n U hn hu
  exact relax (h hn hu) (Nat.add_le_add_left hab n) (fun _ hx => hx)

private theorem eRef {T : Set (MvPolynomial V K)} {p} (hp : p ∈ T) : Emit T 0 p := by
  intro n U hn hu
  apply relax hn (by omega)
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl | hx
  · exact hu hp
  · exact hx

private theorem eConst (T : Set (MvPolynomial V K)) (a : K) : Emit T 1 (C a) := by
  intro n U hn _
  exact appendGate hn (Or.inr (Or.inl ⟨a, rfl⟩))

private theorem eVar (T : Set (MvPolynomial V K)) (v : V) : Emit T 1 (X v) := by
  intro n U hn _
  exact appendGate hn (Or.inl ⟨v, rfl⟩)

private theorem ePair {T : Set (MvPolynomial V K)} {p q z a b}
    (hp : Emit T a p) (hq : Emit T b q)
    (hz : ∀ W : Set (MvPolynomial V K), p ∈ W → q ∈ W → Gate W z) :
    Emit T (a + b + 1) z := by
  intro n U hn hu
  have h₁ := hp hn hu
  have h₂ := hq h₁ (fun x hx => Set.mem_insert_of_mem _ (hu hx))
  have h₃ := appendGate h₂ (hz _ (by simp) (by simp))
  apply relax h₃ (by omega)
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl | hx
  · simp
  · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hx))

private theorem eAdd {T : Set (MvPolynomial V K)} {p q a b}
    (hp : Emit T a p) (hq : Emit T b q) : Emit T (a + b + 1) (p + q) :=
  ePair hp hq fun _ h h' => Or.inr (Or.inr (Or.inl ⟨p, h, q, h', rfl⟩))

private theorem eMul {T : Set (MvPolynomial V K)} {p q a b}
    (hp : Emit T a p) (hq : Emit T b q) : Emit T (a + b + 1) (p * q) :=
  ePair hp hq fun _ h h' => Or.inr (Or.inr (Or.inr ⟨p, h, q, h', rfl⟩))

private theorem eSum (d c : ℕ) (T : Set (MvPolynomial V K))
    (u : Fin d → MvPolynomial V K) (hu : ∀ i, Emit T c (u i)) :
    Emit T (1 + d * (c + 1)) (∑ i, u i) := by
  induction d with
  | zero => simpa using eConst T (0 : K)
  | succ d ih =>
    rw [Fin.sum_univ_succ]
    have ht := ih (fun i => u i.succ) (fun i => hu i.succ)
    have h := eAdd (hu 0) ht
    convert h using 1 <;> ring

private theorem batch {n c : ℕ} {T U : Set (MvPolynomial V K)} (hn : Pool n U)
    (hTU : T ⊆ U) {d : ℕ} (u : Fin d → MvPolynomial V K)
    (hu : ∀ i, Emit T c (u i)) :
    ∃ W, Pool (n + d * c) W ∧ U ⊆ W ∧ ∀ i, u i ∈ W := by
  induction d with
  | zero => exact ⟨U, by simpa using hn, fun _ hx => hx, Fin.elim0⟩
  | succ d ih =>
    obtain ⟨W, hw, hUW, hm⟩ := ih (fun i => u i.succ) (fun i => hu i.succ)
    have hv := hu 0 hw (hTU.trans hUW)
    refine ⟨insert (u 0) W, ?_, ?_, ?_⟩
    · simpa only [Nat.succ_mul, Nat.add_assoc] using hv
    · intro x hx
      exact Set.mem_insert_of_mem _ (hUW hx)
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · exact Set.mem_insert_of_mem _ (hm j)

private noncomputable def project (f : L →ₗ[K] K) :
    MvPolynomial V L →+ MvPolynomial V K where
  toFun p := Finsupp.mapRange f f.map_zero p
  map_zero' := by
    apply MvPolynomial.ext
    intro m
    exact f.map_zero
  map_add' p q := by
    apply MvPolynomial.ext
    intro m
    exact f.map_add _ _

private theorem projectCoeff (f : L →ₗ[K] K) (p : MvPolynomial V L) (m : V →₀ ℕ) :
    (project f p).coeff m = f (p.coeff m) := rfl

private theorem projectPure (f : L →ₗ[K] K) (a : L) (p : MvPolynomial V K) :
    project f (C a * MvPolynomial.map (algebraMap K L) p) = C (f a) * p := by
  apply MvPolynomial.ext
  intro m
  have h : f (a * algebraMap K L (p.coeff m)) = f a * p.coeff m := by
    calc
      _ = f ((p.coeff m) • a) := by rw [Algebra.smul_def, mul_comm]
      _ = _ := by simp [mul_comm]
  simpa only [projectCoeff, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map] using h

private theorem basisExpand {d : ℕ} (b : Module.Basis (Fin d) K L) (p : MvPolynomial V L) :
    (∑ j, C (b j) * MvPolynomial.map (algebraMap K L) (project (b.coord j) p)) = p := by
  apply MvPolynomial.ext
  intro m
  have h := b.sum_repr (p.coeff m)
  change (∑ j, b.coord j (p.coeff m) • b j) = p.coeff m at h
  first
  | simpa [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map,
      projectCoeff, Algebra.smul_def, mul_comm] using h
  | simpa [MvPolynomial.finset_sum_coeff, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map,
      projectCoeff, Algebra.smul_def, mul_comm] using h
  | simpa [projectCoeff, Algebra.smul_def, mul_comm] using h

private theorem projectProduct {d : ℕ} (b : Module.Basis (Fin d) K L)
    (i : Fin d) (p q : MvPolynomial V L) :
    project (b.coord i) (p * q) =
      ∑ j, ∑ k, C (b.coord i (b j * b k)) *
        (project (b.coord j) p * project (b.coord k) q) := by
  let A (j : Fin d) := project (b.coord j) p
  let B (k : Fin d) := project (b.coord k) q
  let lift := MvPolynomial.map (σ := V) (algebraMap K L)
  calc
    _ = project (b.coord i)
        ((∑ j, C (b j) * lift (A j)) * ∑ k, C (b k) * lift (B k)) := by
          rw [show (∑ j, C (b j) * lift (A j)) = p from basisExpand b p,
              show (∑ k, C (b k) * lift (B k)) = q from basisExpand b q]
    _ = ∑ j, ∑ k, project (b.coord i) (C (b j * b k) * lift (A j * B k)) := by
          rw [Finset.sum_mul, map_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.mul_sum, map_sum]
          apply Finset.sum_congr rfl
          intro k _
          apply congrArg (project (b.coord i))
          simp only [map_mul]
          ring
    _ = _ := by simp only [lift, projectPure, A, B]

/-- Restricting scalars along a finite field extension costs only a constant factor
in circuit size, uniformly in the polynomial, its variables, and its degree. -/
theorem computes_descend_finite_basis {d : ℕ} (b : Module.Basis (Fin d) K L)
    (p : MvPolynomial V K) {s : ℕ}
    (hp : Computes (MvPolynomial.map (algebraMap K L) p) s) :
    Computes p (s * (d * (3 + d * ((1 + d * 4) + 1))) + 2) := by
  classical
  obtain ⟨l, hl, out, hout, heq⟩ := hp
  let B := 3 + d * ((1 + d * 4) + 1)
  let M := d * B
  have sim (k : ℕ) (hk : k ≤ s) :
      ∃ T : Set (MvPolynomial V K), Pool (k * M) T ∧
        ∀ j < k, ∀ i : Fin d, project (b.coord i) (l j) ∈ T := by
    induction k with
    | zero =>
      exact ⟨∅, by simpa using (emptyPool (K := K) (V := V)), by intro j hj; omega⟩
    | succ k ih =>
      obtain ⟨T, hT, hm⟩ := ih (by omega)
      have row (i : Fin d) : Emit T B (project (b.coord i) (l k)) := by
        rcases hl k (by omega) with ⟨v, e⟩ | ⟨a, e⟩ |
          ⟨j, hj, t, ht, e⟩ | ⟨j, hj, t, ht, e⟩
        · have hX : project (b.coord i) (X v) = C (b.coord i 1) * X v := by
            simpa using projectPure (b.coord i) (1 : L) (X v : MvPolynomial V K)
          rw [e, hX]
          apply eBound (eMul (eConst T _) (eVar T _))
          dsimp [B]
          omega
        · have hC : project (b.coord i) (C a : MvPolynomial V L) = C (b.coord i a) := by
            simpa using projectPure (b.coord i) a (1 : MvPolynomial V K)
          rw [e, hC]
          apply eBound (eConst T _)
          dsimp [B]
          omega
        · rw [e, map_add]
          apply eBound (eAdd (eRef (hm j hj i)) (eRef (hm t ht i)))
          dsimp [B]
          omega
        · rw [e, projectProduct b]
          let u (a c : Fin d) := C (b.coord i (b a * b c)) *
            (project (b.coord a) (l j) * project (b.coord c) (l t))
          have hterm (a c : Fin d) : Emit T 3 (u a c) :=
            eMul (eConst T _) (eMul (eRef (hm j hj a)) (eRef (hm t ht c)))
          have hsum := eSum d (1 + d * (3 + 1)) T (fun a => ∑ c, u a c)
            (fun a => eSum d 3 T (u a) (hterm a))
          apply eBound hsum
          dsimp [B]
          omega
      obtain ⟨W, hW, hTW, hrow⟩ := batch hT (T := T) (fun _ hx => hx)
        (fun i => project (b.coord i) (l k)) row
      refine ⟨W, ?_, ?_⟩
      · simpa only [Nat.succ_mul, M] using hW
      · intro j hj i
        by_cases e : j = k
        · subst j
          exact hrow i
        · exact hTW (hm j (by omega) i)
  obtain ⟨T, hT, hm⟩ := sim s le_rfl
  obtain ⟨i, hi⟩ : ∃ i : Fin d, b.coord i (1 : L) ≠ 0 := by
    by_contra! h
    have h1 := b.sum_repr (1 : L)
    change (∑ j, b.coord j (1 : L) • b j) = (1 : L) at h1
    simp [h] at h1
  let a := b.coord i (1 : L)
  have hreg : project (b.coord i) (MvPolynomial.map (algebraMap K L) p) ∈ T := by
    rw [← heq]
    exact hm out hout i
  have hrec : C (a⁻¹) * project (b.coord i) (MvPolynomial.map (algebraMap K L) p) = p := by
    have hscale : project (b.coord i) (MvPolynomial.map (algebraMap K L) p) = C a * p := by
      simpa only [map_one, one_mul, a] using projectPure (b.coord i) (1 : L) p
    rw [hscale, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hi, map_one, one_mul]
  have hfinal := eMul (eConst T (a⁻¹)) (eRef hreg) hT (fun _ hx => hx)
  simpa only [hrec] using readPool hfinal (Set.mem_insert _ _)

end FiniteScalarDescent
```
