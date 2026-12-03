```lean
noncomputable section

section
variable {F E V I : Type} [Field F] [Field E] [Algebra F E] [Fintype I]

def polyCoord (b : Module.Basis I F E) (i : I) (p : MvPolynomial V E) :
    MvPolynomial V F := ∑ m ∈ p.support, monomial m (b.coord i (p.coeff m))

theorem coeff_polyCoord (b : Module.Basis I F E) (i : I) (p : MvPolynomial V E)
    (m : V →₀ ℕ) : (polyCoord b i p).coeff m = b.coord i (p.coeff m) := by
  classical
  by_cases hm : m ∈ p.support
  · simp [polyCoord, coeff_monomial, hm]
  · have h0 : p.coeff m = 0 := by simpa only [mem_support_iff, not_not] using hm
    simp [polyCoord, coeff_monomial, hm, h0]

def assembleCoords (b : Module.Basis I F E) (u : I → MvPolynomial V F) :
    MvPolynomial V E := ∑ i, C (b i) * map (algebraMap F E) (u i)

theorem assemble_polyCoord (b : Module.Basis I F E) (p : MvPolynomial V E) :
    assembleCoords b (fun i => polyCoord b i p) = p := by
  classical
  apply MvPolynomial.ext
  intro m
  simpa [assembleCoords, coeff_sum, coeff_C_mul, coeff_map, coeff_polyCoord,
    Module.Basis.coord_apply, Algebra.smul_def, mul_comm] using b.sum_repr (p.coeff m)

theorem polyCoord_sum (b : Module.Basis I F E) (i : I) {J : Type} (t : Finset J)
    (p : J → MvPolynomial V E) :
    polyCoord b i (∑ j ∈ t, p j) = ∑ j ∈ t, polyCoord b i (p j) := by
  apply MvPolynomial.ext
  intro m
  simp [coeff_polyCoord]

theorem polyCoord_add (b : Module.Basis I F E) (i : I) (p q : MvPolynomial V E) :
    polyCoord b i (p + q) = polyCoord b i p + polyCoord b i q := by
  ext m
  simp [coeff_polyCoord]

theorem polyCoord_C_mul_map (b : Module.Basis I F E) (i : I) (z : E)
    (p : MvPolynomial V F) :
    polyCoord b i (C z * map (algebraMap F E) p) = C (b.coord i z) * p := by
  apply MvPolynomial.ext
  intro m
  have h : z * algebraMap F E (p.coeff m) = p.coeff m • z := by
    rw [Algebra.smul_def, mul_comm]
  rw [coeff_polyCoord, coeff_C_mul, coeff_map, h, map_smul, smul_eq_mul, coeff_C_mul, mul_comm]

theorem polyCoord_X (b : Module.Basis I F E) (i : I) (v : V) :
    polyCoord b i (X v) = C (b.coord i 1) * X v := by
  simpa using polyCoord_C_mul_map b i 1 (X v : MvPolynomial V F)

theorem polyCoord_C (b : Module.Basis I F E) (i : I) (z : E) :
    polyCoord b i (C z : MvPolynomial V E) = C (b.coord i z) := by
  simpa using polyCoord_C_mul_map b i z (1 : MvPolynomial V F)

theorem polyCoord_mul (b : Module.Basis I F E) (i : I) (p q : MvPolynomial V E) :
    polyCoord b i (p*q) = ∑ j, ∑ k, C (b.coord i (b j * b k)) *
      (polyCoord b j p * polyCoord b k q) := by
  let u := fun j => polyCoord b j p
  let v := fun k => polyCoord b k q
  have h : p*q = ∑ j, ∑ k, C (b j * b k) * map (algebraMap F E) (u j * v k) := by
    calc
      _ = assembleCoords b u * assembleCoords b v := by simp [u, v, assemble_polyCoord]
      _ = _ := by
        unfold assembleCoords
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        simp only [map_mul]
        ring
  rw [h]
  simp only [u, v, polyCoord_sum, polyCoord_C_mul_map]

theorem totalDegree_polyCoord_le (b : Module.Basis I F E) (i : I) (p : MvPolynomial V E) :
    (polyCoord b i p).totalDegree ≤ p.totalDegree := by
  apply totalDegree_le_of_support_subset
  intro m hm
  rw [mem_support_iff, coeff_polyCoord] at hm
  rw [mem_support_iff]
  exact fun h => hm (by rw [h, map_zero])
end

section
variable {R V : Type} [CommSemiring R]

inductive Ready (S : Set (MvPolynomial V R)) : MvPolynomial V R → Prop
  | var (v : V) : Ready S (X v)
  | con (c : R) : Ready S (C c)
  | plus {p q} : p ∈ S → q ∈ S → Ready S (p + q)
  | times {p q} : p ∈ S → q ∈ S → Ready S (p * q)

theorem Ready.enlarge {S T : Set (MvPolynomial V R)} (h : S ⊆ T)
    {p} (hp : Ready S p) : Ready T p := by
  cases hp with
  | var v => exact .var v
  | con c => exact .con c
  | plus hp hq => exact .plus (h hp) (h hq)
  | times hp hq => exact .times (h hp) (h hq)

structure GateBank (V R : Type) [CommSemiring R] where
  size : ℕ
  line : ℕ → MvPolynomial V R
  legal : ∀ k < size, Ready {p | ∃ j < k, line j = p} (line k)

namespace GateBank

def seen (b : GateBank V R) : Set (MvPolynomial V R) :=
  {p | ∃ j < b.size, b.line j = p}

def empty : GateBank V R := ⟨0, fun _ => 0, by simp⟩

def push (b : GateBank V R) (p : MvPolynomial V R) (h : Ready b.seen p) : GateBank V R where
  size := b.size + 1
  line := fun j => if j < b.size then b.line j else p
  legal := by
    intro k hk
    by_cases hlt : k < b.size
    · rw [if_pos hlt]
      apply (b.legal k hlt).enlarge
      rintro q ⟨j, hj, he⟩
      exact ⟨j, hj, by simpa [hj.trans hlt] using he⟩
    · have heq : k = b.size := by omega
      subst k
      simp only [lt_irrefl, if_false]
      apply h.enlarge
      rintro q ⟨j, hj, he⟩
      exact ⟨j, hj, by simpa [hj] using he⟩

def Grow (b : GateBank V R) (fuel : ℕ) (Q : GateBank V R → Prop) : Prop :=
  ∃ c : GateBank V R, c.size ≤ b.size + fuel ∧ b.seen ⊆ c.seen ∧ Q c

theorem grow_one (b : GateBank V R) {p : MvPolynomial V R} (h : Ready b.seen p) :
    b.Grow 1 (fun c => p ∈ c.seen) := by
  refine ⟨b.push p h, le_rfl, ?_, b.size, Nat.lt_succ_self _, ?_⟩
  · rintro q ⟨j, hj, he⟩
    exact ⟨j, Nat.lt_succ_of_lt hj, by simpa [push, hj] using he⟩
  · simp [push]

theorem grow_weaken {b : GateBank V R} {n m : ℕ} {P Q : GateBank V R → Prop}
    (h : b.Grow n P) (hle : n ≤ m) (hi : ∀ c, P c → Q c) : b.Grow m Q := by
  obtain ⟨c, hc, hs, hp⟩ := h
  exact ⟨c, by omega, hs, hi c hp⟩

theorem grow_bind {b : GateBank V R} {n m : ℕ} {P Q : GateBank V R → Prop}
    (h : b.Grow n P) (next : ∀ c, b.seen ⊆ c.seen → P c → c.Grow m Q) :
    b.Grow (n+m) Q := by
  obtain ⟨c, hc, hs, hp⟩ := h
  obtain ⟨d, hd, ht, hq⟩ := next c hs hp
  exact ⟨d, by omega, hs.trans ht, hq⟩

theorem grow_all {J : Type} (b : GateBank V R) (t : Finset J) (p : J → MvPolynomial V R)
    (n : ℕ) (h : ∀ j ∈ t, ∀ c : GateBank V R, b.seen ⊆ c.seen →
      c.Grow n (fun d => p j ∈ d.seen)) :
    b.Grow (t.card * n) (fun d => ∀ j ∈ t, p j ∈ d.seen) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨b, by simp, fun _ hx => hx, by simp⟩
  | @insert j t hj ih =>
    obtain ⟨c, hc, hbc, ht⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    obtain ⟨d, hd, hcd, hp⟩ := h j (Finset.mem_insert_self ..) c hbc
    refine ⟨d, ?_, hbc.trans hcd, ?_⟩
    · rw [Finset.card_insert_of_notMem hj, Nat.add_mul]
      omega
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hp
      · exact hcd (ht i hi)

theorem grow_sum {J : Type} (b : GateBank V R) (t : Finset J) (p : J → MvPolynomial V R)
    (n : ℕ) (h : ∀ j ∈ t, ∀ c : GateBank V R, b.seen ⊆ c.seen →
      c.Grow n (fun d => p j ∈ d.seen)) :
    b.Grow (1 + t.card * (n+1)) (fun d => (∑ i ∈ t, p i) ∈ d.seen) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using b.grow_one (.con 0)
  | @insert j t hj ih =>
    obtain ⟨c, hc, hbc, ht⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    obtain ⟨d, hd, hcd, hp⟩ := h j (Finset.mem_insert_self ..) c hbc
    obtain ⟨e, he, hde, hsum⟩ := d.grow_one (.plus hp (hcd ht))
    refine ⟨e, ?_, hbc.trans (hcd.trans hde), ?_⟩
    · rw [Finset.card_insert_of_notMem hj, Nat.add_mul]
      omega
    · simpa [Finset.sum_insert hj] using hsum

theorem computes_seen (b : GateBank V R) {p : MvPolynomial V R} {s : ℕ}
    (hs : b.size ≤ s) (hp : p ∈ b.seen) : Computes p s := by
  obtain ⟨i, hi, he⟩ := hp
  let l := fun j => if j < b.size then b.line j else C (0 : R)
  refine ⟨l, ?_, i, hi.trans_le hs, by simpa [l, hi] using he⟩
  intro k hk
  by_cases h : k < b.size
  · change (∃ v, l k = X v) ∨ _
    simp only [l, if_pos h]
    have hready := b.legal k h
    generalize hval : b.line k = q at hready ⊢
    cases hready with
    | var v => exact Or.inl ⟨v, rfl⟩
    | con c => exact Or.inr (Or.inl ⟨c, rfl⟩)
    | plus ha hb =>
      obtain ⟨i, hi, rfl⟩ := ha
      obtain ⟨j, hj', rfl⟩ := hb
      exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj', by simp [hi.trans h, hj'.trans h]⟩))
    | times ha hb =>
      obtain ⟨i, hi, rfl⟩ := ha
      obtain ⟨j, hj', rfl⟩ := hb
      exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj', by simp [hi.trans h, hj'.trans h]⟩))
  · exact Or.inr (Or.inl ⟨0, by simp [l, h]⟩)

theorem grow_simulation {A W I : Type} [CommSemiring A]
    (out : I → MvPolynomial W A → MvPolynomial V R) (B : ℕ)
    (step : ∀ (c : GateBank V R) (S : Set (MvPolynomial W A)),
      (∀ p ∈ S, ∀ i, out i p ∈ c.seen) → ∀ p, Ready S p →
        c.Grow B (fun d => ∀ i, out i p ∈ d.seen))
    (b : GateBank V R) {p : MvPolynomial W A} {s : ℕ} (hp : Computes p s) :
    b.Grow (s*B) (fun c => ∀ i, out i p ∈ c.seen) := by
  obtain ⟨l, hl, o, ho, rfl⟩ := hp
  have hr (j : ℕ) (hj : j < s) : Ready {p | ∃ i < j, l i = p} (l j) := by
    rcases hl j hj with ⟨v, hv⟩ | ⟨a, ha⟩ | ⟨k, hk, t, ht, h⟩ | ⟨k, hk, t, ht, h⟩
    · rw [hv]; exact .var _
    · rw [ha]; exact .con _
    · rw [h]; exact .plus ⟨k,hk,rfl⟩ ⟨t,ht,rfl⟩
    · rw [h]; exact .times ⟨k,hk,rfl⟩ ⟨t,ht,rfl⟩
  have aux (k : ℕ) : k ≤ s → b.Grow (k*B) (fun c => ∀ j < k, ∀ i, out i (l j) ∈ c.seen) := by
    induction k with
    | zero => exact fun _ => ⟨b, by simp, fun _ h => h, by simp⟩
    | succ k ih =>
      intro hk
      rw [Nat.succ_mul]
      apply grow_bind (ih (by omega))
      intro c _ hc
      obtain ⟨d, hd, hcd, hnew⟩ := step c _ (by rintro _ ⟨j,hj,rfl⟩; exact hc j hj) _ (hr k hk)
      refine ⟨d, hd, hcd, ?_⟩
      intro j hj i
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
      · exact hcd (hc j h i)
      · exact hnew i
  exact grow_weaken (aux s le_rfl) le_rfl (fun c hc => hc o ho)
end GateBank
end

section
variable {F E V I : Type} [Field F] [Field E] [Algebra F E] [Fintype I]

theorem coord_step (b : Module.Basis I F E) (c : GateBank V F) (S : Set (MvPolynomial V E))
    (hS : ∀ p ∈ S, ∀ i, polyCoord b i p ∈ c.seen) (p : MvPolynomial V E) (hp : Ready S p) :
    c.Grow (7*(Fintype.card I+1)^3) (fun a => ∀ i, polyCoord b i p ∈ a.seen) := by
  classical
  let d := Fintype.card I
  have par (n : ℕ) (h : ∀ i, ∀ a : GateBank V F, c.seen ⊆ a.seen →
      a.Grow n (fun a' => polyCoord b i p ∈ a'.seen)) :
      c.Grow (d*n) (fun a => ∀ i, polyCoord b i p ∈ a.seen) := by
    simpa [d] using c.grow_all Finset.univ (fun i => polyCoord b i p) n (fun i _ => h i)
  cases hp with
  | var x =>
    apply GateBank.grow_weaken (par 3 ?_) (by dsimp [d]; ring_nf; omega) (fun _ h => h)
    intro i a _
    rw [polyCoord_X]
    exact GateBank.grow_bind (a.grow_one (.con _)) (fun a' _ hC =>
      GateBank.grow_bind (a'.grow_one (.var x)) (fun a'' hh hX =>
        a''.grow_one (.times (hh hC) hX)))
  | con z =>
    apply GateBank.grow_weaken (par 1 ?_) (by dsimp [d]; ring_nf; omega) (fun _ h => h)
    intro i a _
    rw [polyCoord_C]
    exact a.grow_one (.con _)
  | plus hp hq =>
    apply GateBank.grow_weaken (par 1 ?_) (by dsimp [d]; ring_nf; omega) (fun _ h => h)
    intro i a hca
    rw [polyCoord_add]
    exact a.grow_one (.plus (hca (hS _ hp i)) (hca (hS _ hq i)))
  | times hp hq =>
    apply GateBank.grow_weaken (par (1+d*((1+d*(3+1))+1)) ?_)
      (by dsimp [d]; ring_nf; omega) (fun _ h => h)
    intro i a hca
    rw [polyCoord_mul]
    apply a.grow_sum Finset.univ _ (1+d*(3+1))
    intro j _ a' haa'
    apply a'.grow_sum Finset.univ _ 3
    intro k _ a'' ha'a''
    have inc := hca.trans (haa'.trans ha'a'')
    exact GateBank.grow_bind (a''.grow_one (.con _)) (fun t _ hC =>
      GateBank.grow_bind (t.grow_one (.times (by exact ‹a''.seen ⊆ t.seen› (inc (hS _ hp j)))
        (by exact ‹a''.seen ⊆ t.seen› (inc (hS _ hq k))))) (fun w htw hprod =>
          w.grow_one (.times (htw hC) hprod)))

theorem computes_allCoords (b : Module.Basis I F E) {p : MvPolynomial V E} {s : ℕ}
    (hp : Computes p s) : ∃ c : GateBank V F, c.size ≤ s*(7*(Fintype.card I+1)^3) ∧
      ∀ i, polyCoord b i p ∈ c.seen := by
  obtain ⟨c, hc, _, hall⟩ := GateBank.grow_simulation (polyCoord b) _ (coord_step b)
    GateBank.empty hp
  exact ⟨c, hc, hall⟩

end
end
```
