```lean
def lbScan {A : Type} [CommRing A] :
    (n : ℕ) → (Fin n → A) → (Fin n → A) → A × A
  | 0, _, _ => (1, 0)
  | n + 1, b, y =>
    let t := lbScan n (fun i => b i.succ) (fun i => y i.succ)
    (t.1 * (1 - b 0), t.2 * (1 - b 0) + t.1 * y 0 * b 0)

def lbBit {A : Type} [CommRing A] (e : Bool) : A := if e then 1 else 0

theorem lbScan_fst {A : Type} [CommRing A] (n : ℕ) (e : Fin n → Bool)
    (y : Fin n → A) :
    (lbScan n (fun i => lbBit (e i)) y).1 =
      if (∀ i, e i = false) then 1 else 0 := by
  classical
  induction n with
  | zero => simp [lbScan]
  | succ n ih =>
    simp only [lbScan, ih, Fin.forall_fin_succ]
    cases h : e 0 <;> simp [lbBit, h]

def lbDot {A : Type} [CommRing A] {n : ℕ} (e : Fin n → Bool) (x : Fin n → A) : A :=
  ∑ i, lbBit (e i) * x i

theorem lbScan_sum {A : Type} [CommRing A] (n d : ℕ) (x y : Fin n → A) :
    (∑ e : Fin n → Bool, (lbDot e x)^d *
      (lbScan n (fun i => lbBit (e i)) y).2) = ∑ i, (x i)^d * y i := by
  classical
  induction n with
  | zero => simp [lbScan]
  | succ n ih =>
    let T := fun (e : Fin (n+1) → Bool) =>
      (lbDot e x)^d * (lbScan (n+1) (fun i => lbBit (e i)) y).2
    change (∑ e, T e) = _
    let c : Bool × (Fin n → Bool) ≃ (Fin (n+1) → Bool) :=
      Fin.consEquiv (fun _ : Fin (n+1) => Bool)
    rw [← c.sum_comp T, Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_succ]
    have hf (e : Fin n → Bool) :
        T (c (false, e)) = (lbDot e (fun i => x i.succ))^d *
          (lbScan n (fun i => lbBit (e i)) (fun i => y i.succ)).2 := by
      simp [T, c, lbDot, Fin.sum_univ_succ, lbScan, lbBit]
    have ht (e : Fin n → Bool) :
        T (c (true, e)) = if (∀ i, e i = false) then (x 0)^d * y 0 else 0 := by
      simp only [T, c, lbDot, Fin.sum_univ_succ, lbScan, Fin.consEquiv_apply,
        Fin.cons_zero, Fin.cons_succ]
      rw [lbScan_fst]
      by_cases he : ∀ i, e i = false <;> simp [he, lbBit]
    have hall (e : Fin n → Bool) :
        (∀ i, e i = false) ↔ e = fun _ => false :=
      ⟨fun h => funext h, fun h i => congrFun h i⟩
    simp_rw [ht, hf, hall]
    simp [ih]

def lbGate {R V : Type} [CommSemiring R] (avail : MvPolynomial V R → Prop)
    (z : MvPolynomial V R) : Prop :=
  (∃ v, z = X v) ∨ (∃ c, z = C c) ∨
  (∃ a b, avail a ∧ avail b ∧ z = a + b) ∨
  (∃ a b, avail a ∧ avail b ∧ z = a * b)

theorem lbGate_mono {R V : Type} [CommSemiring R] {S T : MvPolynomial V R → Prop}
    (h : ∀ p, S p → T p) {z} (hz : lbGate S z) : lbGate T z := by
  rcases hz with hX | hC | ⟨a,b,ha,hb,he⟩ | ⟨a,b,ha,hb,he⟩
  · exact Or.inl hX
  · exact Or.inr (Or.inl hC)
  · exact Or.inr (Or.inr (Or.inl ⟨a,b,h _ ha,h _ hb,he⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a,b,h _ ha,h _ hb,he⟩))

def lbIdx {A : Type} (l : ℕ → A) (s : ℕ) (p : A) : Prop := ∃ i < s, l i = p

def lbPool {R V : Type} [CommSemiring R] (S : List (MvPolynomial V R)) (s : ℕ) : Prop :=
  ∃ l : ℕ → MvPolynomial V R, (∀ k < s, lbGate (lbIdx l k) (l k)) ∧
    ∀ p ∈ S, lbIdx l s p

theorem lbPool_nil {R V : Type} [CommSemiring R] :
    lbPool ([] : List (MvPolynomial V R)) 0 := by
  exact ⟨fun _ => 0, by simp, by simp⟩

theorem lbPool_keep {R V : Type} [CommSemiring R] {S T : List (MvPolynomial V R)} {s}
    (h : lbPool S s) (hT : ∀ p ∈ T, p ∈ S) : lbPool T s := by
  obtain ⟨l,hl,hm⟩ := h
  exact ⟨l,hl,fun p hp => hm p (hT p hp)⟩

theorem lbPool_push {R V : Type} [CommSemiring R] {S : List (MvPolynomial V R)} {s z}
    (h : lbPool S s) (hg : lbGate (fun p => p ∈ S) z) : lbPool (z :: S) (s+1) := by
  obtain ⟨l,hl,hm⟩ := h
  let L := fun i => if i = s then z else l i
  have liftIdx {k p} (hk : k ≤ s) (hp : lbIdx l k p) : lbIdx L k p := by
    obtain ⟨i,hi,he⟩ := hp
    exact ⟨i,hi,by simpa [L, show i ≠ s by omega] using he⟩
  refine ⟨L, ?_, ?_⟩
  · intro k hk
    by_cases hks : k = s
    · subst k
      simpa only [L, if_pos rfl] using
        lbGate_mono (T := lbIdx L s) (fun p hp => liftIdx (le_refl s) (hm p hp)) hg
    · have hlt : k < s := by omega
      change lbGate (lbIdx L k) (if k = s then z else l k)
      rw [if_neg hks]
      exact lbGate_mono (fun _ => liftIdx hlt.le) (hl k hlt)
  · intro p hp
    rcases List.mem_cons.mp hp with he | ho
    · exact ⟨s,by omega,by simp [L, he]⟩
    · obtain ⟨i,hi,he⟩ := liftIdx (le_refl s) (hm p ho)
      exact ⟨i,by omega,he⟩

theorem lbPool_out {R V : Type} [CommSemiring R] {S : List (MvPolynomial V R)} {s p}
    (h : lbPool S s) (hp : p ∈ S) : Computes p s := by
  obtain ⟨l, hl, hm⟩ := h
  refine ⟨l, ?_, hm p hp⟩
  intro k hk
  rcases hl k hk with hX | hC |
    ⟨a,b,⟨i,hi,hai⟩,⟨j,hj,hbj⟩,he⟩ | ⟨a,b,⟨i,hi,hai⟩,⟨j,hj,hbj⟩,he⟩
  · exact Or.inl hX
  · exact Or.inr (Or.inl hC)
  · exact Or.inr (Or.inr (Or.inl ⟨i,hi,j,hj,by simpa [hai,hbj] using he⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i,hi,j,hj,by simpa [hai,hbj] using he⟩))

#check Submodule.finrank_map_le
#check Submodule.equivMapOfInjective
#check Submodule.finiteDimensional_map
#check Submodule.finrank_mono
#check MvPolynomial.totalDegree_sum
#check MvPolynomial.totalDegree_mul
#check MvPolynomial.totalDegree_pow
#check MvPolynomial.totalDegree_sub
```
