```lean
-- Eliminate witnesses directly on a gate DAG. Addition may overlap arbitrarily;
-- multiplication may be disjoint in the witnesses, or may square a shared gate.
-- There is no bound on witness exponents or on the number of squarings.
private def scopeTrace {A : Type*} [Add A] :
    (r : ℕ) → (Fin r → Bool) → ((Fin r → Bool) → A) → A
  | 0, _, f => f Fin.elim0
  | r + 1, t, f =>
    if t 0 then
      scopeTrace r (fun i => t i.succ) (fun e => f (Fin.cons false e)) +
      scopeTrace r (fun i => t i.succ) (fun e => f (Fin.cons true e))
    else scopeTrace r (fun i => t i.succ) (fun e => f (Fin.cons false e))

def WitnessLocal {A : Type*} {r : ℕ} (t : Fin r → Bool)
    (f : (Fin r → Bool) → A) : Prop :=
  ∀ u v, (∀ i, t i = true → u i = v i) → f u = f v

private theorem wl_tail {A : Type*} {r : ℕ} {t : Fin (r+1) → Bool}
    {f : (Fin (r+1) → Bool) → A} (hf : WitnessLocal t f) (b : Bool) :
    WitnessLocal (fun i : Fin r => t i.succ) (fun e => f (Fin.cons b e)) := by
  intro u v huv
  apply hf
  intro i
  refine Fin.cases ?_ ?_ i
  · simp
  · intro j hj
    simpa using huv j hj

private theorem wl_skip {A : Type*} {r : ℕ} {t : Fin (r+1) → Bool}
    {f : (Fin (r+1) → Bool) → A} (hf : WitnessLocal t f) (h : t 0 = false) :
    (fun e : Fin r → Bool => f (Fin.cons true e)) =
      (fun e => f (Fin.cons false e)) := by
  funext e
  apply hf
  intro i
  refine Fin.cases ?_ ?_ i
  · simp [h]
  · intro j
    simp

private theorem st_full {A : Type*} [AddCommMonoid A]
    (r : ℕ) (f : (Fin r → Bool) → A) :
    scopeTrace r (fun _ => true) f = ∑ e, f e := by
  classical
  induction r with
  | zero => simp [scopeTrace, Fintype.sum_unique, Subsingleton.elim (default : Fin 0 → Bool) Fin.elim0]
  | succ r ih =>
    let E : Bool × (Fin r → Bool) ≃ (Fin (r+1) → Bool) :=
      { toFun := fun q => Fin.cons q.1 q.2
        invFun := fun e => (e 0, fun i => e i.succ)
        left_inv := by rintro ⟨b, e⟩; simp
        right_inv := by
          intro e
          funext i
          refine Fin.cases ?_ ?_ i <;> simp }
    have he : (∑ p : Bool × (Fin r → Bool), f (Fin.cons p.1 p.2)) = ∑ e, f e := by
      apply Fintype.sum_equiv E
      intro p
      rfl
    have hu : (Finset.univ : Finset Bool) = {false, true} := by decide
    rw [← he, Fintype.sum_prod_type]
    simp [scopeTrace, ih, hu]

private theorem st_const {A : Type*} [Add A] (r : ℕ) (a : A) :
    scopeTrace r (fun _ => false) (fun _ => a) = a := by
  induction r with
  | zero => rfl
  | succ r ih => simpa [scopeTrace] using ih

private theorem st_C {F V : Type} [CommRing F] (r : ℕ) (t : Fin r → Bool)
    (c : (Fin r → Bool) → F) :
    scopeTrace r t (fun e => (C (c e) : MvPolynomial V F)) =
      C (scopeTrace r t c) := by
  induction r with
  | zero => rfl
  | succ r ih => cases h : t 0 <;> simp [scopeTrace, h, ih, map_add]

private theorem st_add {A : Type*} [AddCommMonoid A] (r : ℕ) (t : Fin r → Bool)
    (f g : (Fin r → Bool) → A) :
    scopeTrace r t (fun e => f e + g e) = scopeTrace r t f + scopeTrace r t g := by
  induction r with
  | zero => rfl
  | succ r ih => cases h : t 0 <;> simp [scopeTrace, h, ih] <;> abel

private theorem st_square {A : Type*} [CommRing A] [CharP A 2] (r : ℕ)
    (t : Fin r → Bool) (f : (Fin r → Bool) → A) :
    scopeTrace r t (fun e => f e * f e) = scopeTrace r t f * scopeTrace r t f := by
  have sq (x y : A) : (x+y)*(x+y) = x*x+y*y := by
    calc
      _ = (x*y+x*y)+(x*x+y*y) := by ring
      _ = _ := by rw [CharTwo.add_self_eq_zero, zero_add]
  induction r with
  | zero => rfl
  | succ r ih => cases h : t 0 <;> simp [scopeTrace, h, ih, sq]

private theorem st_disjoint {A : Type*} [CommRing A] (r : ℕ) (s t : Fin r → Bool)
    (f g : (Fin r → Bool) → A) (hf : WitnessLocal s f) (hg : WitnessLocal t g)
    (hd : ∀ i, s i = true → t i ≠ true) :
    scopeTrace r (fun i => s i || t i) (fun e => f e * g e) =
      scopeTrace r s f * scopeTrace r t g := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have step (b : Bool) :
        scopeTrace r (fun i : Fin r => s i.succ || t i.succ)
            (fun e => f (Fin.cons b e) * g (Fin.cons b e)) =
          scopeTrace r (fun i : Fin r => s i.succ) (fun e => f (Fin.cons b e)) *
          scopeTrace r (fun i : Fin r => t i.succ) (fun e => g (Fin.cons b e)) :=
      ih _ _ _ _ (wl_tail hf b) (wl_tail hg b) (fun i => hd i.succ)
    cases hs : s 0 <;> cases ht : t 0
    · simp [scopeTrace, hs, ht, step]
    · simp [scopeTrace, hs, ht, step, wl_skip hf hs, mul_add]
    · simp [scopeTrace, hs, ht, step, wl_skip hg ht, add_mul]
    · exact (hd 0 hs ht).elim

private theorem st_unused {A : Type*} [CommRing A] [CharP A 2] (r : ℕ)
    (s t : Fin r → Bool) (f : (Fin r → Bool) → A) (hf : WitnessLocal s f)
    (i : Fin r) (ht : t i = true) (hs : s i = false) : scopeTrace r t f = 0 := by
  induction r with
  | zero => exact Fin.elim0 i
  | succ r ih =>
    revert ht hs
    refine Fin.cases ?_ ?_ i
    · intro ht hs
      rw [scopeTrace, if_pos ht, wl_skip hf hs, CharTwo.add_self_eq_zero]
    · intro j ht hs
      have hh (b : Bool) :=
        ih (fun i : Fin r => s i.succ) (fun i : Fin r => t i.succ)
          (fun e => f (Fin.cons b e)) (wl_tail hf b) j ht hs
      cases h : t 0 <;> simp [scopeTrace, h, hh]

private theorem st_extend {A : Type*} [CommRing A] [CharP A 2] (r : ℕ)
    (s t : Fin r → Bool) (f : (Fin r → Bool) → A) (hf : WitnessLocal s f)
    (hsub : ∀ i, s i = true → t i = true) :
    scopeTrace r t f = if s = t then scopeTrace r s f else 0 := by
  classical
  by_cases h : s = t
  · simp [h]
  rw [if_neg h]
  have hex : ∃ i, t i = true ∧ s i = false := by
    by_contra hn
    apply h
    funext j
    cases hs : s j <;> cases ht : t j
    · rfl
    · exact (hn ⟨j, ht, hs⟩).elim
    · have hbad := hsub j hs
      simp [ht] at hbad
    · rfl
  obtain ⟨i, ht, hs⟩ := hex
  exact st_unused r s t f hf i ht hs

-- g k e is the ordinary polynomial at gate k after plugging in assignment e.
-- Scalar gates may even depend arbitrarily on e: their local traces are scalars.
theorem computes_boolean_sum_of_scoped_gates {F V : Type} [Field F] [CharP F 2]
    (r s out : ℕ) (hout : out < s) (mask : ℕ → Fin r → Bool)
    (g : ℕ → (Fin r → Bool) → MvPolynomial V F)
    (hloc : ∀ k < s, WitnessLocal (mask k) (g k))
    (hstep : ∀ k < s,
      (∃ v : V, mask k = (fun _ => false) ∧ g k = (fun _ => X v)) ∨
      (∃ c : (Fin r → Bool) → F, g k = (fun e => C (c e))) ∨
      (∃ i < k, ∃ j < k, (∀ u, mask i u = true → mask k u = true) ∧
        (∀ u, mask j u = true → mask k u = true) ∧ g k = (fun e => g i e + g j e)) ∨
      (∃ i < k, mask k = mask i ∧ g k = (fun e => g i e * g i e)) ∨
      (∃ i < k, ∃ j < k, (∀ u, mask i u = true → mask j u ≠ true) ∧
        mask k = (fun u => mask i u || mask j u) ∧ g k = (fun e => g i e * g j e))) :
    Computes (∑ e, g out e) (s+1) := by
  classical
  let L : ℕ → MvPolynomial V F := fun
    | 0 => 0
    | k+1 => scopeTrace r (mask k) (g k)
  let get (i : ℕ) (t : Fin r → Bool) := if mask i = t then i+1 else 0
  have ltget {i k : ℕ} (hi : i < k) (t : Fin r → Bool) : get i t < k+1 := by
    dsimp only [get]
    split <;> omega
  have hget {i : ℕ} (hi : i < s) (t : Fin r → Bool)
      (hs : ∀ u, mask i u = true → t u = true) :
      L (get i t) = scopeTrace r t (g i) := by
    rw [st_extend r (mask i) t (g i) (hloc i hi) hs]
    by_cases h : mask i = t <;> simp [get, h, L]
  refine ⟨L, ?_, get out (fun _ => true), ltget hout _, ?_⟩
  · intro n hn
    cases n with
    | zero => exact Or.inr (Or.inl ⟨0, by simp [L]⟩)
    | succ k =>
      have hk : k < s := by omega
      rcases hstep k hk with ⟨v, hm, hv⟩ | ⟨c, hc⟩ |
        ⟨i, hi, j, hj, his, hjs, ha⟩ | ⟨i, hi, hm, hsq⟩ | ⟨i, hi, j, hj, hd, hm, hp⟩
      · exact Or.inl ⟨v, by simp [L, hm, hv, st_const]⟩
      · exact Or.inr (Or.inl ⟨scopeTrace r (mask k) c, by simp [L, hc, st_C]⟩)
      · refine Or.inr (Or.inr (Or.inl ⟨get i (mask k), ltget hi _, get j (mask k),
          ltget hj _, ?_⟩))
        change scopeTrace r (mask k) (g k) = L (get i (mask k)) + L (get j (mask k))
        rw [hget (hi.trans hk) _ his, hget (hj.trans hk) _ hjs, ha, st_add]
      · refine Or.inr (Or.inr (Or.inr ⟨i+1, by omega, i+1, by omega, ?_⟩))
        change scopeTrace r (mask k) (g k) = scopeTrace r (mask i) (g i) * _
        rw [hm, hsq, st_square]
        rfl
      · refine Or.inr (Or.inr (Or.inr ⟨i+1, by omega, j+1, by omega, ?_⟩))
        change scopeTrace r (mask k) (g k) =
          scopeTrace r (mask i) (g i) * scopeTrace r (mask j) (g j)
        rw [hm, hp]
        exact st_disjoint r _ _ _ _ (hloc i (hi.trans hk)) (hloc j (hj.trans hk)) hd
  · rw [hget hout _ (fun _ _ => rfl), st_full]
```
