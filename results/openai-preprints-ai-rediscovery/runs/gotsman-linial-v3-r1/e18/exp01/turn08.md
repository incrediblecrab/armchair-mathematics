```lean
def cgDepends {n : ℕ} (S : Finset (Fin n)) (f : Cube n → ℝ) : Prop :=
  ∀ x y, (∀ j ∈ S, x j = y j) → f x = f y

noncomputable def cgOsc {n : ℕ} (i : Fin n) (f : Cube n → ℝ) (x : Cube n) : ℝ :=
  f (Function.update x i true) - f (Function.update x i false)

noncomputable def cgCount {n : ℕ} (f : Cube n → ℝ) : ℕ := by
  classical
  exact ∑ x : Cube n, if f x ≠ 0 then 1 else 0

def cgReduced {n : ℕ} (i : Fin n) (S : Finset (Fin n)) : Finset (Fin n) :=
  if i ∈ S then S.erase i else ∅

theorem cgOscDepends {n k : ℕ} (i : Fin n) (f : Cube n → ℝ)
    (S : Finset (Fin n)) (hs : S.card ≤ k+1) (hf : cgDepends S f) :
    (cgReduced i S).card ≤ k ∧ cgDepends (cgReduced i S) (cgOsc i f) := by
  classical
  by_cases hi : i ∈ S
  · rw [cgReduced, if_pos hi]
    constructor
    · rw [Finset.card_erase_of_mem hi]
      omega
    · intro x y hxy
      have hh (b : Bool) : f (Function.update x i b) = f (Function.update y i b) := by
        apply hf
        intro j hj
        by_cases h : j = i
        · subst j
          simp
        · simpa only [Function.update_of_ne h] using hxy j (Finset.mem_erase.mpr ⟨h,hj⟩)
      simp only [cgOsc, hh true, hh false]
  · have hz (x : Cube n) : cgOsc i f x = 0 := by
      apply sub_eq_zero.mpr
      apply hf
      intro j hj
      have h : j ≠ i := fun e => hi (e ▸ hj)
      simp [Function.update_of_ne h]
    exact ⟨by simp [cgReduced, hi], fun x y _ => (hz x).trans (hz y).symm⟩

theorem cgUpdateSame {n : ℕ} (x : Cube n) (i : Fin n) :
    Function.update x i (x i) = x := by
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [Function.update_of_ne h]

theorem cgCountOsc {n : ℕ} (i : Fin n) (f : Cube n → ℝ) :
    cgCount (cgOsc i f) ≤ 2 * cgCount f := by
  classical
  let w (x : Cube n) : ℕ := if f x ≠ 0 then 1 else 0
  have back (x : Cube n) : flipAt i (flipAt i x) = x := by
    funext j
    by_cases h : j = i
    · subst j
      simp [flipAt]
    · simp [flipAt, h]
  let e : Cube n ≃ Cube n := ⟨flipAt i, flipAt i, back, back⟩
  have reindex : (∑ x : Cube n, w (flipAt i x)) = ∑ x : Cube n, w x := e.sum_comp w
  have pt (x : Cube n) : (if cgOsc i f x ≠ 0 then 1 else 0) ≤ w x + w (flipAt i x) := by
    by_cases h : cgOsc i f x = 0
    · simp [h]
    · have hor : f x ≠ 0 ∨ f (flipAt i x) ≠ 0 := by
        by_contra! hz
        have hv (b : Bool) : f (Function.update x i b) = 0 := by
          have exhaustive : ∀ a b : Bool, b = a ∨ b = !a := by decide
          rcases exhaustive (x i) b with hb | hb
          · rw [hb, cgUpdateSame]
            exact hz.1
          · rw [hb]
            exact hz.2
        exact h (sub_eq_zero.mpr ((hv true).trans (hv false).symm))
      rcases hor with hx | hx <;> dsimp only [w] <;> split_ifs <;> omega
  calc
    cgCount (cgOsc i f) ≤ ∑ x : Cube n, (w x + w (flipAt i x)) :=
      Finset.sum_le_sum fun x _ => pt x
    _ = 2 * cgCount f := by
      rw [Finset.sum_add_distrib, reindex]
      change (∑ x, w x) + (∑ x, w x) = 2 * ∑ x, w x
      omega

theorem cgConstantOrEdge {n : ℕ} (f : Cube n → ℝ) :
    (∀ x y, f x = f y) ∨ ∃ (i : Fin n) (z : Cube n), cgOsc i f z ≠ 0 := by
  classical
  by_cases he : ∃ (i : Fin n) (z : Cube n), cgOsc i f z ≠ 0
  · exact Or.inr he
  · left
    push_neg at he
    have hu (x : Cube n) (i : Fin n) (b : Bool) : f (Function.update x i b) = f x := by
      have hv : f (Function.update x i true) = f (Function.update x i false) :=
        sub_eq_zero.mp (he i x)
      have same (a c : Bool) : f (Function.update x i a) = f (Function.update x i c) := by
        cases a <;> cases c <;> first | rfl | exact hv | exact hv.symm
      exact (same b (x i)).trans (congrArg f (cgUpdateSame x i))
    intro x y
    let g (S : Finset (Fin n)) : Cube n := fun i => if i ∈ S then y i else x i
    have path (S : Finset (Fin n)) : f (g S) = f x := by
      induction S using Finset.induction_on with
      | empty => simp [g]
      | @insert i S hi ih =>
        have step : g (insert i S) = Function.update (g S) i (y i) := by
          funext j
          by_cases h : j = i
          · subst j
            simp [g]
          · simp [g, h]
        rw [step, hu, ih]
    simpa [g] using (path Finset.univ).symm

theorem cgConstFloor {n : ℕ} (k : ℕ) (f : Cube n → ℝ)
    (hc : ∀ x y, f x = f y) (hnz : ∃ x, f x ≠ 0) :
    2^n ≤ 2^k * cgCount f := by
  classical
  obtain ⟨z,hz⟩ := hnz
  have hn (x : Cube n) : f x ≠ 0 := by rwa [hc x z]
  have hcount : cgCount f = 2^n := by simp [cgCount, hn, Cube, Fintype.card_pi]
  have hk : 0 < (2 : ℕ)^k := pow_pos (by decide) k
  rw [hcount]
  calc
    2^n = 1 * 2^n := by simp
    _ ≤ 2^k * 2^n := Nat.mul_le_mul_right _ hk

theorem cgJuntaFloor {n : ℕ} {α : Type*} (U : Finset α) (k : ℕ)
    (f : Cube n → ℝ) (term : α → Cube n → ℝ) (S : α → Finset (Fin n))
    (ht : ∀ a ∈ U, (S a).card ≤ k ∧ cgDepends (S a) (term a))
    (hf : ∀ x, f x = ∑ a ∈ U, term a x) (hnz : ∃ x, f x ≠ 0) :
    2^n ≤ 2^k * cgCount f := by
  classical
  induction k generalizing f term S with
  | zero =>
    apply cgConstFloor 0 f _ hnz
    intro x y
    rw [hf x, hf y]
    apply Finset.sum_congr rfl
    intro a ha
    obtain ⟨hsize,hdep⟩ := ht a ha
    have he : S a = ∅ := Finset.card_eq_zero.mp (by omega)
    apply hdep
    intro j hj
    simp [he] at hj
  | succ k ih =>
    rcases cgConstantOrEdge f with hc | ⟨i,z,hz⟩
    · exact cgConstFloor _ f hc hnz
    · have ht' (a : α) (ha : a ∈ U) :=
        cgOscDepends i (term a) (S a) (ht a ha).1 (ht a ha).2
      have hf' (x : Cube n) : cgOsc i f x = ∑ a ∈ U, cgOsc i (term a) x := by
        simp only [cgOsc, hf, Finset.sum_sub_distrib]
      calc
        2^n ≤ 2^k * cgCount (cgOsc i f) :=
          ih (cgOsc i f) (fun a => cgOsc i (term a)) (fun a => cgReduced i (S a))
            ht' hf' ⟨z,hz⟩
        _ ≤ 2^k * (2 * cgCount f) := Nat.mul_le_mul_left _ (cgCountOsc i f)
        _ = 2^(k+1) * cgCount f := by rw [pow_succ, Nat.mul_assoc]

noncomputable def cgHits {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : Finset (Cube n) := by
  classical
  exact Finset.univ.filter fun x => polynomialValue p x ≠ 0

theorem cgPolynomialFloor {n k : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hp : p.totalDegree ≤ k) (hh : (cgHits p).Nonempty) :
    2^n ≤ 2^k * (cgHits p).card := by
  classical
  obtain ⟨z,hz⟩ := hh
  have hcount : (cgHits p).card = cgCount (polynomialValue p) := by
    simp only [cgHits, cgCount, Finset.card_filter]
  rw [hcount]
  let term (m : Fin n →₀ ℕ) (x : Cube n) :=
    p.coeff m * m.prod (fun j e => cubeCoord x j ^ e)
  apply cgJuntaFloor p.support k (polynomialValue p) term (fun m => m.support)
  · intro m hm
    constructor
    · calc
        m.support.card = ∑ _j ∈ m.support, (1 : ℕ) := by simp
        _ ≤ ∑ j ∈ m.support, m j := Finset.sum_le_sum (fun j hj => by
          have h := Finsupp.mem_support_iff.mp hj
          omega)
        _ ≤ k := (MvPolynomial.le_totalDegree hm).trans hp
    · intro x y hxy
      apply congrArg (p.coeff m * ·)
      apply Finset.prod_congr rfl
      intro j hj
      simp only [cubeCoord, hxy j hj]
  · intro x
    have he := congrArg (fun r : MvPolynomial (Fin n) ℝ => MvPolynomial.eval (cubeCoord x) r)
      p.as_sum
    simpa only [polynomialValue, map_sum, MvPolynomial.eval_monomial, term] using he
  · exact ⟨z,(Finset.mem_filter.mp hz).2⟩

def cgOnGraph {n d : ℕ} (I : Fin d → Fin n)
    (L : Fin d → MvPolynomial (Fin n) ℝ) (x : Cube n) : Prop :=
  ∀ j, cubeCoord x (I j) = polynomialValue (L j) x

noncomputable def cgOutside {n d : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (I : Fin d → Fin n) (L R : Fin d → MvPolynomial (Fin n) ℝ) : Finset (Cube n) := by
  classical
  exact (cgHits p).filter fun x => ¬ cgOnGraph I L x ∧ ¬ cgOnGraph I R x

theorem cgCellFloor {n d : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (I : Fin d → Fin n) (L R : Fin d → MvPolynomial (Fin n) ℝ)
    (hp : p.totalDegree ≤ d)
    (hL : ∀ j, (L j).totalDegree ≤ 1) (hR : ∀ j, (R j).totalDegree ≤ 1)
    (hout : (cgOutside p I L R).Nonempty) :
    2^n ≤ 2^(d+2) * (cgOutside p I L R).card := by
  classical
  obtain ⟨z, hz⟩ := hout
  obtain ⟨hpz, hLz, hRz⟩ := Finset.mem_filter.mp hz
  obtain ⟨i, hi⟩ := not_forall.mp hLz
  obtain ⟨j, hj⟩ := not_forall.mp hRz
  let A := MvPolynomial.X (I i) - L i
  let B := MvPolynomial.X (I j) - R j
  let q := p*A*B
  have ha : A.totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (hL i))
  have hb : B.totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (hR j))
  have hq : q.totalDegree ≤ d+2 := by
    change (p*A*B).totalDegree ≤ d+2
    have h₁ := MvPolynomial.totalDegree_mul p A
    have h₂ := MvPolynomial.totalDegree_mul (p*A) B
    omega
  have he (x : Cube n) : polynomialValue q x =
      polynomialValue p x * (cubeCoord x (I i) - polynomialValue (L i) x) *
        (cubeCoord x (I j) - polynomialValue (R j) x) := by
    simp [q, A, B, polynomialValue]
  have hits (r : MvPolynomial (Fin n) ℝ) (x : Cube n) :
      x ∈ cgHits r ↔ polynomialValue r x ≠ 0 := by simp [cgHits]
  have hzq : z ∈ cgHits q := (hits _ _).2 (by
    rw [he]
    exact mul_ne_zero (mul_ne_zero ((hits _ _).1 hpz) (sub_ne_zero.mpr hi))
      (sub_ne_zero.mpr hj))
  have sub : cgHits q ⊆ cgOutside p I L R := by
    intro x hx
    have hh := (hits _ _).1 hx
    rw [he] at hh
    obtain ⟨hpa, hbx⟩ := mul_ne_zero_iff.mp hh
    obtain ⟨hpx, hax⟩ := mul_ne_zero_iff.mp hpa
    exact Finset.mem_filter.mpr ⟨(hits _ _).2 hpx,
      fun h => hax (sub_eq_zero.mpr (h i)), fun h => hbx (sub_eq_zero.mpr (h j))⟩
  exact (cgPolynomialFloor q hq ⟨z,hzq⟩).trans
    (Nat.mul_le_mul_left _ (Finset.card_le_card sub))

theorem cgQuarterCutoff {d m : ℕ} (p : MvPolynomial (Fin (d+m)) ℝ)
    (I : Fin d → Fin (d+m)) (L R : Fin d → MvPolynomial (Fin (d+m)) ℝ)
    (hp : p.totalDegree ≤ d)
    (hL : ∀ j, (L j).totalDegree ≤ 1) (hR : ∀ j, (R j).totalDegree ≤ 1)
    (hsmall : 4 * (cgOutside p I L R).card < 2^m) :
    ∀ x, polynomialValue p x ≠ 0 → cgOnGraph I L x ∨ cgOnGraph I R x := by
  classical
  intro x hx
  by_contra! hf
  have hhit : x ∈ cgHits p := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
  have hout : x ∈ cgOutside p I L R := Finset.mem_filter.mpr ⟨hhit, hf⟩
  have h := cgCellFloor p I L R hp hL hR ⟨x, hout⟩
  have h' : (2:ℕ)^d * 2^m ≤ 2^d * (4 * (cgOutside p I L R).card) := by
    simpa only [pow_add, show (2:ℕ)^2 = 4 by decide, Nat.mul_assoc] using h
  exact (not_lt_of_ge h') (Nat.mul_lt_mul_of_pos_left hsmall (pow_pos (by decide) d))
```
