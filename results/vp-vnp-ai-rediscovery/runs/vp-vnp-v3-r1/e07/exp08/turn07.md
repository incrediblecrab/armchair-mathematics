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

def fcPass {J : Type} {n : ℕ} (s : J → Finset (Fin n)) (b : J → Fin n → Bool)
    (js : List J) (e : Fin n → Bool) : Prop :=
  ∀ j ∈ js, ¬ (∀ i ∈ s j, e i = b j i)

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

theorem fcScan_last {A J : Type} [CommRing A] {n : ℕ}
    (s : J → Finset (Fin n)) (b : J → Fin n → Bool)
    (x : Fin n → A) (u : J → A) (e : Fin n → Bool) (js : List J) (last : J)
    (ho : u last = 1) (hz : ∀ j ∈ js, u j = 0) :
    fcScan s b x u (fun i => fcBit (e i)) (js ++ [last]) =
      if fcPass s b js e ∧ (∀ i ∈ s last, e i = b last i) then
        fcRest (s last) x (fun i => fcBit (e i)) else 0 := by
  induction js with
  | nil =>
    have hp : fcPass s b [] e := by simp [fcPass]
    simp only [List.nil_append, fcScan, fcHit_bits, ho, one_mul, mul_zero, add_zero]
    by_cases he : ∀ i ∈ s last, e i = b last i
    · rw [if_pos he, if_pos ⟨hp, he⟩, one_mul]
    · have hn : ¬ (fcPass s b [] e ∧ ∀ i ∈ s last, e i = b last i) := fun h => he h.2
      rw [if_neg he, if_neg hn, zero_mul]
  | cons j js ih =>
    have hiff : fcPass s b (j :: js) e ↔
        (¬ (∀ i ∈ s j, e i = b j i)) ∧ fcPass s b js e := by simp [fcPass]
    rw [List.cons_append, fcScan, fcHit_bits, hz j (by simp)]
    by_cases hj : ∀ i ∈ s j, e i = b j i
    · have hn : ¬ (fcPass s b (j :: js) e ∧ ∀ i ∈ s last, e i = b last i) :=
        fun h => (hiff.mp h.1).1 hj
      rw [if_pos hj, if_neg hn]
      simp
    · rw [if_neg hj]
      simp only [zero_mul, sub_zero, one_mul, zero_add]
      rw [ih (fun k hk => hz k (List.mem_cons_of_mem _ hk))]
      simp [hiff, hj]

theorem fcH_last {R A J : Type} [CommRing R] [CommRing A] [Algebra R A]
    [DecidableEq J] {n : ℕ}
    (s : J → Finset (Fin n)) (b : J → Fin n → Bool)
    (x : Fin n → A) (js : List J) (last : J) (hfresh : last ∉ js) :
    aeval (Sum.elim x (fun j => if j = last then (1 : A) else 0))
        (fcH R s b (js ++ [last])) =
      ∑ e : Fin n → Bool, if fcPass s b js e ∧ (∀ i ∈ s last, e i = b last i) then
        fcRest (s last) x (fun i => fcBit (e i)) else 0 := by
  let U : J → A := fun j => if j = last then 1 else 0
  let φ : MvPolynomial (Fin n ⊕ J) R →ₐ[R] A := aeval (Sum.elim x U)
  change φ (fcH R s b (js ++ [last])) = _
  unfold fcH
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro e _
  calc
    _ = fcScan s b x U (fun i => fcBit (e i)) (js ++ [last]) := by
      simpa [φ, fcBit, apply_ite] using fcScan_map φ.toRingHom s b
        (fun i => X (.inl i)) (fun j => X (.inr j)) (fun i => fcBit (e i)) (js ++ [last])
    _ = _ := by
      apply fcScan_last s b x U e js last (by simp [U])
      intro j hj
      have hne : j ≠ last := by
        intro he
        exact hfresh (he ▸ hj)
      simp [U, hne]

def fcPHPprefix {I : Type} (e : Option I → I → Bool) : Prop :=
  (∀ i : I, ∃ j, e (some i) j = true) ∧
  (∀ (r r' : Option I) (j : I), e r j = true → e r' j = true → r = r')

def fcPHPmatch {I : Type} [DecidableEq I] (p : Equiv.Perm I) :
    Option I → I → Bool
  | none, _ => false
  | some i, j => decide (p i = j)

theorem fcPHPmatch_ok {I : Type} [DecidableEq I] (p : Equiv.Perm I) :
    fcPHPprefix (fcPHPmatch p) := by
  constructor
  · intro i
    exact ⟨p i, by simp [fcPHPmatch]⟩
  · intro r r' j hr hr'
    cases r with
    | none => simp [fcPHPmatch] at hr
    | some i =>
      cases r' with
      | none => simp [fcPHPmatch] at hr'
      | some i' =>
        have h : p i = j := of_decide_eq_true hr
        have h' : p i' = j := of_decide_eq_true hr'
        exact congrArg some (p.injective (h.trans h'.symm))

theorem fcPHPmatch_injective {I : Type} [DecidableEq I] :
    Function.Injective (fcPHPmatch (I := I)) := by
  intro p q hpq
  ext i
  have h : fcPHPmatch q (some i) (p i) = true := by
    rw [← hpq]
    simp [fcPHPmatch]
  exact (of_decide_eq_true h).symm

theorem fcPHPprefix_match {I : Type} [Fintype I] [DecidableEq I]
    (e : Option I → I → Bool) (h : fcPHPprefix e) :
    ∃ p : Equiv.Perm I, e = fcPHPmatch p := by
  let w (i : I) := Classical.choose (h.1 i)
  have hw (i : I) : e (some i) (w i) = true := Classical.choose_spec (h.1 i)
  have hi : Function.Injective w := by
    intro i k he
    exact Option.some.inj (h.2 (some i) (some k) (w k) (he ▸ hw i) (hw k))
  let p := Equiv.ofBijective w ⟨hi, Finite.injective_iff_surjective.mp hi⟩
  have hp (i : I) : e (some i) (p i) = true := hw i
  refine ⟨p, ?_⟩
  funext r j
  obtain ⟨i, rfl⟩ := p.surjective j
  have hc : e r (p i) = true → r = some i := fun he => h.2 r (some i) (p i) he (hp i)
  cases r with
  | none =>
    change e none (p i) = false
    cases he : e none (p i) with
    | false => rfl
    | true => cases hc he
  | some k =>
    by_cases hk : k = i
    · rw [hk]
      calc
        e (some i) (p i) = true := hp i
        _ = fcPHPmatch p (some i) (p i) := by simp [fcPHPmatch]
    · have hne : p k ≠ p i := fun hki => hk (p.injective hki)
      have hn : e (some k) (p i) ≠ true := fun he => hk (Option.some.inj (hc he))
      cases he : e (some k) (p i) <;> simp_all [fcPHPmatch]

theorem fcPHP_final {I : Type} [Fintype I] [DecidableEq I]
    (e : Option I → I → Bool) (h : fcPHPprefix e) : ∀ j, e none j = false := by
  obtain ⟨p, rfl⟩ := fcPHPprefix_match e h
  intro j
  rfl

theorem fcPHP_sum {I A : Type} [Fintype I] [DecidableEq I] [AddCommMonoid A]
    (W : (Option I → I → Bool) → A) :
    (∑ e : Option I → I → Bool, if fcPHPprefix e then W e else 0) =
      ∑ p : Equiv.Perm I, W (fcPHPmatch p) := by
  have h (e : Option I → I → Bool) :
      (if fcPHPprefix e then W e else 0) =
        ∑ p : Equiv.Perm I, if e = fcPHPmatch p then W e else 0 := by
    by_cases he : fcPHPprefix e
    · obtain ⟨p, rfl⟩ := fcPHPprefix_match e he
      simp [fcPHPmatch_ok, fcPHPmatch_injective.eq_iff]
    · have hn (p : Equiv.Perm I) : e ≠ fcPHPmatch p := fun hp =>
        he (hp ▸ fcPHPmatch_ok p)
      simp [he, hn]
  calc
    _ = ∑ e, ∑ p : Equiv.Perm I, if e = fcPHPmatch p then W e else 0 :=
      Finset.sum_congr rfl fun e _ => h e
    _ = ∑ p : Equiv.Perm I, ∑ e, if e = fcPHPmatch p then W e else 0 := Finset.sum_comm
    _ = _ := by simp

def fcPHProw {I A : Type} [Fintype I] [DecidableEq I] [CommRing A]
    (x : I → I → A) (i j : I) : A :=
  x i j * ∏ k ∈ Finset.univ.erase j, (1 - x i k)

def fcPHPTail {I A : Type} [Fintype I] [DecidableEq I] [CommRing A]
    (x : I → I → A) : A :=
  ∑ e : Option I → I → Bool, if fcPHPprefix e ∧ (∀ j, e none j = false) then
    ∏ i : I, ∏ j : I, (if e (some i) j then x i j else 1 - x i j) else 0

theorem fcPHPTail_eq {I A : Type} [Fintype I] [DecidableEq I] [CommRing A]
    (x : I → I → A) :
    fcPHPTail x = ∑ p : Equiv.Perm I, ∏ i : I, fcPHProw x i (p i) := by
  let W (e : Option I → I → Bool) :=
    ∏ i : I, ∏ j : I, (if e (some i) j then x i j else 1 - x i j)
  have h : fcPHPTail x = ∑ e, if fcPHPprefix e then W e else 0 := by
    unfold fcPHPTail
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : fcPHPprefix e
    · rw [if_pos ⟨he, fcPHP_final e he⟩, if_pos he]
    · rw [if_neg (fun hp => he hp.1), if_neg he]
  rw [h, fcPHP_sum]
  apply Finset.sum_congr rfl
  intro p _
  change (∏ i : I, ∏ j : I, (if fcPHPmatch p (some i) j then x i j else 1 - x i j)) = _
  apply Finset.prod_congr rfl
  intro i _
  let f (j : I) := if fcPHPmatch p (some i) j then x i j else 1 - x i j
  change (∏ j, f j) = _
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ (p i))]
  have hf : f (p i) = x i (p i) := by simp [f, fcPHPmatch]
  rw [hf, fcPHProw]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  have hne : p i ≠ j := (Finset.mem_erase.mp hj).1.symm
  simp [f, fcPHPmatch, hne]

def fcPHPNorm {I A : Type} [Fintype I] [DecidableEq I] [CommRing A]
    (t : A) (x : I → I → A) : A :=
  ∑ p : Equiv.Perm I, ∏ i : I, (x i (p i) *
    ∏ j ∈ Finset.univ.erase (p i), (1 - t * x i j))

theorem fcPHPTail_scale {I A : Type} [Fintype I] [DecidableEq I] [CommRing A]
    (t : A) (x : I → I → A) :
    fcPHPTail (fun i j => t * x i j) = t ^ Fintype.card I * fcPHPNorm t x := by
  rw [fcPHPTail_eq, fcPHPNorm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp only [fcPHProw, mul_assoc, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

theorem fcPHPTail_permanent_term {I A : Type} [Fintype I] [DecidableEq I] [CommRing A]
    (x : I → I → A) :
    ∃ k : Polynomial A,
      fcPHPTail (fun i j => Polynomial.X * Polynomial.C (x i j)) =
        Polynomial.X ^ Fintype.card I * k ∧
      k.eval 0 = ∑ p : Equiv.Perm I, ∏ i : I, x i (p i) := by
  let y (i j : I) : Polynomial A := Polynomial.C (x i j)
  refine ⟨fcPHPNorm Polynomial.X y, fcPHPTail_scale Polynomial.X y, ?_⟩
  change Polynomial.evalRingHom (0 : A) (fcPHPNorm Polynomial.X y) = _
  simp only [fcPHPNorm, map_sum, map_prod, map_mul, map_sub, map_one]
  simp [y]

end
```
