```lean
abbrev TriTable (n m : ℕ) := Fin m → Fin 3 → Fin n × Bool

def triLit {n : ℕ} (e : Fin n → Bool) (l : Fin n × Bool) : Bool :=
  if l.2 then e l.1 else !(e l.1)

def triAccept {n m : ℕ} (L : TriTable n m) (s : Fin m → Bool)
    (e : Fin n → Bool) : Bool :=
  decide (∀ j, s j = true → ∃ k, triLit e (L j k) = true)

def triFalseFactor {A : Type} [CommRing A] {n : ℕ}
    (y : Fin n → A) (l : Fin n × Bool) : A :=
  if l.2 then 1 - y l.1 else y l.1

def triCore {A : Type} [CommRing A] {n m : ℕ} (L : TriTable n m)
    (x : Fin m → A) (z y : Fin n → A) : A :=
  (∏ j, (1 - x j * ∏ k, triFalseFactor y (L j k))) *
    ∏ i, (1 + y i * (z i - 1))

theorem triFalseFactor_bits {A : Type} [CommRing A] {n : ℕ}
    (e : Fin n → Bool) (l : Fin n × Bool) :
    triFalseFactor (fun i => if e i then (1 : A) else 0) l =
      if triLit e l then 0 else 1 := by
  obtain ⟨i, b⟩ := l
  cases b <;> cases h : e i <;> simp [triFalseFactor, triLit, h]

theorem tri_prod_test {A I : Type} [CommRing A] [Fintype I]
    (p : I → Prop) [DecidablePred p] :
    (∏ i, if p i then (1 : A) else 0) = if ∀ i, p i then 1 else 0 := by
  classical
  by_cases h : ∀ i, p i
  · simp [h]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := Classical.not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem triCore_bits {A : Type} [CommRing A] {n m : ℕ} (L : TriTable n m)
    (s : Fin m → Bool) (e : Fin n → Bool) (z : Fin n → A) :
    triCore L (fun j => if s j then 1 else 0) z (fun i => if e i then 1 else 0) =
      (if triAccept L s e then 1 else 0) * ∏ i, (if e i then z i else 1) := by
  classical
  have hc (j : Fin m) :
      1 - (if s j then (1 : A) else 0) *
          (∏ k, triFalseFactor (fun i => if e i then (1 : A) else 0) (L j k)) =
        if s j = true → ∃ k, triLit e (L j k) = true then 1 else 0 := by
    by_cases h : ∃ k, triLit e (L j k) = true
    · obtain ⟨k, hk⟩ := h
      have hz : (∏ k, triFalseFactor (fun i => if e i then (1 : A) else 0) (L j k)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) (by simp [triFalseFactor_bits, hk])
      simp [hz, show ∃ k, triLit e (L j k) = true from ⟨k, hk⟩]
    · have hnot (k : Fin 3) : triLit e (L j k) ≠ true := fun hk => h ⟨k, hk⟩
      cases hs : s j <;> simp [triFalseFactor_bits, hnot, hs, h]
  have ht (i : Fin n) :
      1 + (if e i then (1 : A) else 0) * (z i - 1) = if e i then z i else 1 := by
    cases e i <;> simp <;> ring
  calc
    _ = (∏ j, if s j = true → ∃ k, triLit e (L j k) = true then (1 : A) else 0) *
        ∏ i, (if e i then z i else 1) :=
      congrArg₂ (· * ·) (Finset.prod_congr rfl fun j _ => hc j)
        (Finset.prod_congr rfl fun i _ => ht i)
    _ = _ := by simp only [tri_prod_test, triAccept, decide_eq_true_eq]

noncomputable def triVerifier {F : Type} [Field F] {n m : ℕ} (L : TriTable n m) :
    MvPolynomial ((Fin m ⊕ Fin n) ⊕ Fin n) F :=
  triCore L (fun j => X (.inl (.inl j))) (fun i => X (.inl (.inr i)))
    (fun i => X (.inr i))

noncomputable def triSum {F : Type} [Field F] {n m : ℕ} (L : TriTable n m) :
    MvPolynomial (Fin m ⊕ Fin n) F :=
  ∑ e : Fin n → Bool, aeval (Sum.elim X (fun i => if e i then 1 else 0))
    (triVerifier (F := F) L)

theorem triSum_specialize {F A : Type} [Field F] [CommRing A] [Algebra F A]
    {n m : ℕ} (L : TriTable n m) (s : Fin m → Bool) (z : Fin n → A) :
    aeval (Sum.elim (fun j => if s j then (1 : A) else 0) z) (triSum (F := F) L) =
      ∑ e : Fin n → Bool,
        (if triAccept L s e then 1 else 0) * ∏ i, (if e i then z i else 1) := by
  classical
  rw [triSum, map_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [← triCore_bits]
  simp [triVerifier, triCore, triFalseFactor, apply_ite]
```
