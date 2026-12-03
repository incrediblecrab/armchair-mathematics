```lean
open MvPolynomial
noncomputable section

def paramEval {F V T : Type} [Field F] (w : T → F) :
    MvPolynomial (V ⊕ T) F →ₐ[F] MvPolynomial V F :=
  aeval (Sum.elim X (fun t => C (w t)))

def liftBits {F V : Type} [Field F] {r : ℕ} (e : Fin r → Bool) :
    MvPolynomial (V ⊕ Fin r) F →ₐ[F] MvPolynomial V F :=
  aeval (Sum.elim X (fun i => if e i then 1 else 0))

def paramShuffle {V T B : Type} : ((V ⊕ B) ⊕ T) → ((V ⊕ T) ⊕ B)
  | .inl (.inl v) => .inl (.inl v)
  | .inl (.inr b) => .inr b
  | .inr t => .inl (.inr t)

theorem param_boolean_square {k K V T : Type} [Field k] [Field K]
    (φ : k →+* K) (w : T → K) {r : ℕ} (e : Fin r → Bool)
    (q : MvPolynomial ((V ⊕ Fin r) ⊕ T) k) :
    paramEval w (MvPolynomial.map φ (liftBits e (rename paramShuffle q))) =
      liftBits e (paramEval w (MvPolynomial.map φ q)) := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [paramEval, liftBits]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih =>
    simp only [map_mul, ih, rename_X, map_X]
    congr 1
    rcases i with (v | b) | t
    · simp [paramShuffle, paramEval, liftBits]
    · cases h : e b <;> simp [paramShuffle, paramEval, liftBits, h]
    · simp [paramShuffle, paramEval, liftBits]

theorem computes_paramEval {F V T : Type} [Field F] (w : T → F)
    {p : MvPolynomial (V ⊕ T) F} {s : ℕ} (hp : Computes p s) :
    Computes (paramEval w p) s := by
  obtain ⟨l, hl, o, ho, hout⟩ := hp
  refine ⟨fun i => paramEval w (l i), ?_, o, ho, congrArg (paramEval w) hout⟩
  intro t ht
  rcases hl t ht with ⟨v | b, h⟩ | ⟨c, h⟩ | ⟨i, hi, j, hj, h⟩ | ⟨i, hi, j, hj, h⟩
  · exact Or.inl ⟨v, by simp [h, paramEval]⟩
  · exact Or.inr (Or.inl ⟨w b, by simp [h, paramEval]⟩)
  · exact Or.inr (Or.inl ⟨c, by simp [h, paramEval]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simp [h]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simp [h]⟩))

theorem totalDegree_paramEval {F V T : Type} [Field F] (w : T → F)
    (p : MvPolynomial (V ⊕ T) F) : (paramEval w p).totalDegree ≤ p.totalDegree := by
  classical
  have prodBound {ι : Type} (s : Finset ι) (f : ι → MvPolynomial V F) (b : ι → ℕ)
      (h : ∀ i ∈ s, (f i).totalDegree ≤ b i) :
      (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, b i := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact (totalDegree_mul _ _).trans (Nat.add_le_add (h i (by simp))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))
  have hpw (p : MvPolynomial V F) (h : p.totalDegree ≤ 1) (n : ℕ) :
      (p^n).totalDegree ≤ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      exact (totalDegree_mul _ _).trans (Nat.add_le_add ih h)
  conv_lhs => rw [p.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro d hd
  rw [paramEval, aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  change (C (p.coeff d) : MvPolynomial V F).totalDegree + _ ≤ _
  rw [totalDegree_C, zero_add]
  refine le_trans ?_ (le_totalDegree hd)
  apply prodBound
  intro i _
  apply hpw
  cases i <;> simp

theorem computes_pad_lift {F V : Type} [Field F] {p : MvPolynomial V F}
    {s S : ℕ} (h : Computes p s) (hs : s ≤ S) : Computes p S := by
  obtain ⟨l, hl, i, hi, ho⟩ := h
  let L (n : ℕ) := if n < s then l n else 0
  refine ⟨L, ?_, i, hi.trans_le hs, by simpa [L,hi] using ho⟩
  intro n _
  by_cases hn : n < s
  · rcases hl n hn with ⟨v,hv⟩ | ⟨c,hc⟩ | ⟨i,hi,j,hj,h⟩ | ⟨i,hi,j,hj,h⟩
    · exact Or.inl ⟨v, by simpa [L,hn] using hv⟩
    · exact Or.inr (Or.inl ⟨c, by simpa [L,hn] using hc⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i,hi,j,hj,by simpa [L,hn,hi.trans hn,hj.trans hn] using h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i,hi,j,hj,by simpa [L,hn,hi.trans hn,hj.trans hn] using h⟩))
  · exact Or.inr (Or.inl ⟨0, by simp [L,hn]⟩)

theorem lift_budget_envelope (a : ℕ) :
    ∃ b : ℕ, ∀ n : ℕ, 10*(n^a+a+1)^3 ≤ n^b+b := by
  let c := 10*(a+2)^3
  refine ⟨3*a+c, fun n => ?_⟩
  by_cases h : n ≤ 1
  · have h1 : n^a ≤ 1 := by simpa using Nat.pow_le_pow_left h a
    have hc : 10*(n^a+a+1)^3 ≤ c := by
      dsimp [c]
      gcongr
      omega
    omega
  · have hn : 2 ≤ n := by omega
    have hn' : 0 < n := by omega
    have hc (i : ℕ) : i ≤ n^i := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ]
        have hpos : 0 < n^i := by positivity
        nlinarith [Nat.mul_le_mul_left (n^i) hn]
    have h1 : 1 ≤ n^a := by positivity
    calc
      _ ≤ 10*((a+2)*n^a)^3 := by
        gcongr
        nlinarith [Nat.mul_le_mul_left (a+1) h1]
      _ = n^(3*a)*c := by rw [Nat.mul_comm 3 a, pow_mul]; dsimp [c]; ring
      _ ≤ n^(3*a)*n^c := Nat.mul_le_mul_left _ (hc c)
      _ ≤ _ := by rw [← pow_add]; omega

def SingleParamLift {k K : Type} [Field k] [Field K] (φ : k →+* K) : Prop :=
  ∀ {V : Type} {s : ℕ} (p : MvPolynomial V K), Computes p s → p.totalDegree ≤ s →
    ∃ (q : MvPolynomial (V ⊕ Fin s) k) (w : Fin s → K),
      Computes q (10*(s+1)^3) ∧ q.totalDegree ≤ 10*(s+1)^3 ∧
        paramEval w (MvPolynomial.map φ q) = p

def paramBaseChange {k K : Type} [Field k] [Field K] (φ : k →+* K) (f : Family k) :
    Family K := { vars := f.vars, poly := fun n => MvPolynomial.map φ (f.poly n) }

theorem paramLift_family {k K : Type} [Field k] [Field K] (φ : k →+* K)
    (lift : SingleParamLift φ) (f : Family K) (hf : f ∈ VNP K) :
    ∃ h ∈ VNP k, paramBaseChange φ h ∈ VP K → f ∈ VP K := by
  classical
  obtain ⟨r,g,⟨a,ha⟩,he⟩ := hf
  let s (n : ℕ) := n^a+a
  have hv (n : ℕ) : Fintype.card (f.vars n) + r n ≤ s n := by
    simpa [s] using (ha n).1
  have aux (n : ℕ) := lift (s := s n) (g n) (ha n).2.2 (ha n).2.1
  choose q w hcost hdeg hspec using aux
  let G (n : ℕ) : MvPolynomial ((f.vars n ⊕ Fin (s n)) ⊕ Fin (r n)) k :=
    rename paramShuffle (q n)
  let H : Family k := {vars := fun n => f.vars n ⊕ Fin (s n),
    poly := fun n => ∑ e : Fin (r n) → Bool, liftBits e (G n)}
  have hm (n : ℕ) : paramEval (w n) ((paramBaseChange φ H).poly n) = f.poly n := by
    change paramEval (w n) (MvPolynomial.map φ (∑ e : Fin (r n) → Bool,
      liftBits e (rename paramShuffle (q n)))) = _
    rw [map_sum, map_sum, he n]
    apply Finset.sum_congr rfl
    intro e _
    rw [param_boolean_square, hspec]
    rfl
  refine ⟨H, ⟨r,G,?_,fun _ => rfl⟩, ?_⟩
  · obtain ⟨b,hb⟩ := lift_budget_envelope a
    refine ⟨b, fun n => ?_⟩
    have hB : 10*(s n+1)^3 ≤ n^b+b := hb n
    refine ⟨?_, ((totalDegree_rename_le _ _).trans (hdeg n)).trans hB,
      computes_pad_lift (computes_rename _ (hcost n)) hB⟩
    change Fintype.card ((f.vars n ⊕ Fin (s n)) ⊕ Fin (r n)) ≤ _
    simp only [Fintype.card_sum, Fintype.card_fin]
    apply le_trans _ hB
    have hh := hv n
    nlinarith [Nat.zero_le ((s n)^2), Nat.zero_le ((s n)^3)]
  · rintro ⟨b,hb⟩
    refine ⟨b,fun n => ?_⟩
    obtain ⟨hvar,hdegree,hgate⟩ := hb n
    have hvar' : Fintype.card (f.vars n) + s n ≤ n^b+b := by
      simpa [paramBaseChange,H] using hvar
    rw [← hm n]
    exact ⟨by omega, (totalDegree_paramEval _ _).trans hdegree, computes_paramEval _ hgate⟩

end
```
