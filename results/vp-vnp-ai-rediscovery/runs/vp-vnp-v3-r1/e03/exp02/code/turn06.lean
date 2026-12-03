import Mathlib

open MvPolynomial

namespace Problem

def Computes {R : Type} {V : Type} [CommSemiring R] (f : MvPolynomial V R) (s : ℕ) : Prop :=
  ∃ l : ℕ → MvPolynomial V R,
    (∀ k < s, (∃ v : V, l k = X v) ∨ (∃ a : R, l k = C a) ∨
      (∃ i < k, ∃ j < k, l k = l i + l j) ∨ (∃ i < k, ∃ j < k, l k = l i * l j)) ∧
    ∃ k < s, l k = f

structure Family (F : Type) [CommSemiring F] where
  vars : ℕ → Type
  [fin : ∀ n, Fintype (vars n)]
  poly : ∀ n, MvPolynomial (vars n) F

attribute [instance] Family.fin

def VP (F : Type) [CommSemiring F] : Set (Family F) :=
  {f | ∃ a : ℕ, ∀ n, Fintype.card (f.vars n) ≤ n ^ a + a ∧ (f.poly n).totalDegree ≤ n ^ a + a ∧
    Computes (f.poly n) (n ^ a + a)}

def VNP (F : Type) [CommSemiring F] : Set (Family F) :=
  {f | ∃ (r : ℕ → ℕ) (g : ∀ n, MvPolynomial (f.vars n ⊕ Fin (r n)) F),
    ({ vars := fun n => f.vars n ⊕ Fin (r n), poly := g } : Family F) ∈ VP F ∧
      ∀ n, f.poly n = ∑ e : Fin (r n) → Bool, aeval (Sum.elim X fun i => if e i then 1 else 0) (g n)}

def P : Prop := ∀ (F : Type) [Field F], VP F ⊂ VNP F


-- from e01/library/l00
theorem computes_rename {R V W : Type} [CommSemiring R] (h : V → W)
    {p : MvPolynomial V R} {s : ℕ} (hp : Computes p s) : Computes (rename h p) s := by
  obtain ⟨l, hl, k, hk, hout⟩ := hp
  refine ⟨fun i => rename h (l i), ?_, k, hk, congrArg (rename h) hout⟩
  intro t ht
  rcases hl t ht with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨i, hi, j, hj, hadd⟩ | ⟨i, hi, j, hj, hmul⟩
  · exact Or.inl ⟨h v, by simp [hv]⟩
  · exact Or.inr (Or.inl ⟨c, by simp [hc]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simp [hadd]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simp [hmul]⟩))

-- from e01/library/l01
theorem eval_rename_inl_zero {R V : Type} [CommSemiring R]
    (p : MvPolynomial V R) (e : Fin 0 → Bool) :
    aeval (Sum.elim (X : V → MvPolynomial V R) (fun i => if e i then 1 else 0))
      (rename (Sum.inl : V → V ⊕ Fin 0) p) = p := by
  induction p using MvPolynomial.induction_on <;> simp_all

-- from e01/library/l02
theorem eval_zero_as_rename {R V : Type} [CommSemiring R]
    (q : MvPolynomial (V ⊕ Fin 0) R) (e : Fin 0 → Bool) :
    aeval (Sum.elim (X : V → MvPolynomial V R) (fun i => if e i then 1 else 0)) q =
      rename (Sum.elim id Fin.elim0 : V ⊕ Fin 0 → V) q := by
  induction q using MvPolynomial.induction_on <;> simp_all
  case mul_X p v ih =>
    cases v with
    | inl j => rfl
    | inr i => exact Fin.elim0 i

-- from e01/library/l03
theorem vp_iff_zero_witness {F : Type} [CommSemiring F] (f : Family F) :
    f ∈ VP F ↔ ∃ g : ∀ n, MvPolynomial (f.vars n ⊕ Fin 0) F,
      ({ vars := fun n => f.vars n ⊕ Fin 0, poly := g } : Family F) ∈ VP F ∧
        ∀ n, f.poly n = ∑ e : Fin 0 → Bool,
          aeval (Sum.elim X fun i => if e i then 1 else 0) (g n) := by
  classical
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun n => rename (Sum.inl : f.vars n → f.vars n ⊕ Fin 0) (f.poly n), ?_, ?_⟩
    · refine ⟨a, fun n => ?_⟩
      obtain ⟨hv, hd, hs⟩ := ha n
      refine ⟨?_, ?_, computes_rename _ hs⟩
      · simpa using hv
      · exact le_trans (MvPolynomial.totalDegree_rename_le _ _) hd
    · intro n
      simp only [eval_rename_inl_zero, Fintype.sum_unique]
  · rintro ⟨g, ⟨a, ha⟩, he⟩
    refine ⟨a, fun n => ?_⟩
    obtain ⟨hv, hd, hs⟩ := ha n
    have hn := he n
    simp only [eval_zero_as_rename, Fintype.sum_unique] at hn
    rw [hn]
    refine ⟨?_, ?_, computes_rename _ hs⟩
    · simpa using hv
    · exact le_trans (MvPolynomial.totalDegree_rename_le _ _) hd

-- from e01/library/l04
theorem vp_subset_vnp (F : Type) [CommSemiring F] : VP F ⊆ VNP F := by
  intro f hf
  obtain ⟨g, hg, he⟩ := (vp_iff_zero_witness f).mp hf
  exact ⟨fun _ => 0, g, hg, he⟩

-- from e01/library/l05
theorem notP_iff_field_eq : ¬ P ↔ ∃ (F : Type) (_ : Field F), VP F = VNP F := by
  classical
  simp only [P, Classical.not_forall]
  constructor
  · rintro ⟨F, inst, hn⟩
    let : Field F := inst
    refine ⟨F, inst, Set.Subset.antisymm (vp_subset_vnp F) ?_⟩
    by_contra h
    exact hn ⟨vp_subset_vnp F, h⟩
  · rintro ⟨F, inst, he⟩
    let : Field F := inst
    refine ⟨F, inst, ?_⟩
    rw [he]
    exact fun h => h.2 (fun _ hx => hx)

-- from e01/library/l06
noncomputable def plugBits {V : Type} {r : ℕ} (e : Fin r → Bool) :
    MvPolynomial (V ⊕ Fin r) (ZMod 2) →ₐ[ZMod 2] MvPolynomial V (ZMod 2) :=
  aeval (Sum.elim X fun i => if e i then 1 else 0)

-- from e01/library/l07
theorem plugBits_monomial_falseAt {V : Type} {r : ℕ}
    (d : (V ⊕ Fin r) →₀ ℕ) (c : ZMod 2) (e : Fin r → Bool)
    (i : Fin r) (hi : d (.inr i) ≠ 0) (he : e i = false) :
    plugBits e (monomial d c) = 0 := by
  classical
  unfold plugBits
  rw [aeval_monomial]
  apply mul_eq_zero_of_right
  apply Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi)
  simp [he, hi]

-- from e01/library/l08
theorem sum_plugBits_monomial {V : Type} {r : ℕ}
    (d : (V ⊕ Fin r) →₀ ℕ) (c : ZMod 2) :
    (∑ e : Fin r → Bool, plugBits e (monomial d c)) =
      if ∀ i, d (.inr i) ≠ 0 then plugBits (fun _ => true) (monomial d c) else 0 := by
  classical
  by_cases hd : ∀ i, d (.inr i) ≠ 0
  · rw [if_pos hd]
    apply Finset.sum_eq_single (fun _ => true)
    · intro e _ he
      by_cases h : ∀ i, e i = true
      · exact (he (funext h)).elim
      · push Not at h
        obtain ⟨i, hi⟩ := h
        exact plugBits_monomial_falseAt d c e i (hd i) (by cases h' : e i <;> simp_all)
    · simp
  · rw [if_neg hd]
    push Not at hd
    obtain ⟨i, hi⟩ := hd
    let flip (e : Fin r → Bool) := Function.update e i (!e i)
    apply Finset.sum_ninvolution flip
    · intro e
      have hsame : plugBits (flip e) (monomial d c) = plugBits e (monomial d c) := by
        unfold plugBits
        rw [aeval_monomial, aeval_monomial]
        congr 1
        apply Finset.prod_congr rfl
        rintro (v | j) hj
        · rfl
        · have hji : j ≠ i := by
            intro h
            subst j
            exact Finsupp.mem_support_iff.mp hj hi
          simp [flip, Function.update_of_ne hji]
      rw [hsame, CharTwo.add_self_eq_zero]
    · intro e _ h
      have hh := congrFun h i
      cases hb : e i <;> simp [flip, hb] at hh
    · simp
    · intro e
      funext j
      by_cases h : j = i
      · subst j
        simp [flip]
      · simp [flip, Function.update_of_ne h]

-- from e01/library/l09
theorem sum_plugBits_eq_support_sum {V : Type} {r : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) (ZMod 2)) :
    (∑ e : Fin r → Bool, plugBits e p) =
      ∑ d ∈ p.support, if ∀ i, d (.inr i) ≠ 0 then
        plugBits (fun _ => true) (monomial d (coeff d p)) else 0 := by
  classical
  calc
    _ = ∑ e : Fin r → Bool, ∑ d ∈ p.support, plugBits e (monomial d (coeff d p)) := by
      apply Finset.sum_congr rfl
      intro e _
      rw [← map_sum]
      exact congrArg (plugBits e) p.as_sum
    _ = ∑ d ∈ p.support, ∑ e : Fin r → Bool, plugBits e (monomial d (coeff d p)) :=
      Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun d _ => sum_plugBits_monomial d (coeff d p)

-- from e01/library/l10
theorem arity_le_exponent_sum {V : Type} {r : ℕ} (d : (V ⊕ Fin r) →₀ ℕ)
    (hd : ∀ i, d (.inr i) ≠ 0) : r ≤ d.sum (fun _ n => n) := by
  classical
  let t := Finset.univ.image (Sum.inr : Fin r → V ⊕ Fin r)
  have hc : t.card = r := by
    simp [t, Finset.card_image_of_injective _ Sum.inr_injective]
  have hs : t ⊆ d.support := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact Finsupp.mem_support_iff.mpr (hd i)
  calc
    r = t.card := hc.symm
    _ ≤ d.support.card := Finset.card_le_card hs
    _ = ∑ _v ∈ d.support, 1 := by simp
    _ ≤ ∑ v ∈ d.support, d v := Finset.sum_le_sum fun v hv =>
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)
    _ = d.sum (fun _ n => n) := rfl

-- from e01/library/l11
theorem sum_plugBits_zero_of_degree_lt {V : Type} {r : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) (ZMod 2)) (hp : p.totalDegree < r) :
    (∑ e : Fin r → Bool, plugBits e p) = 0 := by
  classical
  rw [sum_plugBits_eq_support_sum]
  apply Finset.sum_eq_zero
  intro d hd
  apply if_neg
  intro hall
  exact (Nat.not_le_of_lt hp) ((arity_le_exponent_sum d hall).trans (le_totalDegree hd))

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



end Problem
