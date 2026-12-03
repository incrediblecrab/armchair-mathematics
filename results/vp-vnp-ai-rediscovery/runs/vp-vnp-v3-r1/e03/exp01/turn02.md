```lean
noncomputable def boolSum {F V : Type} [CommSemiring F] {r : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) F) : MvPolynomial V F :=
  ∑ e : Fin r → Bool, aeval (Sum.elim X fun i => if e i then 1 else 0) p

structure BudgetVerifier (F : Type) [CommSemiring F] (m : ℕ) where
  vars : Type
  [fin : Fintype vars]
  bits : ℕ
  poly : MvPolynomial (vars ⊕ Fin bits) F
  card_le : Fintype.card (vars ⊕ Fin bits) ≤ m
  degree_le : poly.totalDegree ≤ m
  circuit : Computes poly m

attribute [instance] BudgetVerifier.fin

def B (F : Type) [CommSemiring F] (m s : ℕ) : Prop :=
  ∀ v : BudgetVerifier F m, Computes (boolSum v.poly) s

theorem budget_pad {F V : Type} [CommSemiring F] {p : MvPolynomial V F}
    {s t : ℕ} (h : Computes p s) (hst : s ≤ t) : Computes p t := by
  obtain ⟨l, hl, o, ho, hp⟩ := h
  let L : ℕ → MvPolynomial V F := fun i => if i < s then l i else C 0
  refine ⟨L, ?_, o, lt_of_lt_of_le ho hst, by simpa [L, ho] using hp⟩
  intro i hi
  by_cases his : i < s
  · rcases hl i his with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨j, hj, k, hk, ha⟩ | ⟨j, hj, k, hk, hm⟩
    · exact Or.inl ⟨v, by simpa [L, his] using hv⟩
    · exact Or.inr (Or.inl ⟨c, by simpa [L, his] using hc⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨j, hj, k, hk, by
        simpa [L, his, hj.trans his, hk.trans his] using ha⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨j, hj, k, hk, by
        simpa [L, his, hj.trans his, hk.trans his] using hm⟩))
  · exact Or.inr (Or.inl ⟨0, by simp [L, his]⟩)

theorem budget_add {F V : Type} [CommSemiring F] {p q : MvPolynomial V F}
    {s t : ℕ} (hp : Computes p s) (hq : Computes q t) :
    Computes (p + q) (s + t + 1) := by
  obtain ⟨l, hl, o, ho, hop⟩ := hp
  obtain ⟨k, hk, u, hu, huq⟩ := hq
  let L : ℕ → MvPolynomial V F := fun i =>
    if i < s then l i else if i < s + t then k (i - s) else p + q
  have left (i : ℕ) (h : i < s) : L i = l i := by simp [L, h]
  have right (i : ℕ) (h : i < t) : L (s + i) = k i := by simp [L, h]
  have last : L (s + t) = p + q := by simp [L]
  refine ⟨L, ?_, s + t, by omega, last⟩
  intro i hi
  by_cases h : i < s
  · rcases hl i h with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨j, hj, a, ha, hh⟩ | ⟨j, hj, a, ha, hh⟩
    · exact Or.inl ⟨v, (left i h).trans hv⟩
    · exact Or.inr (Or.inl ⟨c, (left i h).trans hc⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨j, hj, a, ha, by
        simpa only [left i h, left j (hj.trans h), left a (ha.trans h)] using hh⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨j, hj, a, ha, by
        simpa only [left i h, left j (hj.trans h), left a (ha.trans h)] using hh⟩))
  · by_cases h' : i < s + t
    · obtain ⟨d, rfl⟩ : ∃ d, i = s + d := ⟨i - s, by omega⟩
      have hd : d < t := by omega
      rcases hk d hd with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨j, hj, a, ha, hh⟩ | ⟨j, hj, a, ha, hh⟩
      · exact Or.inl ⟨v, (right _ hd).trans hv⟩
      · exact Or.inr (Or.inl ⟨c, (right _ hd).trans hc⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨s+j, by omega, s+a, by omega, by
          simpa only [right d hd, right j (hj.trans hd), right a (ha.trans hd)] using hh⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨s+j, by omega, s+a, by omega, by
          simpa only [right d hd, right j (hj.trans hd), right a (ha.trans hd)] using hh⟩))
    · obtain rfl : i = s + t := by omega
      exact Or.inr (Or.inr (Or.inl ⟨o, by omega, s+u, by omega, by
        rw [last, left o ho, right u hu, hop, huq]⟩))

theorem budget_eval {F V : Type} [CommSemiring F] {r s : ℕ}
    {p : MvPolynomial (V ⊕ Fin r) F} (h : Computes p s) (e : Fin r → Bool) :
    Computes (aeval (Sum.elim (X : V → MvPolynomial V F) fun i => if e i then 1 else 0) p) s := by
  let A := aeval (R := F) (Sum.elim (X : V → MvPolynomial V F) fun i : Fin r => if e i then 1 else 0)
  obtain ⟨l, hl, o, ho, hout⟩ := h
  refine ⟨fun i => A (l i), ?_, o, ho, congrArg A hout⟩
  intro i hi
  rcases hl i hi with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨j, hj, k, hk, ha⟩ | ⟨j, hj, k, hk, hm⟩
  · cases v with
    | inl v => exact Or.inl ⟨v, by simp [A, hv]⟩
    | inr b =>
      exact Or.inr (Or.inl ⟨if e b then 1 else 0, by cases hb : e b <;> simp [A, hv, hb]⟩)
  · exact Or.inr (Or.inl ⟨c, by simp [A, hc]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨j, hj, k, hk, by simp [ha]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨j, hj, k, hk, by simp [hm]⟩))

theorem budget_sum {F V I : Type} [CommSemiring F] (u : Finset I)
    (p : I → MvPolynomial V F) (s : ℕ) (h : ∀ i, Computes (p i) s) :
    Computes (∑ i ∈ u, p i) (1 + u.card * (s + 1)) := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    simpa using (show Computes (0 : MvPolynomial V F) 1 from
      ⟨fun _ => 0, fun _ _ => Or.inr (Or.inl ⟨0, by simp⟩), 0, by decide, rfl⟩)
  | @insert i u hi ih =>
    simpa [hi, Nat.add_mul, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      budget_add (h i) ih

theorem budget_enum (F : Type) [CommSemiring F] (m : ℕ) :
    B F m (1 + 2^m * (m + 1)) := by
  intro v
  have hr : v.bits ≤ m := by
    have hc := v.card_le
    simp only [Fintype.card_sum, Fintype.card_fin] at hc
    omega
  apply budget_pad (budget_sum Finset.univ _ m (budget_eval v.circuit))
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  gcongr

theorem budget_worst (F : Type) [CommSemiring F] (n : ℕ) :
    ∃ v : BudgetVerifier F (n+1), ∀ s, Computes (boolSum v.poly) s → B F (n+1) s := by
  classical
  have hex : ∃ k, B F (n+1) k := ⟨_, budget_enum F (n+1)⟩
  let k := Nat.find hex
  have good : B F (n+1) k := Nat.find_spec hex
  by_cases hk : k = 0
  · let v : BudgetVerifier F (n+1) := {
      vars := Fin 0, bits := 0, poly := 0, card_le := by simp, degree_le := by simp
      circuit := ⟨fun _ => C 0, fun _ _ => Or.inr (Or.inl ⟨0,rfl⟩), 0, by omega, by simp⟩ }
    exact ⟨v, fun s _ w => budget_pad (good w) (by omega)⟩
  · have bad : ¬ B F (n+1) (k-1) := by
      intro h
      have h' : k ≤ k-1 := Nat.find_min' hex h
      omega
    obtain ⟨v, hv⟩ := Classical.not_forall.mp bad
    refine ⟨v, fun s hs w => budget_pad (good w) ?_⟩
    by_contra! h
    exact hv (budget_pad hs (by omega))

theorem uniform_budget_of_eq (F : Type) [CommSemiring F] (he : VP F = VNP F) :
    ∃ a : ℕ, ∀ m : ℕ, B F m (m^a+a) := by
  classical
  choose v hv using budget_worst F
  let f : Family F := { vars := fun n => (v n).vars, poly := fun n => boolSum (v n).poly }
  have hf : f ∈ VNP F := by
    refine ⟨fun n => (v n).bits, fun n => (v n).poly, ⟨1, fun n => ?_⟩, fun n => rfl⟩
    simpa only [pow_one] using
      And.intro (v n).card_le (And.intro (v n).degree_le (v n).circuit)
  rw [← he] at hf
  obtain ⟨a, ha⟩ := hf
  refine ⟨a, fun m w => ?_⟩
  have h := hv m _ (ha m).2.2
  let w' : BudgetVerifier F (m+1) := {
    vars := w.vars, bits := w.bits, poly := w.poly
    card_le := w.card_le.trans (Nat.le_succ m)
    degree_le := w.degree_le.trans (Nat.le_succ m)
    circuit := budget_pad w.circuit (Nat.le_succ m) }
  exact h w'

theorem budget_sum_degree {F V I : Type} [CommSemiring F] (u : Finset I)
    (q : I → MvPolynomial V F) (D : ℕ) (h : ∀ i ∈ u, (q i).totalDegree ≤ D) :
    (∑ i ∈ u, q i).totalDegree ≤ D := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | @insert i u hi ih =>
    rw [Finset.sum_insert hi]
    exact (totalDegree_add _ _).trans (max_le (h i (by simp)) (ih fun j hj => h j (by simp [hj])))

theorem boolSum_degree {F V : Type} [Field F] {r : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) F) : (boolSum p).totalDegree ≤ p.totalDegree := by
  classical
  apply budget_sum_degree
  intro e _
  let val : V ⊕ Fin r → MvPolynomial V F := Sum.elim X fun i => if e i then 1 else 0
  let A := aeval (R := F) val
  have hd (w : V ⊕ Fin r) : (val w).totalDegree ≤ 1 := by
    cases w with
    | inl j => simp [val]
    | inr j => cases he : e j <;> simp [val, he]
  have hp (w : V ⊕ Fin r) (j : ℕ) : ((val w)^j).totalDegree ≤ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      exact (totalDegree_mul _ _).trans (Nat.add_le_add ih (hd w))
  have hm (d : (V ⊕ Fin r) →₀ ℕ) (c : F) :
      (A (monomial d c)).totalDegree ≤ d.sum (fun _ n => n) := by
    have hp' (u : Finset (V ⊕ Fin r)) :
        (∏ j ∈ u, (val j)^(d j)).totalDegree ≤ ∑ j ∈ u, d j := by
      induction u using Finset.induction_on with
      | empty => simp
      | @insert j u hj ih =>
        rw [Finset.prod_insert hj, Finset.sum_insert hj]
        exact (totalDegree_mul _ _).trans (Nat.add_le_add (hp _ _) ih)
    change ((aeval val) (monomial d c)).totalDegree ≤ _
    rw [aeval_monomial]
    change (C c * ∏ j ∈ d.support, (val j)^(d j)).totalDegree ≤ ∑ j ∈ d.support, d j
    exact (totalDegree_mul _ _).trans (by simpa using hp' d.support)
  change (A p).totalDegree ≤ p.totalDegree
  conv_lhs => rw [p.as_sum, map_sum]
  exact budget_sum_degree _ _ _ (fun d hd' => (hm d _).trans (le_totalDegree hd'))

theorem budget_comp (a b : ℕ) : ∃ c : ℕ, ∀ n : ℕ,
    n^b+b ≤ n^c+c ∧ (n^b+b)^a+a ≤ n^c+c := by
  let c := (1+b)^a + a + (b+1)*a + b + 1
  refine ⟨c, fun n => ?_⟩
  by_cases h : n ≤ 1
  · have h1 := Nat.pow_le_pow_left h b
    simp only [one_pow] at h1
    have h2 := Nat.pow_le_pow_left (Nat.add_le_add_right h1 b) a
    dsimp [c]
    constructor <;> omega
  · have hn : 2 ≤ n := by omega
    have big (j : ℕ) : j ≤ n^j := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ]
        have hj : 0 < n^j := pow_pos (by omega) _
        have hh := Nat.mul_le_mul_left (n^j) hn
        omega
    have hb : n^b+b ≤ n^(b+1) := by
      rw [pow_succ]
      have h1 := big b
      have h2 := Nat.mul_le_mul_left (n^b) hn
      omega
    have hc1 : b+1 ≤ c := by dsimp [c]; omega
    have hc2 : (b+1)*a ≤ c := by dsimp [c]; omega
    have p1 : n^(b+1) ≤ n^c := Nat.pow_le_pow_right (by omega) hc1
    have p2 : n^((b+1)*a) ≤ n^c := Nat.pow_le_pow_right (by omega) hc2
    have p3 := Nat.pow_le_pow_left hb a
    rw [← pow_mul] at p3
    have hac : a ≤ c := by dsimp [c]; omega
    constructor <;> omega

theorem vp_eq_vnp_iff_uniform_budget (F : Type) [Field F] :
    VP F = VNP F ↔ ∃ a : ℕ, ∀ m : ℕ, B F m (m^a+a) := by
  constructor
  · exact uniform_budget_of_eq F
  · rintro ⟨a, ha⟩
    apply Set.Subset.antisymm (vp_subset_vnp F)
    rintro f ⟨r, g, ⟨b, hb⟩, hout⟩
    obtain ⟨c, hc⟩ := budget_comp a b
    refine ⟨c, fun n => ?_⟩
    obtain ⟨hv, hd, hs⟩ := hb n
    let v : BudgetVerifier F (n^b+b) := {
      vars := f.vars n, bits := r n, poly := g n
      card_le := hv, degree_le := hd, circuit := hs }
    have hsum : Fintype.card (f.vars n) + r n ≤ n^b+b := by simpa using hv
    have hvars : Fintype.card (f.vars n) ≤ n^b+b := by omega
    rw [show f.poly n = boolSum (g n) from hout n]
    exact ⟨hvars.trans (hc n).1, (boolSum_degree _).trans (hd.trans (hc n).1),
      budget_pad (ha _ v) (hc n).2⟩
```
