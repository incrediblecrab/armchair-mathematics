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

namespace BoolMLCost
noncomputable section

variable {F V : Type} [Field F]

private def Good (l : ℕ → MvPolynomial V F) (i : ℕ) (p : MvPolynomial V F) : Prop :=
  (∃ v, p = X v) ∨ (∃ c, p = C c) ∨
    (∃ a < i, ∃ b < i, p = l a + l b) ∨ (∃ a < i, ∃ b < i, p = l a * l b)

private theorem move {l m : ℕ → MvPolynomial V F} {i j p}
    (h : Good l i p) (hcopy : ∀ a < i, ∃ b < j, m b = l a) : Good m j p := by
  rcases h with hv | hc | ⟨a, ha, b, hb, he⟩ | ⟨a, ha, b, hb, he⟩
  · exact Or.inl hv
  · exact Or.inr (Or.inl hc)
  · obtain ⟨a', ha', ea⟩ := hcopy a ha
    obtain ⟨b', hb', eb⟩ := hcopy b hb
    exact Or.inr (Or.inr (Or.inl ⟨a', ha', b', hb', by simpa [ea, eb] using he⟩))
  · obtain ⟨a', ha', ea⟩ := hcopy a ha
    obtain ⟨b', hb', eb⟩ := hcopy b hb
    exact Or.inr (Or.inr (Or.inr ⟨a', ha', b', hb', by simpa [ea, eb] using he⟩))

theorem join {p q : MvPolynomial V F} {s t : ℕ} (hp : Computes p s) (hq : Computes q t)
    (z : MvPolynomial V F) (hz : z = p+q ∨ z = p*q) : Computes z (s+t+1) := by
  obtain ⟨l, hl, a, ha, ea⟩ := hp
  obtain ⟨m, hm, b, hb, eb⟩ := hq
  let L := fun i => if i < s then l i else if i < s+t then m (i-s) else z
  have left (i) (hi : i < s) : L i = l i := by simp [L, hi]
  have right (i) (hi : i < t) : L (s+i) = m i := by
    simp [L, show ¬ s+i < s by omega, show s+i < s+t by omega]
  have last : L (s+t) = z := by simp [L, show ¬ s+t < s by omega]
  refine ⟨L, ?_, s+t, by omega, last⟩
  intro i hi
  change Good L i (L i)
  by_cases h : i < s
  · rw [left i h]
    exact move (hl i h) fun j hj => ⟨j, hj, left j (hj.trans h)⟩
  by_cases k : i < s+t
  · have eqn : s+(i-s) = i := by omega
    rw [← eqn, right _ (by omega)]
    apply move (hm (i-s) (by omega))
    intro j hj
    exact ⟨s+j, by omega, right j (by omega)⟩
  · have eqn : i = s+t := by omega
    subst i
    rw [last]
    rcases hz with h | h
    · exact Or.inr (Or.inr (Or.inl ⟨a, by omega, s+b, by omega, by rw [left a ha, right b hb, ea, eb, h]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨a, by omega, s+b, by omega, by rw [left a ha, right b hb, ea, eb, h]⟩))

theorem lit (c : F) : Computes (V := V) (C c) 1 :=
  ⟨fun _ => C c, fun _ _ => Or.inr (Or.inl ⟨c,rfl⟩), 0, by decide, rfl⟩

theorem var (v : V) : Computes (R := F) (X v) 1 :=
  ⟨fun _ => X v, fun _ _ => Or.inl ⟨v,rfl⟩, 0, by decide, rfl⟩

theorem complement (v : V) : Computes (1 - X v : MvPolynomial V F) 5 := by
  have hn := join (lit (V := V) (-1 : F)) (var (F := F) v) _ (Or.inr rfl)
  have hc := join (lit (V := V) (1 : F)) hn _ (Or.inl rfl)
  simpa [sub_eq_add_neg] using hc

def kernel {r : ℕ} (i : Fin r) : MvPolynomial ((V ⊕ Fin r) ⊕ Fin r) F :=
  let y := X (Sum.inr i)
  let z := X (Sum.inl (Sum.inr i))
  (1-y)*(1-z) + y*z

theorem kernel_cost {r : ℕ} (i : Fin r) : Computes (kernel (V := V) (F := F) i) 15 :=
  join (join (complement _) (complement _) _ (Or.inr rfl))
    (join (var _) (var _) _ (Or.inr rfl)) _ (Or.inl rfl)

theorem product_cost {I : Type} (u : Finset I) (p : I → MvPolynomial V F) (s : ℕ)
    (h : ∀ i ∈ u, Computes (p i) s) : Computes (∏ i ∈ u, p i) (u.card*(s+1)+1) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using (lit (V := V) (1 : F))
  | @insert i u hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul]
    have hm := join (h i (by simp)) (ih fun j hj => h j (by simp [hj])) _ (Or.inr rfl)
    convert hm using 1 <;> omega

def oldVar {r : ℕ} : V ⊕ Fin r → (V ⊕ Fin r) ⊕ Fin r :=
  Sum.elim (fun v => .inl (.inl v)) Sum.inr

def verifier {r : ℕ} (q : MvPolynomial (V ⊕ Fin r) F) :=
  rename oldVar q * ∏ i : Fin r, kernel i

theorem verifier_cost {r s : ℕ} {q : MvPolynomial (V ⊕ Fin r) F} (h : Computes q s) :
    Computes (verifier q) (s + (r*16+1) + 1) := by
  have hp := product_cost Finset.univ (kernel (F := F) (V := V) (r := r)) 15 (fun i _ => kernel_cost i)
  simpa [verifier] using join (computes_rename oldVar h) hp _ (Or.inr rfl)

theorem kernel_degree {r : ℕ} (i : Fin r) : (kernel (V := V) (F := F) i).totalDegree ≤ 2 := by
  let y : MvPolynomial ((V ⊕ Fin r) ⊕ Fin r) F := X (.inr i)
  let z : MvPolynomial ((V ⊕ Fin r) ⊕ Fin r) F := X (.inl (.inr i))
  have hy : y.totalDegree ≤ 1 := by simp [y]
  have hz : z.totalDegree ≤ 1 := by simp [z]
  have hsub (p : MvPolynomial ((V ⊕ Fin r) ⊕ Fin r) F) (hp : p.totalDegree ≤ 1) :
      (1-p).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le (by simp) hp)
  exact (totalDegree_add _ _).trans (max_le
    ((totalDegree_mul _ _).trans (Nat.add_le_add (hsub y hy) (hsub z hz)))
    ((totalDegree_mul _ _).trans (Nat.add_le_add hy hz)))

theorem product_degree {I : Type} (u : Finset I) (p : I → MvPolynomial V F) (d : ℕ)
    (h : ∀ i ∈ u, (p i).totalDegree ≤ d) : (∏ i ∈ u, p i).totalDegree ≤ u.card*d := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | @insert i u hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul, Nat.add_comm]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (h i (by simp)) (ih fun j hj => h j (by simp [hj])))

theorem verifier_degree {r : ℕ} (q : MvPolynomial (V ⊕ Fin r) F) :
    (verifier q).totalDegree ≤ q.totalDegree + r*2 := by
  have hp := product_degree Finset.univ (kernel (F := F) (V := V) (r := r)) 2 (fun i _ => kernel_degree i)
  exact (totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_rename_le _ _) (by simpa using hp))

theorem absorb (a c k : ℕ) : ∃ b : ℕ, ∀ n : ℕ, c*(n^a+a+1)^k ≤ n^b+b := by
  let M := c*(a+2)^k
  let b := a*k+M
  refine ⟨b, fun n => ?_⟩
  by_cases hn : n ≤ 1
  · have hpow : n^a ≤ 1^a := by gcongr
    simp only [one_pow] at hpow
    have hu : n^a+a+1 ≤ a+2 := by omega
    have hM : c*(n^a+a+1)^k ≤ M := by dsimp [M]; gcongr
    dsimp [b]
    omega
  · have hn' : 2 ≤ n := by omega
    have hpos : 0 < n := by omega
    have ha : 1 ≤ n^a := by positivity
    have hmul := Nat.mul_le_mul_right (a+1) ha
    have hu : n^a+a+1 ≤ n^a*(a+2) := by nlinarith
    have hM : M ≤ n^M := calc
      M ≤ 2^M := (Nat.lt_two_pow_self).le
      _ ≤ n^M := by gcongr
    calc
      c*(n^a+a+1)^k ≤ c*(n^a*(a+2))^k := by gcongr
      _ = n^(a*k)*M := by dsimp [M]; rw [mul_pow, pow_mul]; ring
      _ ≤ n^(a*k)*n^M := Nat.mul_le_mul_left _ hM
      _ = n^b := (pow_add _ _ _).symm
      _ ≤ n^b+b := by omega

#check MvPolynomial.totalDegree_aeval_le
#check MvPolynomial.totalDegree_bind₁_le
#check MvPolynomial.totalDegree_finset_sum
#check MvPolynomial.totalDegree_sum
#check Nat.lt_two_pow_self
#check Polynomial.coeff_sum

end
end BoolMLCost



end Problem
