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

namespace LayerParse

inductive Tree (A : Type) : ℕ → ℕ → Type where
  | tip {t k} (hk : 0 < k) (x : A) : Tree A t k
  | unary {i t k} (hi : i < t) (side : Bool) (x : A) (p : Tree A i k) : Tree A t k
  | binary {i j t a b} (hi : i < t) (hj : j < t) (p : Tree A i a) (q : Tree A j b) :
      Tree A t (a+b)

variable {A : Type}

def nodes : {t k : ℕ} → Tree A t k → ℕ
  | _, _, .tip .. => 1
  | _, _, .unary _ _ _ p => 1 + nodes p
  | _, _, .binary _ _ p q => 1 + nodes p + nodes q

def live : {t k : ℕ} → Tree A t k → ℕ → ℕ
  | _, k, _, 0 => k
  | _, _, .tip .., _+1 => 0
  | _, _, .unary _ _ _ p, d+1 => live p d
  | _, _, .binary _ _ p q, d+1 => live p d + live q d

theorem positive {t k} (p : Tree A t k) : 0 < k := by
  induction p <;> omega

theorem node_bound {t k} (p : Tree A t k) : nodes p ≤ (t+1)*k := by
  induction p with
  | @tip t k hk x =>
    simp only [nodes, Nat.add_mul, Nat.one_mul]
    omega
  | @unary i t k hi side x p ih =>
    have h₁ := ih.trans (Nat.mul_le_mul_right k hi)
    have h₂ := positive p
    simp only [nodes, Nat.add_mul, Nat.one_mul]
    omega
  | @binary i j t a b hi hj p q ihp ihq =>
    have h₁ := ihp.trans (Nat.mul_le_mul_right a hi)
    have h₂ := ihq.trans (Nat.mul_le_mul_right b hj)
    have h₃ := positive p
    simp only [nodes, Nat.add_mul, Nat.one_mul, Nat.mul_add]
    omega

theorem live_bound {t k} (p : Tree A t k) : ∀ d, live p d ≤ k := by
  induction p with
  | tip hk x => intro d; cases d <;> simp [live]
  | unary hi side x p ih => intro d; cases d <;> simp [live, ih]
  | binary hi hj p q ihp ihq =>
    intro d
    cases d with
    | zero => exact le_rfl
    | succ d => exact Nat.add_le_add (ihp d) (ihq d)

inductive Gate (A : Type) (t : ℕ) where
  | input (x : A)
  | scalar (c : A)
  | add (i j : Fin t)
  | mul (i j : Fin t)

variable [CommSemiring A]

def wt : {t k : ℕ} → Tree A t k → A
  | _, _, .tip _ x => x
  | _, _, .unary _ _ x p => x * wt p
  | _, _, .binary _ _ p q => wt p * wt q

noncomputable def Gate.homogenize {t : ℕ} (L : ℕ → Polynomial A) : Gate A t → Polynomial A
  | .input x => Polynomial.monomial 1 x
  | .scalar c => Polynomial.C c
  | .add i j => L i + L j
  | .mul i j => L i * L j

inductive Legal (G : ∀ t, Gate A t) (L : ℕ → Polynomial A) :
    {t k : ℕ} → Tree A t k → Prop where
  | input {t : ℕ} {x : A} (hg : G t = .input x) :
      Legal G L (.tip (t := t) (k := 1) (by decide) x)
  | addL {t k : ℕ} {i j : Fin t} {p : Tree A i k}
      (hg : G t = .add i j) (hp : Legal G L p) :
      Legal G L (.unary i.isLt false 1 p)
  | addR {t k : ℕ} {i j : Fin t} {p : Tree A j k}
      (hg : G t = .add i j) (hp : Legal G L p) :
      Legal G L (.unary j.isLt true 1 p)
  | mulL {t k : ℕ} {i j : Fin t} {p : Tree A i k}
      (hg : G t = .mul i j) (hp : Legal G L p) :
      Legal G L (.unary i.isLt false ((L j).coeff 0) p)
  | mulR {t k : ℕ} {i j : Fin t} {p : Tree A j k}
      (hg : G t = .mul i j) (hp : Legal G L p) :
      Legal G L (.unary j.isLt true ((L i).coeff 0) p)
  | split {t a b : ℕ} {i j : Fin t} {p : Tree A i a} {q : Tree A j b}
      (hg : G t = .mul i j) (hp : Legal G L p) (hq : Legal G L q) :
      Legal G L (.binary i.isLt j.isLt p q)

structure Rep (G : ∀ t, Gate A t) (L : ℕ → Polynomial A) (t k : ℕ) (v : A) where
  Code : Type
  [fin : Fintype Code]
  tree : Code → Tree A t k
  legal : ∀ c, Legal G L (tree c)
  total : ∑ c, wt (tree c) = v

attribute [instance] Rep.fin

variable {G : ∀ t, Gate A t} {L : ℕ → Polynomial A}
variable {i j t k a b : ℕ} {u v : A}

def empty : Rep G L t k 0 where
  Code := Fin 0
  tree := Fin.elim0
  legal := Fin.elim0
  total := by simp

def singleton {x : A} (hg : G t = .input x) : Rep G L t 1 x where
  Code := Unit
  tree := fun _ => .tip (by decide) x
  legal := fun _ => .input hg
  total := by simp [wt]

def join (p : Rep G L t k u) (q : Rep G L t k v) : Rep G L t k (u+v) where
  Code := p.Code ⊕ q.Code
  tree := Sum.elim p.tree q.tree
  legal := by
    rintro (c|c)
    · exact p.legal c
    · exact q.legal c
  total := by rw [Fintype.sum_sum_type]; exact congrArg₂ (·+·) p.total q.total

def liftOne (hi : i < t) (side : Bool) (x : A) (p : Rep G L i k u)
    (rule : ∀ z, Legal G L z → Legal G L (.unary hi side x (z : Tree A i k))) :
    Rep G L t k (x*u) where
  Code := p.Code
  tree := fun c => .unary hi side x (p.tree c)
  legal := fun c => rule _ (p.legal c)
  total := by simp only [wt, ← Finset.mul_sum, p.total]

def fork (hi : i < t) (hj : j < t) (p : Rep G L i a u) (q : Rep G L j b v)
    (rule : ∀ (z : Tree A i a) (w : Tree A j b),
      Legal G L z → Legal G L w → Legal G L (.binary hi hj z w)) :
    Rep G L t (a+b) (u*v) where
  Code := p.Code × q.Code
  tree := fun c => .binary hi hj (p.tree c.1) (q.tree c.2)
  legal := fun c => rule _ _ (p.legal c.1) (q.legal c.2)
  total := by simp only [Fintype.sum_prod_type, wt, ← Finset.mul_sum, ← Finset.sum_mul,
    p.total, q.total]

def alternatives {J : Type} [Fintype J] {w : J → A} (p : ∀ z, Rep G L t k (w z)) :
    Rep G L t k (∑ z, w z) where
  Code := Σ z, (p z).Code
  tree := fun c => (p c.1).tree c.2
  legal := fun c => (p c.1).legal c.2
  total := by rw [Fintype.sum_sigma]; exact Finset.sum_congr rfl (fun z _ => (p z).total)

theorem positive_expansion {s : ℕ} (hL : ∀ t < s, L t = (G t).homogenize L) :
    ∀ t < s, ∀ k, 0 < k → Nonempty (Rep G L t k ((L t).coeff k)) := by
  classical
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro ht k hk
    have prev (i : Fin t) := ih i i.isLt (i.isLt.trans ht)
    rw [hL t ht]
    cases hg : G t with
    | input x =>
      by_cases h : k = 1
      · subst k
        simpa [Gate.homogenize] using Nonempty.intro (singleton (L := L) hg)
      · simpa [Gate.homogenize, Polynomial.coeff_monomial, h, Ne.symm h] using
          (show Nonempty (Rep G L t k 0) from ⟨empty⟩)
    | scalar c =>
      simpa [Gate.homogenize, Polynomial.coeff_C, Nat.ne_of_gt hk, Ne.symm (Nat.ne_of_gt hk)] using
        (show Nonempty (Rep G L t k 0) from ⟨empty⟩)
    | add i j =>
      obtain ⟨p⟩ := prev i k hk
      obtain ⟨q⟩ := prev j k hk
      simpa [Gate.homogenize] using (Nonempty.intro
        (join (liftOne i.isLt false 1 p (fun _ hp => .addL hg hp))
              (liftOne j.isLt true 1 q (fun _ hq => .addR hg hq))))
    | mul i j =>
      let S := Finset.HasAntidiagonal.antidiagonal k
      let w (d : ↥S) := (L i).coeff d.1.1 * (L j).coeff d.1.2
      have hh : ∀ d : ↥S, Nonempty (Rep G L t k (w d)) := by
        rintro ⟨⟨a,b⟩,hd⟩
        have hab : a+b = k := by
          change (a,b) ∈ Finset.HasAntidiagonal.antidiagonal k at hd
          first | exact Finset.HasAntidiagonal.mem_antidiagonal.mp hd | simpa using hd | exact?
        change Nonempty (Rep G L t k ((L i).coeff a * (L j).coeff b))
        by_cases ha : a = 0
        · subst a
          rw [zero_add] at hab
          subst k
          obtain ⟨q⟩ := prev j b hk
          exact ⟨liftOne j.isLt true ((L i).coeff 0) q (fun _ hq => .mulR hg hq)⟩
        by_cases hb : b = 0
        · subst b
          rw [add_zero] at hab
          subst k
          obtain ⟨p⟩ := prev i a hk
          rw [mul_comm]
          exact ⟨liftOne i.isLt false ((L j).coeff 0) p (fun _ hp => .mulL hg hp)⟩
        · subst k
          obtain ⟨p⟩ := prev i a (Nat.pos_of_ne_zero ha)
          obtain ⟨q⟩ := prev j b (Nat.pos_of_ne_zero hb)
          exact ⟨fork i.isLt j.isLt p q (fun _ _ hp hq => .split hg hp hq)⟩
      have hs : (∑ d : ↥S, w d) = (L i * L j).coeff k := by
        rw [Polynomial.coeff_mul]
        exact Finset.sum_coe_sort S (fun d : ℕ × ℕ => (L i).coeff d.1 * (L j).coeff d.2)
      change Nonempty (Rep G L t k ((L i * L j).coeff k))
      rw [← hs]
      exact ⟨alternatives (fun d => Classical.choice (hh d))⟩

noncomputable def tagged {V R : Type} [CommSemiring R] :
    MvPolynomial V R →+* Polynomial (MvPolynomial V R) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (fun v => Polynomial.monomial 1 (X v))

def Gate.follows {R V : Type} [CommSemiring R] {t : ℕ} (l : ℕ → MvPolynomial V R) :
    Gate (MvPolynomial V R) t → Prop
  | .input x => ∃ v : V, x = X v ∧ l t = x
  | .scalar c => ∃ r : R, c = C r ∧ l t = c
  | .add i j => l t = l i + l j
  | .mul i j => l t = l i * l j

theorem computes_parse {V R : Type} [CommSemiring R] {p : MvPolynomial V R} {s : ℕ}
    (hp : Computes p s) :
    ∃ (l : ℕ → MvPolynomial V R) (G : ∀ i, Gate (MvPolynomial V R) i),
      (∀ i < s, (G i).follows l) ∧ ∃ t < s, l t = p ∧
        ∀ k, 0 < k → Nonempty (Rep G (fun i => tagged (l i)) t k ((tagged p).coeff k)) := by
  classical
  obtain ⟨l,hl,t,ht,hout⟩ := hp
  let L (i : ℕ) := tagged (l i)
  have hex (i : ℕ) (hi : i < s) : ∃ g : Gate (MvPolynomial V R) i,
      g.follows l ∧ L i = g.homogenize L := by
    rcases hl i hi with ⟨v,hv⟩ | ⟨c,hc⟩ | ⟨a,ha,b,hb,h⟩ | ⟨a,ha,b,hb,h⟩
    · exact ⟨.input (X v), ⟨v,rfl,hv⟩, by simp [L,hv,tagged,Gate.homogenize]⟩
    · exact ⟨.scalar (C c), ⟨c,rfl,hc⟩, by simp [L,hc,tagged,Gate.homogenize]⟩
    · exact ⟨.add ⟨a,ha⟩ ⟨b,hb⟩, h, by simp [L,h,Gate.homogenize]⟩
    · exact ⟨.mul ⟨a,ha⟩ ⟨b,hb⟩, h, by simp [L,h,Gate.homogenize]⟩
  let G (i : ℕ) : Gate (MvPolynomial V R) i :=
    if hi : i < s then Classical.choose (hex i hi) else .scalar 0
  have hG (i : ℕ) (hi : i < s) : (G i).follows l ∧ L i = (G i).homogenize L := by
    simpa only [G, dif_pos hi] using Classical.choose_spec (hex i hi)
  refine ⟨l,G,(fun i hi => (hG i hi).1),t,ht,hout,?_⟩
  rw [← hout]
  exact positive_expansion (fun i hi => (hG i hi).2) t ht

def pick (x z : A) : Bool → Tree A 2 1
  | false => .unary (i := 0) (by decide) false 1 (.tip (by decide) x)
  | true => .unary (i := 1) (by decide) true 1 (.tip (by decide) z)

def squareTree (x z : A) (c : Bool × Bool) : Tree A 3 2 :=
  .binary (a := 1) (b := 1) (by decide) (by decide) (pick x z c.1) (pick x z c.2)

theorem mixed_count :
    (Finset.univ.filter (fun c : Bool × Bool => c.1 ≠ c.2)).card = 2 := by decide

theorem mixed_weight (x z : A) :
    (∑ c : Bool × Bool, if c.1 ≠ c.2 then wt (squareTree x z c) else 0) =
      x*z + x*z := by
  simp [Fintype.sum_prod_type, squareTree, pick, wt, mul_comm]

theorem square_weight (x z : A) :
    (∑ c : Bool × Bool, wt (squareTree x z c)) = (x+z)^2 := by
  simp [Fintype.sum_prod_type, squareTree, pick, wt]
  ring

end LayerParse

namespace OctClause

abbrev Bits := Bool × Bool
abbrev Formula (n m : ℕ) := Fin m → Fin 3 → Fin n × Bool
abbrev Sel (n m : ℕ) := (Fin n → Bits) × (Fin m → Bits)
abbrev Item (n m : ℕ) := (Fin n × Bool) ⊕ (Fin m × Bool)

def bit : Bool → ℕ
  | false => 0
  | true => 1

def variableDigit (p : Bits) := bit p.1 + bit p.2
def choice (b : Bool) : Bits := (b, !b)
def slack (p : Bits) := bit p.1 + 2 * bit p.2

theorem variable_bound (p : Bits) : variableDigit p < 8 := by
  obtain ⟨a,b⟩ := p
  cases a <;> cases b <;> decide

theorem variable_exact (p : Bits) : variableDigit p = 1 ↔ p = choice p.1 := by
  obtain ⟨a,b⟩ := p
  cases a <;> cases b <;> decide

theorem choice_digit (b : Bool) : variableDigit (choice b) = 1 := by
  cases b <;> decide

theorem slack_bound (p : Bits) : slack p ≤ 3 := by
  obtain ⟨a,b⟩ := p
  cases a <;> cases b <;> decide

def hit {n : ℕ} (v : Fin n → Bits) (l : Fin n × Bool) :=
  bit (if l.2 then (v l.1).1 else (v l.1).2)

def hits {n : ℕ} (c : Fin 3 → Fin n × Bool) (v : Fin n → Bits) :=
  hit v (c 0) + hit v (c 1) + hit v (c 2)

theorem hits_le {n : ℕ} (c : Fin 3 → Fin n × Bool) (v : Fin n → Bits) :
    hits c v ≤ 3 := by
  have hh (l : Fin n × Bool) : hit v l ≤ 1 := by
    unfold hit
    cases (if l.2 then (v l.1).1 else (v l.1).2) <;> decide
  unfold hits
  have := hh (c 0)
  have := hh (c 1)
  have := hh (c 2)
  omega

def completion : ℕ → Bits
  | 1 => (true, true)
  | 2 => (false, true)
  | _ => (true, false)

theorem clause_exact (h : ℕ) (hh : h ≤ 3) (p : Bits) :
    h + slack p = 4 ↔ 0 < h ∧ p = completion h := by
  obtain ⟨a,b⟩ := p
  interval_cases h <;> cases a <;> cases b <;> decide

def pack : {n : ℕ} → (Fin n → ℕ) → ℕ → ℕ
  | 0, _, z => z
  | n+1, a, z => a 0 + 8 * pack (fun i : Fin n => a i.succ) z

theorem pack_inj {n : ℕ} : ∀ (a b : Fin n → ℕ) (u v : ℕ),
    (∀ i, a i < 8) → (∀ i, b i < 8) →
    pack a u = pack b v → a = b ∧ u = v := by
  induction n with
  | zero =>
    intro a b u v _ _ h
    exact ⟨funext (fun i => Fin.elim0 i), h⟩
  | succ n ih =>
    intro a b u v ha hb h
    let x := pack (fun i : Fin n => a i.succ) u
    let y := pack (fun i : Fin n => b i.succ) v
    change a 0 + 8*x = b 0 + 8*y at h
    have ha0 := ha 0
    have hb0 := hb 0
    have ht : x = y := by omega
    have h0 : a 0 = b 0 := by omega
    obtain ⟨hs,hu⟩ := ih _ _ u v (fun i => ha i.succ) (fun i => hb i.succ) ht
    exact ⟨funext (Fin.cases h0 (fun i => congrFun hs i)), hu⟩

def exponent {n m : ℕ} (C : Formula n m) (s : Sel n m) :=
  pack (fun i => variableDigit (s.1 i)) (pack (fun j => hits (C j) s.1 + slack (s.2 j)) 0)

def target (n m : ℕ) := pack (fun _ : Fin n => 1) (pack (fun _ : Fin m => 4) 0)

def good {n m : ℕ} (C : Formula n m) (a : Fin n → Bool) :=
  ∀ j, 0 < hits (C j) (fun i => choice (a i))

def read {n m : ℕ} (s : Sel n m) : Fin n → Bool := fun i => (s.1 i).1

def fill {n m : ℕ} (C : Formula n m) (a : Fin n → Bool) : Sel n m :=
  (fun i => choice (a i), fun j => completion (hits (C j) (fun i => choice (a i))))

theorem fill_eq {n m : ℕ} (C : Formula n m) (a : Fin n → Bool) (ha : good C a) :
    exponent C (fill C a) = target n m := by
  have hv : (fun i => variableDigit (choice (a i))) = (fun _ : Fin n => 1) :=
    funext fun i => choice_digit (a i)
  have hc : (fun j => hits (C j) (fun i => choice (a i)) +
      slack (completion (hits (C j) (fun i => choice (a i))))) = (fun _ : Fin m => 4) :=
    funext fun j => (clause_exact _ (hits_le _ _) _).2 ⟨ha j,rfl⟩
  unfold exponent target fill
  simp only [hv,hc]

theorem decode {n m : ℕ} (C : Formula n m) (s : Sel n m)
    (h : exponent C s = target n m) : good C (read s) ∧ s = fill C (read s) := by
  obtain ⟨hv,hc⟩ := pack_inj (fun i => variableDigit (s.1 i)) (fun _ => 1) _ _
    (fun i => variable_bound (s.1 i)) (fun _ => by decide) h
  have hb (j : Fin m) : hits (C j) s.1 + slack (s.2 j) < 8 := by
    have := hits_le (C j) s.1
    have := slack_bound (s.2 j)
    omega
  obtain ⟨hd,_⟩ := pack_inj _ (fun _ => 4) 0 0 hb (fun _ => by decide) hc
  have hvar : s.1 = fun i => choice (read s i) :=
    funext fun i => (variable_exact _).1 (congrFun hv i)
  have hcl (j : Fin m) := (clause_exact _ (hits_le (C j) s.1) (s.2 j)).1 (congrFun hd j)
  refine ⟨fun j => ?_, Prod.ext hvar (funext fun j => ?_)⟩
  · rw [← hvar]
    exact (hcl j).1
  · change s.2 j = completion (hits (C j) (fun i => choice (read s i)))
    rw [← hvar]
    exact (hcl j).2

def bij {n m : ℕ} (C : Formula n m) :
    {s : Sel n m // exponent C s = target n m} ≃ {a : Fin n → Bool // good C a} where
  toFun s := ⟨read s.1, (decode C s.1 s.2).1⟩
  invFun a := ⟨fill C a.1, fill_eq C a.1 a.2⟩
  left_inv s := Subtype.ext (decode C s.1 s.2).2.symm
  right_inv _ := Subtype.ext rfl

def pickItem {n m : ℕ} (s : Sel n m) : Item n m → Bool
  | .inl (i,true) => (s.1 i).1
  | .inl (i,false) => (s.1 i).2
  | .inr (j,false) => (s.2 j).1
  | .inr (j,true) => (s.2 j).2

def unpack {n m : ℕ} (s : Item n m → Bool) : Sel n m :=
  (fun i => (s (.inl (i,true)), s (.inl (i,false))),
   fun j => (s (.inr (j,false)), s (.inr (j,true))))

def itemEquiv (n m : ℕ) : Sel n m ≃ (Item n m → Bool) where
  toFun := pickItem
  invFun := unpack
  left_inv _ := rfl
  right_inv s := by
    funext x
    rcases x with ⟨i,b⟩ | ⟨j,b⟩ <;> cases b <;> rfl

theorem pack_zero (n : ℕ) : pack (0 : Fin n → ℕ) 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => change 0 + 8 * pack (0 : Fin n → ℕ) 0 = 0; simp [ih]

theorem pack_add {n : ℕ} (a b : Fin n → ℕ) (x y : ℕ) :
    pack (a+b) (x+y) = pack a x + pack b y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change a 0 + b 0 + 8 * pack ((fun i : Fin n => a i.succ) + (fun i => b i.succ)) (x+y) =
      a 0 + 8 * pack (fun i : Fin n => a i.succ) x + (b 0 + 8 * pack (fun i : Fin n => b i.succ) y)
    rw [ih]
    omega

def vrow {n m : ℕ} (u : Item n m → ℕ) (i : Fin n) :=
  u (.inl (i,true)) + u (.inl (i,false))

def crow {n m : ℕ} (C : Formula n m) (u : Item n m → ℕ) (j : Fin m) :=
  (u (.inl (C j 0)) + u (.inl (C j 1)) + u (.inl (C j 2))) +
  (u (.inr (j,false)) + 2*u (.inr (j,true)))

def score {n m : ℕ} (C : Formula n m) : (Item n m → ℕ) →+ ℕ where
  toFun u := pack (vrow u) (pack (crow C u) 0)
  map_zero' := by
    have hv : vrow (0 : Item n m → ℕ) = 0 := by funext i; simp [vrow]
    have hc : crow C 0 = 0 := by funext j; simp [crow]
    change pack (vrow (0 : Item n m → ℕ)) (pack (crow C 0) 0) = 0
    rw [hv,hc,pack_zero,pack_zero]
  map_add' := by
    intro u v
    have hv : vrow (u+v) = vrow u + vrow v := by
      funext i
      simp only [vrow, Pi.add_apply]
      omega
    have hc : crow C (u+v) = crow C u + crow C v := by
      funext j
      simp only [crow, Pi.add_apply]
      omega
    change pack (vrow (u+v)) (pack (crow C (u+v)) 0) =
      pack (vrow u) (pack (crow C u) 0) + pack (vrow v) (pack (crow C v) 0)
    rw [hv,hc,show pack (crow C u + crow C v) 0 = _ from pack_add (crow C u) (crow C v) 0 0,
      pack_add]

def basis {n m : ℕ} (i j : Item n m) : ℕ := if j = i then 1 else 0

def cost {I : Type} [Fintype I] (D : I → ℕ) (s : I → Bool) :=
  ∑ i, if s i then D i else 0

theorem cost_exact {n m : ℕ} (C : Formula n m) (s : Item n m → Bool) :
    cost (fun i => score C (basis i)) s = exponent C (unpack s) := by
  classical
  have hf : (fun i => bit (s i)) =
      ∑ i, if s i then basis i else (0 : Item n m → ℕ) := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · cases h : s j <;> simp [h,bit,basis]
    · intro i _ hij
      cases h : s i <;> simp [h,basis,Ne.symm hij]
    · simp
  have hs : score C (fun i => bit (s i)) = cost (fun i => score C (basis i)) s := by
    rw [hf,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    cases h : s i <;> simp [h]
  have hl (l : Fin n × Bool) : hit (unpack s).1 l = bit (s (.inl l)) := by
    rcases l with ⟨i,b⟩
    cases b <;> rfl
  have hc : crow C (fun i => bit (s i)) = fun j => hits (C j) (unpack s).1 + slack ((unpack s).2 j) := by
    funext j
    simp only [crow,hits,hl]
    rfl
  rw [← hs]
  change pack (vrow (fun i => bit (s i))) (pack (crow C (fun i => bit (s i))) 0) = _
  rw [hc]
  rfl

variable {I A : Type} [CommSemiring A]

theorem prod_monomials (S : Finset I) (D : I → ℕ) (W : I → A) :
    (∏ i ∈ S, Polynomial.monomial (D i) (W i)) =
      Polynomial.monomial (∑ i ∈ S, D i) (∏ i ∈ S, W i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi, ih, Polynomial.monomial_mul_monomial]

def weight [Fintype I] (W : I → A) (s : I → Bool) := ∏ i, if s i then W i else 1

open Classical in
theorem binomial_coeff [Fintype I] (D : I → ℕ) (W : I → A) (k : ℕ) :
    (∏ i, (1 + Polynomial.monomial (D i) (W i))).coeff k =
      ∑ s : I → Bool, if cost D s = k then weight W s else 0 := by
  classical
  let item (i : I) (b : Bool) : Polynomial A :=
    Polynomial.monomial (if b then D i else 0) (if b then W i else 1)
  have he : (∏ i, (1 + Polynomial.monomial (D i) (W i))) =
      ∑ s : I → Bool, Polynomial.monomial (cost D s) (weight W s) := by
    calc
      _ = ∏ i, ∑ b : Bool, item i b := by simp [item, add_comm]
      _ = ∑ s : I → Bool, ∏ i, item i (s i) := Fintype.prod_sum _
      _ = _ := Finset.sum_congr rfl fun s _ => prod_monomials _ _ _
  rw [he]
  calc
    _ = ∑ s : I → Bool, (Polynomial.monomial (cost D s) (weight W s)).coeff k := by simp
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      by_cases h : cost D s = k <;> simp [Polynomial.coeff_monomial, h]

open Classical in
theorem weighted_clause_coefficient {n m : ℕ} (C : Formula n m) (W : Item n m → A) :
    (∏ i, (1 + Polynomial.monomial (score C (basis i)) (W i))).coeff (target n m) =
      ∑ a : {a : Fin n → Bool // good C a}, weight W (pickItem (fill C a.1)) := by
  classical
  let D (i : Item n m) := score C (basis i)
  let B := itemEquiv n m
  rw [binomial_coeff]
  calc
    _ = ∑ s : Sel n m, if cost D (B s) = target n m then weight W (B s) else 0 :=
      (B.sum_comp (fun b => if cost D b = target n m then weight W b else 0)).symm
    _ = ∑ s : Sel n m, if exponent C s = target n m then weight W (B s) else 0 := by
      apply Finset.sum_congr rfl
      intro s _
      have hs := cost_exact C (B s)
      change cost D (B s) = exponent C (B.symm (B s)) at hs
      rw [B.symm_apply_apply] at hs
      rw [hs]
    _ = ∑ s : {s : Sel n m // exponent C s = target n m}, weight W (B s.1) := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype _ (fun s => by simp) _
    _ = _ := ((bij C).symm.sum_comp (fun s => weight W (B s.1))).symm

end OctClause



end Problem
