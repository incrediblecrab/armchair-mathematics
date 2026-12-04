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

section Truncation
variable {R V : Type} [CommSemiring R]

theorem trLayer_X (v : V) (k : ℕ) :
    homogeneousComponent k (X v : MvPolynomial V R) = if k = 1 then X v else 0 := by
  classical
  ext m
  rw [coeff_homogeneousComponent]
  by_cases hm : m = Finsupp.single v 1
  · subst m
    by_cases hk : k = 1 <;> simp [hk, Ne.symm, coeff_X]
  · by_cases hk : k = 1 <;> simp [hk, coeff_X, Ne.symm hm]

theorem trLayer_C (a : R) (k : ℕ) :
    homogeneousComponent k (C a : MvPolynomial V R) = if k = 0 then C a else 0 := by
  classical
  ext m
  rw [coeff_homogeneousComponent]
  by_cases hm : m = 0
  · subst m
    by_cases hk : k = 0 <;> simp [hk, Ne.symm, coeff_C]
  · by_cases hk : k = 0 <;> simp [hk, coeff_C, Ne.symm hm]

theorem trLayer_mul (p q : MvPolynomial V R) (k : ℕ) :
    homogeneousComponent k (p*q) = ∑ i ∈ Finset.range (k+1),
      homogeneousComponent i p * homogeneousComponent (k-i) q := by
  classical
  ext m
  rw [coeff_homogeneousComponent, coeff_mul, coeff_sum]
  simp_rw [coeff_mul]
  rw [Finset.sum_comm]
  have deg {ab : (V →₀ ℕ) × (V →₀ ℕ)}
      (h : ab ∈ Finset.HasAntidiagonal.antidiagonal m) :
      Finsupp.degree ab.1 + Finsupp.degree ab.2 = Finsupp.degree m := by
    have hab : ab.1 + ab.2 = m := by simpa using h
    simpa using congrArg (fun a : V →₀ ℕ => Finsupp.degree a) hab
  by_cases hk : Finsupp.degree m = k
  · rw [if_pos hk]
    apply Finset.sum_congr rfl
    intro ab hab
    have hh := (deg hab).trans hk
    symm
    rw [Finset.sum_eq_single (Finsupp.degree ab.1)]
    · have hsub : Finsupp.degree ab.2 = k - Finsupp.degree ab.1 := by omega
      simp [coeff_homogeneousComponent, hsub]
    · intro i _ hi
      simp [coeff_homogeneousComponent, Ne.symm hi]
    · intro hn
      simp only [Finset.mem_range] at hn
      omega
  · rw [if_neg hk]
    symm
    apply Finset.sum_eq_zero
    intro ab hab
    have hh := deg hab
    apply Finset.sum_eq_zero
    intro i hi
    have hir := Finset.mem_range.mp hi
    by_cases ha : Finsupp.degree ab.1 = i
    · have hb : Finsupp.degree ab.2 ≠ k-i := by omega
      simp [coeff_homogeneousComponent, hb]
    · simp [coeff_homogeneousComponent, ha]

end Truncation

abbrev TrNode (R V : Type) [CommSemiring R] := ℕ × MvPolynomial V R

inductive TrOp {R V : Type} [CommSemiring R] (strict : Bool) (S : TrNode R V → Prop) :
    TrNode R V → Prop where
  | var (v : V) : TrOp strict S (1, X v)
  | scalar (a : R) : TrOp strict S (0, C a)
  | zero (k : ℕ) : TrOp strict S (k, 0)
  | plus {k : ℕ} {p q} : S (k,p) → S (k,q) → TrOp strict S (k,p+q)
  | times {i j : ℕ} {p q} : S (i,p) → S (j,q) → TrOp strict S (i+j,p*q)
  | mixed {i j : ℕ} {p q} : strict = false → S (i,p) → S (j,q) → TrOp strict S (0,p+q)

theorem TrOp.lift {R V : Type} [CommSemiring R] {b b' : Bool} {S T : TrNode R V → Prop}
    (h : ∀ z, S z → T z) (hm : b = false → b' = false) {z} (hz : TrOp b S z) :
    TrOp b' T z := by
  cases hz with
  | var v => exact .var v
  | scalar a => exact .scalar a
  | zero k => exact .zero k
  | plus hp hq => exact .plus (h _ hp) (h _ hq)
  | times hp hq => exact .times (h _ hp) (h _ hq)
  | mixed he hp hq => exact .mixed (hm he) (h _ hp) (h _ hq)

def trSeen {A : Type} (l : ℕ → A) (s : ℕ) (z : A) : Prop := ∃ i < s, l i = z

structure TrCirc (R V : Type) [CommSemiring R] (strict : Bool) where
  size : ℕ
  gate : ℕ → TrNode R V
  valid : ∀ i < size, TrOp strict (trSeen gate i) (gate i)

namespace TrCirc
variable {R V : Type} [CommSemiring R] {b : Bool}

abbrev Has (c : TrCirc R V b) := trSeen c.gate c.size
def Keeps (c a : TrCirc R V b) := ∀ z, c.Has z → a.Has z

def loose (c : TrCirc R V true) : TrCirc R V false :=
  ⟨c.size, c.gate, fun i hi => (c.valid i hi).lift (fun _ h => h) (fun _ => rfl)⟩

theorem emit (c : TrCirc R V b) {z : TrNode R V} (hz : TrOp b c.Has z) :
    ∃ a : TrCirc R V b, a.size = c.size + 1 ∧ c.Keeps a ∧ a.Has z := by
  let l := fun i => if i < c.size then c.gate i else z
  have keep (i : ℕ) (hi : i ≤ c.size) (w : TrNode R V)
      (hw : trSeen c.gate i w) : trSeen l i w := by
    obtain ⟨j, hj, hjw⟩ := hw
    exact ⟨j, hj, by simpa [l, lt_of_lt_of_le hj hi] using hjw⟩
  have ok : ∀ i < c.size + 1, TrOp b (trSeen l i) (l i) := by
    intro i hi
    by_cases h : i < c.size
    · simpa [l, h] using (c.valid i h).lift (keep i h.le) id
    · obtain rfl : i = c.size := by omega
      simpa [l] using hz.lift (keep c.size le_rfl) id
  refine ⟨⟨c.size + 1, l, ok⟩, rfl, ?_, ?_⟩
  · intro w hw
    obtain ⟨j, hj, he⟩ := keep c.size le_rfl w hw
    exact ⟨j, Nat.lt_succ_of_lt hj, he⟩
  · exact ⟨c.size, Nat.lt_succ_self _, by simp [l]⟩

theorem dot (c : TrCirc R V b) (x y : ℕ → MvPolynomial V R) (k t : ℕ) (ht : t ≤ k)
    (h : ∀ i ≤ t, c.Has (i,x i) ∧ c.Has (k-i,y i)) :
    ∃ a : TrCirc R V b, a.size = c.size + (2*t+1) ∧ c.Keeps a ∧
      a.Has (k, ∑ i ∈ Finset.range (t+1), x i * y i) := by
  have term (a : TrCirc R V b) (i : ℕ) (hi : i ≤ k)
      (hx : a.Has (i,x i)) (hy : a.Has (k-i,y i)) :
      TrOp b a.Has (k,x i * y i) := by
    have he : i + (k-i) = k := by omega
    simpa only [he] using (TrOp.times (strict := b) (S := a.Has) hx hy)
  induction t with
  | zero =>
    obtain ⟨hx, hy⟩ := h 0 le_rfl
    simpa using c.emit (term c 0 ht hx hy)
  | succ t ih =>
    obtain ⟨a, ha, hca, hout⟩ := ih (by omega) (fun i hi => h i (by omega))
    obtain ⟨hx, hy⟩ := h (t+1) le_rfl
    obtain ⟨u, hu, hau, hprod⟩ := a.emit (term a (t+1) ht (hca _ hx) (hca _ hy))
    obtain ⟨z, hz, huz, hsum⟩ := u.emit (TrOp.plus (hau _ hout) hprod)
    refine ⟨z, by omega, fun w hw => huz _ (hau _ (hca w hw)), ?_⟩
    rwa [Finset.sum_range_succ]

theorem layers (c : TrCirc R V b) (p : ℕ → MvPolynomial V R) (d : ℕ)
    (step : ∀ k ≤ d, ∀ a : TrCirc R V b, c.Keeps a →
      ∃ u : TrCirc R V b, u.size ≤ a.size + (2*k+1) ∧ a.Keeps u ∧ u.Has (k,p k)) :
    ∃ u : TrCirc R V b, u.size ≤ c.size + (d+1)^2 ∧ c.Keeps u ∧
      ∀ k ≤ d, u.Has (k,p k) := by
  induction d with
  | zero =>
    obtain ⟨u, hu, hcu, hout⟩ := step 0 le_rfl c (fun _ h => h)
    refine ⟨u, by simpa using hu, hcu, ?_⟩
    intro k hk
    obtain rfl : k = 0 := by omega
    exact hout
  | succ d ih =>
    obtain ⟨a, ha, hca, hold⟩ := ih (fun k hk => step k (by omega))
    obtain ⟨u, hu, hau, hout⟩ := step (d+1) le_rfl a hca
    refine ⟨u, ?_, fun w hw => hau _ (hca w hw), ?_⟩
    · calc
        u.size ≤ a.size + (2*(d+1)+1) := hu
        _ ≤ (c.size+(d+1)^2) + (2*(d+1)+1) := Nat.add_le_add_right ha _
        _ = c.size + (d.succ+1)^2 := by simp only [Nat.succ_eq_add_one]; ring
    · intro k hk
      by_cases h : k ≤ d
      · exact hau _ (hold k h)
      · obtain rfl : k = d+1 := by omega
        exact hout

theorem collect (c : TrCirc R V false) (p : ℕ → MvPolynomial V R) (d : ℕ)
    (h : ∀ k ≤ d, c.Has (k,p k)) :
    ∃ a : TrCirc R V false, a.size = c.size + d ∧ c.Keeps a ∧
      a.Has (0, ∑ i ∈ Finset.range (d+1), p i) := by
  induction d with
  | zero => exact ⟨c, by simp, fun _ hx => hx, by simpa using h 0 le_rfl⟩
  | succ d ih =>
    obtain ⟨a, ha, hca, hout⟩ := ih (fun k hk => h k (by omega))
    obtain ⟨u, hu, hau, ht⟩ := a.emit (TrOp.mixed rfl hout (hca _ (h (d+1) le_rfl)))
    refine ⟨u, by omega, fun w hw => hau _ (hca w hw), ?_⟩
    rwa [Finset.sum_range_succ]

theorem finish (c : TrCirc R V b) {s k : ℕ} (hs : c.size ≤ s)
    {p : MvPolynomial V R} (hp : c.Has (k,p)) : Computes p s := by
  let l := fun i => if i < c.size then (c.gate i).2 else 0
  have seen {i : ℕ} (hi : i ≤ c.size) {z : TrNode R V}
      (hz : trSeen c.gate i z) : trSeen l i z.2 := by
    obtain ⟨j, hj, he⟩ := hz
    exact ⟨j, hj, by simp [l, lt_of_lt_of_le hj hi, he]⟩
  refine ⟨l, ?_, ?_⟩
  · intro i _
    by_cases hi : i < c.size
    · rw [show l i = (c.gate i).2 by simp [l, hi]]
      have op := c.valid i hi
      generalize he : c.gate i = z at op ⊢
      cases op with
      | var v => exact Or.inl ⟨v, rfl⟩
      | scalar a => exact Or.inr (Or.inl ⟨a, rfl⟩)
      | zero k => exact Or.inr (Or.inl ⟨0, by simp⟩)
      | plus hx hy | mixed _ hx hy =>
        obtain ⟨j, hj, ej⟩ := seen hi.le hx
        obtain ⟨t, ht, et⟩ := seen hi.le hy
        exact Or.inr (Or.inr (Or.inl ⟨j, hj, t, ht, by rw [ej, et]⟩))
      | times hx hy =>
        obtain ⟨j, hj, ej⟩ := seen hi.le hx
        obtain ⟨t, ht, et⟩ := seen hi.le hy
        exact Or.inr (Or.inr (Or.inr ⟨j, hj, t, ht, by rw [ej, et]⟩))
    · exact Or.inr (Or.inl ⟨0, by simp [l, hi]⟩)
  · obtain ⟨i, hi, he⟩ := seen le_rfl hp
    exact ⟨i, lt_of_lt_of_le hi hs, he⟩

end TrCirc

theorem tr_labelled {R V : Type} [CommSemiring R] {q : MvPolynomial V R} {s : ℕ}
    (hq : Computes q s) (d : ℕ) :
    ∃ c : TrCirc R V true, c.size ≤ s*(d+1)^2 ∧
      ∀ k ≤ d, c.Has (k, homogeneousComponent k q) := by
  obtain ⟨l, hl, o, ho, he⟩ := hq
  have build (t : ℕ) (ht : t ≤ s) : ∃ c : TrCirc R V true, c.size ≤ t*(d+1)^2 ∧
      ∀ i < t, ∀ k ≤ d, c.Has (k, homogeneousComponent k (l i)) := by
    induction t with
    | zero =>
      let c : TrCirc R V true := ⟨0, fun _ => (0,0), fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
      exact ⟨c, by simp [c], fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ t ih =>
      obtain ⟨c, hc, prev⟩ := ih (by omega)
      have step (k : ℕ) (hk : k ≤ d) (a : TrCirc R V true) (hca : c.Keeps a) :
          ∃ u : TrCirc R V true, u.size ≤ a.size+(2*k+1) ∧ a.Keeps u ∧
            u.Has (k,homogeneousComponent k (l t)) := by
        have one {w : MvPolynomial V R} (op : TrOp true a.Has (k,w)) :
            ∃ u : TrCirc R V true, u.size ≤ a.size+(2*k+1) ∧ a.Keeps u ∧ u.Has (k,w) := by
          obtain ⟨u, hu, hau, hn⟩ := a.emit op
          exact ⟨u, by omega, hau, hn⟩
        rcases hl t (by omega) with ⟨v, hv⟩ | ⟨b, hb⟩ | ⟨i, hi, j, hj, hsum⟩ |
            ⟨i, hi, j, hj, hprod⟩
        · apply one
          rw [hv, trLayer_X]
          split_ifs with h
          · subst k; exact .var v
          · exact .zero k
        · apply one
          rw [hb, trLayer_C]
          split_ifs with h
          · subst k; exact .scalar b
          · exact .zero k
        · apply one
          rw [hsum, map_add]
          exact .plus (hca _ (prev i hi k hk)) (hca _ (prev j hj k hk))
        · rw [hprod, trLayer_mul]
          obtain ⟨u, hu, hau, hn⟩ := a.dot (fun m => homogeneousComponent m (l i))
            (fun m => homogeneousComponent (k-m) (l j)) k k le_rfl
            (fun m hm => ⟨hca _ (prev i hi m (hm.trans hk)),
              hca _ (prev j hj (k-m) ((Nat.sub_le _ _).trans hk))⟩)
          exact ⟨u, hu.le, hau, hn⟩
      obtain ⟨u, hu, hcu, hn⟩ := c.layers (fun k => homogeneousComponent k (l t)) d step
      refine ⟨u, ?_, ?_⟩
      · rw [Nat.succ_mul]
        exact hu.trans (Nat.add_le_add_right hc _)
      · intro i hi k hk
        by_cases hit : i < t
        · exact hcu _ (prev i hit k hk)
        · obtain rfl : i = t := by omega
          exact hn k hk
  obtain ⟨c, hc, h⟩ := build s le_rfl
  exact ⟨c, hc, fun k hk => he ▸ h o ho k hk⟩

theorem computes_of_agree_through {R V : Type} [CommSemiring R]
    {p q : MvPolynomial V R} {s d : ℕ} (hq : Computes q s) (hd : p.totalDegree ≤ d)
    (agree : ∀ m : V →₀ ℕ, Finsupp.degree m ≤ d → q.coeff m = p.coeff m) :
    Computes p (s*(d+1)^2+d) := by
  classical
  obtain ⟨c, hc, hl⟩ := tr_labelled hq d
  have layer (k : ℕ) (hk : k ≤ d) : homogeneousComponent k q = homogeneousComponent k p := by
    ext m
    simp only [coeff_homogeneousComponent]
    split_ifs with hm
    · exact agree m (hm.trans_le hk)
    · rfl
  obtain ⟨a, ha, _, hout⟩ := c.loose.collect (fun k => homogeneousComponent k p) p.totalDegree
    (fun k hk => (layer k (hk.trans hd)) ▸ hl k (hk.trans hd))
  rw [sum_homogeneousComponent] at hout
  apply a.finish _ hout
  change a.size = c.size + p.totalDegree at ha
  exact ha.le.trans (Nat.add_le_add hc hd)



end Problem
