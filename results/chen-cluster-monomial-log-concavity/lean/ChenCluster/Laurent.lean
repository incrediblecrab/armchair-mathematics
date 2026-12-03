import ChenCluster.Statement

/-!
# Laurent polynomials in seven variables as lists, with their meaning in ℱ

A Laurent polynomial is a list of (exponent, coefficient) pairs, exponents being lists of seven
integers; `ev` sends it to ℱ = ℚ(x₁, …, x₇). The operations `mulLP`, `powLP`, `normLP` and the
coefficient function `coeffOf` are computable, so the kernel can run them, and each comes with a
lemma relating it to ℱ.
-/

namespace ChenCluster

open MvPolynomial

abbrev Exp := List ℤ
abbrev LP := List (Exp × ℤ)

def addE (a b : Exp) : Exp := List.ofFn (fun i : Fin 7 => a.getD i 0 + b.getD i 0)
def subE (a b : Exp) : Exp := List.ofFn (fun i : Fin 7 => a.getD i 0 - b.getD i 0)

def mulLP (p q : LP) : LP := p.flatMap (fun x => q.map (fun y => (addE x.1 y.1, x.2 * y.2)))

def coeffOf (p : LP) (a : Exp) : ℤ := ((p.filter (fun x => decide (x.1 = a))).map (·.2)).sum

def zeroE : Exp := [0, 0, 0, 0, 0, 0, 0]
def oneLP : LP := [(zeroE, 1)]

def powLP (p : LP) : ℕ → LP
  | 0 => oneLP
  | k + 1 => mulLP p (powLP p k)

def keys (p : LP) : List Exp := (p.map (·.1)).dedup

def normLP (p : LP) : LP := (keys p).map (fun a => (a, coeffOf p a))

def eqLP (p q : LP) : Bool := (keys p ++ keys q).all (fun a => decide (coeffOf p a = coeffOf q a))

/-- Every exponent has seven entries. -/
def WF (p : LP) : Prop := ∀ x ∈ p, x.1.length = 7

def wfB (p : LP) : Bool := p.all (fun x => x.1.length == 7)

def toFun (a : Exp) : Fin 7 → ℤ := fun i => a.getD i 0

noncomputable def ev (p : LP) : Fn 7 := (p.map (fun x => (x.2 : Fn 7) * lmon (toFun x.1))).sum

/-! ### Basic facts -/

theorem wfB_iff (p : LP) : wfB p = true ↔ WF p := by
  simp [wfB, WF, List.all_eq_true]

theorem X_ne (i : Fin 7) : algebraMap (MvPolynomial (Fin 7) ℚ) (Fn 7) (X i) ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (X_ne_zero i)

theorem lmon_add (α β : Fin 7 → ℤ) : lmon (α + β) = lmon α * lmon β := by
  unfold lmon
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Pi.add_apply, zpow_add₀ (X_ne i)]

theorem lmon_zero : lmon (0 : Fin 7 → ℤ) = 1 := by simp [lmon]

theorem length_addE (a b : Exp) : (addE a b).length = 7 := by simp [addE]

theorem length_subE (a b : Exp) : (subE a b).length = 7 := by simp [subE]

theorem getD_addE (a b : Exp) (i : ℕ) (hi : i < 7) :
    (addE a b).getD i 0 = a.getD i 0 + b.getD i 0 := by
  rw [List.getD_eq_getElem _ _ (by rw [length_addE]; exact hi)]
  unfold addE
  rw [List.getElem_ofFn]

theorem getD_subE (a b : Exp) (i : ℕ) (hi : i < 7) :
    (subE a b).getD i 0 = a.getD i 0 - b.getD i 0 := by
  rw [List.getD_eq_getElem _ _ (by rw [length_subE]; exact hi)]
  unfold subE
  rw [List.getElem_ofFn]

theorem toFun_addE (a b : Exp) : toFun (addE a b) = toFun a + toFun b := by
  funext i
  exact getD_addE a b i i.isLt

theorem ext7 {a b : Exp} (ha : a.length = 7) (hb : b.length = 7)
    (h : ∀ i < 7, a.getD i 0 = b.getD i 0) : a = b := by
  apply List.ext_getElem (by rw [ha, hb])
  intro i h1 h2
  have := h i (by omega)
  rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this

theorem addE_eq_iff {x y a : Exp} (hy : y.length = 7) (ha : a.length = 7) :
    addE x y = a ↔ y = subE a x := by
  constructor
  · rintro rfl
    apply ext7 hy (length_subE _ _)
    intro i hi
    rw [getD_subE _ _ i hi, getD_addE _ _ i hi]
    ring
  · rintro rfl
    apply ext7 (length_addE _ _) ha
    intro i hi
    rw [getD_addE _ _ i hi, getD_subE _ _ i hi]
    ring

theorem WF_mulLP (p q : LP) : WF (mulLP p q) := by
  intro z hz
  simp only [mulLP, List.mem_flatMap, List.mem_map] at hz
  obtain ⟨x, _, y, _, rfl⟩ := hz
  exact length_addE _ _

theorem WF_oneLP : WF oneLP := by
  intro x hx
  simp [oneLP] at hx
  subst hx
  rfl

theorem WF_powLP (p : LP) : ∀ k, WF (powLP p k)
  | 0 => WF_oneLP
  | k + 1 => WF_mulLP _ _

/-! ### `ev` is multiplicative -/

theorem ev_nil : ev [] = 0 := by simp [ev]

theorem ev_cons (x : Exp × ℤ) (p : LP) : ev (x :: p) = (x.2 : Fn 7) * lmon (toFun x.1) + ev p := by
  simp [ev]

theorem ev_append (p q : LP) : ev (p ++ q) = ev p + ev q := by
  simp [ev, List.map_append, List.sum_append]

theorem ev_shiftMul (x : Exp × ℤ) (q : LP) :
    ev (q.map (fun y => (addE x.1 y.1, x.2 * y.2))) = (x.2 : Fn 7) * lmon (toFun x.1) * ev q := by
  induction q with
  | nil => simp [ev]
  | cons y q ih =>
    rw [List.map_cons, ev_cons, ev_cons, ih, toFun_addE, lmon_add]
    push_cast
    ring

theorem ev_mulLP (p q : LP) : ev (mulLP p q) = ev p * ev q := by
  induction p with
  | nil => simp [mulLP, ev]
  | cons x p ih =>
    have : mulLP (x :: p) q = q.map (fun y => (addE x.1 y.1, x.2 * y.2)) ++ mulLP p q := by
      simp [mulLP, List.flatMap_cons]
    rw [this, ev_append, ev_shiftMul x q, ih, ev_cons]
    ring

theorem ev_oneLP : ev oneLP = 1 := by
  have : toFun zeroE = 0 := by funext i; fin_cases i <;> rfl
  simp [ev, oneLP, this, lmon_zero]

theorem ev_powLP (p : LP) : ∀ k, ev (powLP p k) = ev p ^ k
  | 0 => by simp [powLP, ev_oneLP]
  | k + 1 => by rw [powLP, ev_mulLP, ev_powLP p k, pow_succ']

/-! ### `ev` through coefficients -/

theorem coeffOf_nil (a : Exp) : coeffOf [] a = 0 := by simp [coeffOf]

theorem coeffOf_cons (x : Exp × ℤ) (p : LP) (a : Exp) :
    coeffOf (x :: p) a = (if x.1 = a then x.2 else 0) + coeffOf p a := by
  unfold coeffOf
  by_cases h : x.1 = a <;> simp [List.filter_cons, h]

theorem ev_eq_sum (p : LP) (S : Finset Exp) (hS : ∀ x ∈ p, x.1 ∈ S) :
    ev p = ∑ a ∈ S, (coeffOf p a : Fn 7) * lmon (toFun a) := by
  induction p with
  | nil => simp [ev, coeffOf_nil]
  | cons x p ih =>
    rw [ev_cons, ih (fun z hz => hS z (List.mem_cons_of_mem _ hz))]
    simp only [coeffOf_cons, Int.cast_add, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single x.1]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · intro h
      exact absurd (hS x List.mem_cons_self) h

theorem mem_keys {p : LP} {x : Exp × ℤ} (hx : x ∈ p) : x.1 ∈ keys p := by
  simp only [keys, List.mem_dedup, List.mem_map]
  exact ⟨x, hx, rfl⟩

theorem ev_eq_of_eqLP {p q : LP} (h : eqLP p q = true) : ev p = ev q := by
  classical
  let S : Finset Exp := (keys p ++ keys q).toFinset
  rw [ev_eq_sum p S (fun x hx => by simp [S, mem_keys hx]),
    ev_eq_sum q S (fun x hx => by simp [S, mem_keys hx])]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  simp only [eqLP, List.all_eq_true, decide_eq_true_eq] at h
  rw [h a (by simpa [S] using ha)]

/-! ### Cluster variables are nonzero: clear denominators and evaluate at 1 -/

def shift30 : Fin 7 → ℤ := fun _ => 30

/-- The polynomial x^30 · p (exponents shifted by 30). -/
noncomputable def polyOf (p : LP) : MvPolynomial (Fin 7) ℚ :=
  (p.map (fun x => (x.2 : MvPolynomial (Fin 7) ℚ) *
    ∏ i, (X i : MvPolynomial (Fin 7) ℚ) ^ (toFun x.1 i + 30).toNat)).sum

theorem lmon_shift (a : Fin 7 → ℤ) (h : ∀ i, -30 ≤ a i) :
    lmon shift30 * lmon a =
      algebraMap (MvPolynomial (Fin 7) ℚ) (Fn 7) (∏ i, (X i : MvPolynomial (Fin 7) ℚ) ^ (a i + 30).toNat) := by
  rw [← lmon_add, map_prod]
  unfold lmon
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [map_pow, ← zpow_natCast, Int.toNat_of_nonneg (by have := h i; omega)]
  simp [shift30, add_comm]

theorem ev_shift (p : LP) (h : ∀ x ∈ p, ∀ i, -30 ≤ toFun x.1 i) :
    lmon shift30 * ev p = algebraMap (MvPolynomial (Fin 7) ℚ) (Fn 7) (polyOf p) := by
  induction p with
  | nil => simp [ev, polyOf]
  | cons x p ih =>
    rw [ev_cons, mul_add, ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]
    simp only [polyOf, List.map_cons, List.sum_cons, map_add, map_mul, map_intCast]
    rw [← lmon_shift _ (h x List.mem_cons_self)]
    ring

theorem eval_polyOf (p : LP) :
    MvPolynomial.eval (fun _ => (1 : ℚ)) (polyOf p) = (((p.map (·.2)).sum : ℤ) : ℚ) := by
  induction p with
  | nil => simp [polyOf]
  | cons x p ih =>
    simp only [polyOf] at ih ⊢
    simp [List.map_cons, List.sum_cons, map_add, ih]

def bndB (p : LP) : Bool := p.all (fun x => (List.finRange 7).all (fun i => decide (-30 ≤ x.1.getD i 0)))

theorem ev_ne_zero (p : LP) (hb : bndB p = true) (hpos : 0 < (p.map (·.2)).sum) : ev p ≠ 0 := by
  intro h0
  have hb' : ∀ x ∈ p, ∀ i, -30 ≤ toFun x.1 i := by
    intro x hx i
    simp only [bndB, List.all_eq_true, decide_eq_true_eq] at hb
    exact hb x hx i (List.mem_finRange i)
  have hs := ev_shift p hb'
  rw [h0, mul_zero] at hs
  have hp : polyOf p = 0 := (IsFractionRing.injective (MvPolynomial (Fin 7) ℚ) (Fn 7))
    (by rw [← hs, map_zero])
  have he := eval_polyOf p
  rw [hp, map_zero] at he
  have h1 : (((p.map (·.2)).sum : ℤ) : ℚ) = 0 := he.symm
  have : (p.map (·.2)).sum = 0 := by exact_mod_cast h1
  omega

/-! ### Coefficients of products, normalisation and truncation -/

theorem coeffOf_append (p q : LP) (a : Exp) : coeffOf (p ++ q) a = coeffOf p a + coeffOf q a := by
  simp [coeffOf, List.filter_append, List.map_append, List.sum_append]

theorem coeffOf_shiftMul (x : Exp × ℤ) (q : LP) (a : Exp) (hq : WF q) (ha : a.length = 7) :
    coeffOf (q.map (fun y => (addE x.1 y.1, x.2 * y.2))) a = x.2 * coeffOf q (subE a x.1) := by
  induction q with
  | nil => simp [coeffOf]
  | cons y q ih =>
    rw [List.map_cons, coeffOf_cons, coeffOf_cons, ih (fun z hz => hq z (List.mem_cons_of_mem _ hz))]
    have hy := hq y List.mem_cons_self
    by_cases h : y.1 = subE a x.1
    · rw [if_pos ((addE_eq_iff hy ha).mpr h), if_pos h]
      ring
    · rw [if_neg (fun h' => h ((addE_eq_iff hy ha).mp h')), if_neg h]
      ring

/-- The coefficient of a product, as a sum over the first factor. -/
theorem coeffOf_mulLP (p q : LP) (a : Exp) (hq : WF q) (ha : a.length = 7) :
    coeffOf (mulLP p q) a = (p.map (fun x => x.2 * coeffOf q (subE a x.1))).sum := by
  induction p with
  | nil => simp [mulLP, coeffOf]
  | cons x p ih =>
    have : mulLP (x :: p) q = q.map (fun y => (addE x.1 y.1, x.2 * y.2)) ++ mulLP p q := by
      simp [mulLP, List.flatMap_cons]
    rw [this, coeffOf_append, coeffOf_shiftMul x q a hq ha, ih]
    simp

theorem coeffOf_eq_zero_of_not_mem (p : LP) (a : Exp) (h : a ∉ keys p) : coeffOf p a = 0 := by
  unfold coeffOf
  rw [List.filter_eq_nil_iff.mpr]
  · rfl
  · intro x hx
    simp only [decide_eq_true_eq]
    intro hxa
    exact h (hxa ▸ mem_keys hx)

theorem coeffOf_map_keys (K : List Exp) (hK : K.Nodup) (g : Exp → ℤ) (a : Exp) :
    coeffOf (K.map (fun b => (b, g b))) a = if a ∈ K then g a else 0 := by
  induction K with
  | nil => simp [coeffOf]
  | cons b K ih =>
    rw [List.map_cons, coeffOf_cons, ih (List.nodup_cons.mp hK).2]
    have hb := (List.nodup_cons.mp hK).1
    by_cases h : b = a
    · subst h
      simp [hb]
    · simp [h, Ne.symm h]

theorem coeffOf_normLP (p : LP) (a : Exp) : coeffOf (normLP p) a = coeffOf p a := by
  unfold normLP
  rw [coeffOf_map_keys (keys p) (by unfold keys; exact List.nodup_dedup _)]
  split_ifs with h
  · rfl
  · exact (coeffOf_eq_zero_of_not_mem p a h).symm

theorem coeffOf_filter (p : LP) (P : Exp → Bool) (a : Exp) :
    coeffOf (p.filter (fun x => P x.1)) a = if P a then coeffOf p a else 0 := by
  induction p with
  | nil => simp [coeffOf]
  | cons x p ih =>
    rw [List.filter_cons]
    split_ifs with h1 h2 h2
    · rw [coeffOf_cons, coeffOf_cons, ih, if_pos h2]
    · rw [coeffOf_cons, ih, if_neg h2]
      have : x.1 ≠ a := fun e => h2 (e ▸ h1)
      simp [this]
    · rw [ih, if_pos h2, coeffOf_cons]
      have : x.1 ≠ a := fun e => h1 (e ▸ h2)
      simp [this]
    · rw [ih, if_neg h2]

theorem WF_normLP {p : LP} (hp : WF p) : WF (normLP p) := by
  intro x hx
  simp only [normLP, keys, List.mem_map, List.mem_dedup] at hx
  obtain ⟨b, ⟨y, hy, rfl⟩, rfl⟩ := hx
  exact hp y hy

theorem WF_filter {p : LP} (hp : WF p) (P : Exp × ℤ → Bool) : WF (p.filter P) :=
  fun x hx => hp x (List.mem_filter.mp hx).1

/-- Membership in the box lo ≤ a ≤ hi (coordinatewise). -/
def inBox (lo hi a : Exp) : Bool :=
  (List.finRange 7).all (fun i => decide (lo.getD i 0 ≤ a.getD i 0 ∧ a.getD i 0 ≤ hi.getD i 0))

/-- f^k restricted, level by level, to the boxes lo_k ≤ a ≤ hi_k (with like terms merged). -/
def truncPow (f : LP) (lo hi : List Exp) : ℕ → LP
  | 0 => oneLP
  | k + 1 => normLP ((mulLP f (truncPow f lo hi k)).filter
      (fun x => inBox (lo.getD (k + 1) []) (hi.getD (k + 1) []) x.1))

theorem WF_truncPow (f : LP) (lo hi : List Exp) : ∀ k, WF (truncPow f lo hi k)
  | 0 => WF_oneLP
  | k + 1 => WF_normLP (WF_filter (WF_mulLP _ _) _)

/-- The boxes are compatible with f: from a ∈ box_{k+1} and a term y of f, a − y ∈ box_k. -/
def boxesOK (f : LP) (lo hi : List Exp) (K : ℕ) : Bool :=
  (List.range K).all (fun k => f.all (fun y => (List.finRange 7).all (fun i =>
    decide ((lo.getD k []).getD i 0 ≤ (lo.getD (k + 1) []).getD i 0 - y.1.getD i 0 ∧
      (hi.getD (k + 1) []).getD i 0 - y.1.getD i 0 ≤ (hi.getD k []).getD i 0))))

/-- Truncation is exact inside the boxes. -/
theorem truncPow_spec (f : LP) (lo hi : List Exp) (K : ℕ) (hb : boxesOK f lo hi K = true) :
    ∀ k ≤ K, ∀ a : Exp, a.length = 7 → inBox (lo.getD k []) (hi.getD k []) a = true →
      coeffOf (truncPow f lo hi k) a = coeffOf (powLP f k) a := by
  intro k
  induction k with
  | zero => intro _ a _ _; rfl
  | succ k ih =>
    intro hk a ha hbox
    simp only [truncPow, powLP]
    rw [coeffOf_normLP, coeffOf_filter, if_pos hbox,
      coeffOf_mulLP _ _ _ (WF_truncPow f lo hi k) ha,
      coeffOf_mulLP _ _ _ (WF_powLP f k) ha]
    congr 1
    apply List.map_congr_left
    intro y hy
    congr 1
    apply ih (by omega) _ (length_subE _ _)
    simp only [boxesOK, List.all_eq_true, decide_eq_true_eq, List.mem_range] at hb
    simp only [inBox, List.all_eq_true, decide_eq_true_eq] at hbox ⊢
    intro i hi
    have h1 := hb k (by omega) y hy i hi
    have h2 := hbox i hi
    rw [getD_subE _ _ i (by simpa using i.isLt)]
    omega

/-! ### From a list to a Laurent expansion -/

/-- The finitely supported coefficient function of a list. -/
noncomputable def toFinsupp (p : LP) : (Fin 7 → ℤ) →₀ ℤ :=
  (p.map (fun x => Finsupp.single (toFun x.1) x.2)).sum

theorem toFinsupp_sum (p : LP) :
    (toFinsupp p).sum (fun α a => (a : Fn 7) * lmon α) = ev p := by
  induction p with
  | nil => simp [toFinsupp, ev]
  | cons x p ih =>
    simp only [toFinsupp, List.map_cons, List.sum_cons] at ih ⊢
    rw [Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring), ih,
      Finsupp.sum_single_index (by simp), ev_cons]

theorem toFun_ofFn (α : Fin 7 → ℤ) : toFun (List.ofFn α) = α := by
  funext i
  unfold toFun
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

theorem toFun_eq_iff {a : Exp} (ha : a.length = 7) (α : Fin 7 → ℤ) :
    toFun a = α ↔ a = List.ofFn α := by
  constructor
  · rintro rfl
    apply ext7 ha (by simp)
    intro i hi
    have := congrFun (toFun_ofFn (toFun a)) ⟨i, hi⟩
    simp only [toFun] at this ⊢
    exact this.symm
  · rintro rfl
    exact toFun_ofFn α

theorem toFinsupp_apply (p : LP) (hp : WF p) (α : Fin 7 → ℤ) :
    toFinsupp p α = coeffOf p (List.ofFn α) := by
  induction p with
  | nil => simp [toFinsupp, coeffOf]
  | cons x p ih =>
    simp only [toFinsupp, List.map_cons, List.sum_cons, Finsupp.add_apply] at ih ⊢
    rw [ih (fun z hz => hp z (List.mem_cons_of_mem _ hz)), coeffOf_cons, Finsupp.single_apply]
    have := toFun_eq_iff (hp x List.mem_cons_self) α
    by_cases h : toFun x.1 = α
    · rw [if_pos h, if_pos (this.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (this.mpr h'))]

end ChenCluster
