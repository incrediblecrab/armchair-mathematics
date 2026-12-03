import StapledonEhrhart.Geometry

/-!
# Counting lattice points by parametrisations

* `gs d` is the generating series Σ_m #{s | d s = m} X^m of a graded type with finite fibres, with
  rules for equivalences, sums, products, ℕ graded by e·n (giving I e = 1/(1 − X^e)) and finite types.
* `Param` parametrises the lattice points satisfying a predicate by a graded type, injectively and
  onto, with the grading equal to the height. `Param.sumElim` is the join of two blocks.
* `paramQ p`: the lattice points of the cone over Q fixed by p ∈ S₃ correspond to (τ, n, r, j) with
  τ < 6, n ∈ ℕ, r ∈ ℕ³ fixed by p and j ≤ r₀ + r₁ + r₂ + ⌊τ/3⌋, through x_i = j − r_i,
  h = n + Σr + ⌈τ/2⌉, w = h − τ − 2Σr.
* `paramR1`: the lattice points of the cone over one block of R correspond to a = β + 2y with
  β ∈ {0,1}⁵ of even weight and y ∈ ℕ⁵ (a_k = c_k + c_{k−1}).
* `tp1_0` … `tpc_1`: the (r, j) parameters split into translated free monoids.
-/

namespace Stapledon122

open PowerSeries

/-- The generating series Σ_m #{s | d s = m} X^m of a graded type. -/
noncomputable def gs {S : Type} (d : S → ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun m => (Nat.card {s // d s = m} : ℤ)

/-- Every fibre of the grading is finite. -/
def FinFib {S : Type} (d : S → ℕ) : Prop := ∀ m, Finite {s // d s = m}

/-- The power series 1/(1 - X^e). -/
noncomputable def I (e : ℕ) : PowerSeries ℤ := PowerSeries.mk fun n => if e ∣ n then 1 else 0

theorem I_mul (e : ℕ) (he : 0 < e) : I e * (1 - X ^ e) = 1 := by
  rw [mul_sub, mul_one]
  apply PowerSeries.ext
  intro n
  simp only [map_sub, PowerSeries.coeff_mul_X_pow', I, PowerSeries.coeff_mk]
  try rw [PowerSeries.coeff_one]
  cases n with
  | zero =>
    simp [he, Nat.not_le.mpr he, Nat.ne_of_gt he]
  | succ n =>
    by_cases h : e ≤ n.succ
    · have hd : e ∣ n.succ - e ↔ e ∣ n.succ := by
        constructor
        · intro hdiv
          simpa only [Nat.sub_add_cancel h] using dvd_add hdiv (dvd_refl e)
        · intro hdiv
          exact Nat.dvd_sub hdiv (dvd_refl e)
      simp [h, Nat.not_lt.mpr h, hd]
    · have hd : ¬ e ∣ n.succ := fun hdiv => h (Nat.le_of_dvd (Nat.succ_pos n) hdiv)
      simp [h, Nat.lt_of_not_ge h, hd]

private def fibreEquiv {S T : Type} (dS : S → ℕ) (dT : T → ℕ) (e : S ≃ T)
    (h : ∀ s, dT (e s) = dS s) (m : ℕ) : {s // dS s = m} ≃ {t // dT t = m} where
  toFun s := ⟨e s.1, (h s.1).trans s.2⟩
  invFun t := ⟨e.symm t.1, (h (e.symm t.1)).symm.trans (by simpa using t.2)⟩
  left_inv s := Subtype.ext (e.symm_apply_apply s.1)
  right_inv t := Subtype.ext (e.apply_symm_apply t.1)

theorem gs_congr {S T : Type} (dS : S → ℕ) (dT : T → ℕ) (e : S ≃ T)
    (h : ∀ s, dT (e s) = dS s) : gs dT = gs dS := by
  apply PowerSeries.ext
  intro m
  simpa only [gs, PowerSeries.coeff_mk] using
    congrArg (fun n : ℕ => (n : ℤ)) (Nat.card_congr (fibreEquiv dS dT e h m).symm)

theorem finFib_congr {S T : Type} (dS : S → ℕ) (dT : T → ℕ) (e : S ≃ T)
    (h : ∀ s, dT (e s) = dS s) (hS : FinFib dS) : FinFib dT := by
  intro m
  letI := hS m
  exact Finite.of_equiv _ (fibreEquiv dS dT e h m)

private def sumFibreEquiv {S T : Type} (dS : S → ℕ) (dT : T → ℕ) (m : ℕ) :
    {u // Sum.elim dS dT u = m} ≃ ({s // dS s = m} ⊕ {t // dT t = m}) where
  toFun
    | ⟨.inl s, hs⟩ => .inl ⟨s, hs⟩
    | ⟨.inr t, ht⟩ => .inr ⟨t, ht⟩
  invFun
    | .inl s => ⟨.inl s.1, s.2⟩
    | .inr t => ⟨.inr t.1, t.2⟩
  left_inv := by rintro ⟨s | t, h⟩ <;> rfl
  right_inv := by rintro (s | t) <;> rfl

theorem gs_sum {S T : Type} (dS : S → ℕ) (dT : T → ℕ) (hS : FinFib dS) (hT : FinFib dT) :
    gs (Sum.elim dS dT) = gs dS + gs dT := by
  apply PowerSeries.ext
  intro m
  letI := hS m
  letI := hT m
  simp only [gs, map_add, PowerSeries.coeff_mk]
  rw [Nat.card_congr (sumFibreEquiv dS dT m), Nat.card_sum, Nat.cast_add]

theorem finFib_sum {S T : Type} (dS : S → ℕ) (dT : T → ℕ) (hS : FinFib dS) (hT : FinFib dT) :
    FinFib (Sum.elim dS dT) := by
  intro m
  letI := hS m
  letI := hT m
  exact Finite.of_equiv _ (sumFibreEquiv dS dT m).symm

private def prodFibreEquiv {S T : Type} (dS : S → ℕ) (dT : T → ℕ) (m : ℕ) :
    {p : S × T // dS p.1 + dT p.2 = m} ≃
      (Σ ab : ↥(Finset.HasAntidiagonal.antidiagonal m), {s // dS s = ab.1.1} × {t // dT t = ab.1.2}) where
  toFun p :=
    ⟨⟨(dS p.1.1, dT p.1.2), Finset.HasAntidiagonal.mem_antidiagonal.mpr p.2⟩,
      ⟨p.1.1, rfl⟩, ⟨p.1.2, rfl⟩⟩
  invFun q :=
    ⟨(q.2.1.1, q.2.2.1),
      (congrArg₂ Nat.add q.2.1.2 q.2.2.2).trans (Finset.HasAntidiagonal.mem_antidiagonal.mp q.1.2)⟩
  left_inv p := rfl
  right_inv := by
    rintro ⟨⟨⟨a, b⟩, hab⟩, ⟨s, hs⟩, ⟨t, ht⟩⟩
    change dS s = a at hs
    change dT t = b at ht
    subst a
    subst b
    rfl

theorem gs_prod {S T : Type} (dS : S → ℕ) (dT : T → ℕ) (hS : FinFib dS) (hT : FinFib dT) :
    gs (fun p : S × T => dS p.1 + dT p.2) = gs dS * gs dT := by
  classical
  apply PowerSeries.ext
  intro m
  letI (n : ℕ) : Fintype {s // dS s = n} := @Fintype.ofFinite _ (hS n)
  letI (n : ℕ) : Fintype {t // dT t = n} := @Fintype.ofFinite _ (hT n)
  simp only [gs, PowerSeries.coeff_mul, PowerSeries.coeff_mk]
  rw [Nat.card_congr (prodFibreEquiv dS dT m)]
  simp only [Nat.card_sigma, Nat.card_prod, Nat.cast_sum, Nat.cast_mul]
  exact Finset.sum_attach (Finset.HasAntidiagonal.antidiagonal m) (fun ab : ℕ × ℕ =>
    (Nat.card {s // dS s = ab.1} : ℤ) * (Nat.card {t // dT t = ab.2} : ℤ))

theorem finFib_prod {S T : Type} (dS : S → ℕ) (dT : T → ℕ) (hS : FinFib dS) (hT : FinFib dT) :
    FinFib (fun p : S × T => dS p.1 + dT p.2) := by
  intro m
  letI : ∀ n, Finite {s // dS s = n} := hS
  letI : ∀ n, Finite {t // dT t = n} := hT
  exact Finite.of_equiv _ (prodFibreEquiv dS dT m).symm

private theorem mulFibreSubsingleton (e m : ℕ) (he : 0 < e) :
    Subsingleton {n : ℕ // e * n = m} :=
  ⟨fun a b => Subtype.ext (Nat.eq_of_mul_eq_mul_left he (a.2.trans b.2.symm))⟩

theorem gs_nat (e : ℕ) (he : 0 < e) : gs (fun n : ℕ => e * n) = I e := by
  apply PowerSeries.ext
  intro m
  simp only [gs, I, PowerSeries.coeff_mk]
  letI := mulFibreSubsingleton e m he
  by_cases h : e ∣ m
  · rw [if_pos h]
    obtain ⟨q, hq⟩ := h
    letI : Unique {n : ℕ // e * n = m} :=
      { default := ⟨q, hq.symm⟩
        uniq := fun _ => Subsingleton.elim _ _ }
    simp
  · letI : IsEmpty {n : ℕ // e * n = m} := ⟨fun n => h ⟨n.1, n.2.symm⟩⟩
    simp [h]

theorem finFib_nat (e : ℕ) (he : 0 < e) : FinFib (fun n : ℕ => e * n) := by
  intro m
  letI := mulFibreSubsingleton e m he
  exact Finite.of_injective (fun _ : {n : ℕ // e * n = m} => ())
    (fun _ _ _ => Subsingleton.elim _ _)

theorem gs_fintype {B : Type} [Fintype B] (d : B → ℕ) : gs d = ∑ b, (X : PowerSeries ℤ) ^ (d b) := by
  classical
  apply PowerSeries.ext
  intro m
  let s := Finset.univ.filter (fun b : B => d b = m)
  let f : {b // d b = m} ≃ ↥s :=
    { toFun := fun b => ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩⟩
      invFun := fun b => ⟨b.1, (Finset.mem_filter.mp b.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simp only [gs, PowerSeries.coeff_mk, map_sum, PowerSeries.coeff_X_pow]
  rw [Nat.card_congr f, Nat.card_eq_fintype_card, Fintype.card_coe]
  calc
    (s.card : ℤ) = ∑ _b ∈ s, (1 : ℤ) := by simp
    _ = _ := by simp only [s, Finset.sum_filter, eq_comm]

theorem finFib_fintype {B : Type} [Finite B] (d : B → ℕ) : FinFib d := by
  intro m
  infer_instance

private def splitTuple (k : ℕ) : (Fin (k + 1) → ℕ) ≃ ℕ × (Fin k → ℕ) where
  toFun y := (y 0, fun i => y i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv y := by
    funext i
    cases i using Fin.cases <;> first | rfl | simp
  right_inv := by
    rintro ⟨a, y⟩
    first
    | rfl
    | apply Prod.ext
      · simp
      · funext i
        simp

private theorem splitTupleDegree (k e : ℕ) (y : Fin (k + 1) → ℕ) :
    e * (splitTuple k y).1 + e * ∑ i, (splitTuple k y).2 i = e * ∑ i, y i := by
  change e * y 0 + e * (∑ i : Fin k, y i.succ) = e * ∑ i, y i
  rw [Fin.sum_univ_succ y, Nat.mul_add]

private def zeroTupleFintype : Fintype (Fin 0 → ℕ) :=
  ⟨{fun _ => 0}, fun _ => Finset.mem_singleton.mpr (Subsingleton.elim _ _)⟩

theorem finFib_pi (k e : ℕ) (he : 0 < e) : FinFib (fun y : Fin k → ℕ => e * ∑ i, y i) := by
  induction k with
  | zero =>
    letI := zeroTupleFintype
    exact finFib_fintype _
  | succ k ih =>
    refine finFib_congr
      (fun p : ℕ × (Fin k → ℕ) => e * p.1 + e * ∑ i, p.2 i)
      _ (splitTuple k).symm ?_ (finFib_prod _ _ (finFib_nat e he) ih)
    intro p
    simpa only [Equiv.apply_symm_apply] using
      (splitTupleDegree k e ((splitTuple k).symm p)).symm

theorem gs_pi (k e : ℕ) (he : 0 < e) : gs (fun y : Fin k → ℕ => e * ∑ i, y i) = I e ^ k := by
  induction k with
  | zero =>
    apply PowerSeries.ext
    intro m
    simp only [gs, PowerSeries.coeff_mk, pow_zero, PowerSeries.coeff_one, Finset.univ_eq_empty,
      Finset.sum_empty, mul_zero]
    by_cases hm : m = 0
    · subst hm
      haveI : Unique {y : Fin 0 → ℕ // (0 : ℕ) = 0} :=
        ⟨⟨⟨fun i => i.elim0, rfl⟩⟩, fun y => Subtype.ext (funext fun i => i.elim0)⟩
      simp
    · haveI : IsEmpty {y : Fin 0 → ℕ // (0 : ℕ) = m} := ⟨fun y => hm y.2.symm⟩
      simp [hm]
  | succ k ih =>
    have h := gs_congr (fun p : ℕ × (Fin k → ℕ) => e * p.1 + e * ∑ i, p.2 i)
      (fun y : Fin (k + 1) → ℕ => e * ∑ i, y i) (splitTuple k).symm (fun p => by
        simp [splitTuple, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Nat.mul_add])
    rw [h, gs_prod _ _ (finFib_nat e he) (finFib_pi k e he), gs_nat e he, ih, pow_succ']

/-- Counting a family of sets through an injective parametrisation. -/
theorem ncard_param {α S : Type} (A : ℕ → Set α) (ψ : S → α) (d : S → ℕ)
    (hinj : Function.Injective ψ) (hA : ∀ m v, v ∈ A m ↔ ∃ s, d s = m ∧ ψ s = v) (m : ℕ) :
    (A m).ncard = Nat.card {s // d s = m} := by
  classical
  let f : {s // d s = m} → A m := fun s =>
    ⟨ψ s.1, (hA m _).2 ⟨s.1, s.2, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro s t h
      exact Subtype.ext (hinj (congrArg Subtype.val h))
    · intro v
      obtain ⟨s, hs, hv⟩ := (hA m v.1).1 v.2
      exact ⟨⟨s, hs⟩, Subtype.ext hv⟩
  simpa only [Nat.card_coe_set_eq] using Nat.card_congr (Equiv.ofBijective f hf).symm


-- Parametrisations

open Finset Equiv



/-- A parametrisation of the points `a` with `P a`, graded by `L a = d s`. -/
structure Param (S α : Type) (P : α → Prop) (L : α → ℤ) where
  ψ : S → α
  d : S → ℕ
  inj : Function.Injective ψ
  mem : ∀ s, P (ψ s)
  surj : ∀ a, P a → ∃ s, ψ s = a
  deg : ∀ s, L (ψ s) = d s
  fin : FinFib d

theorem Param.ncard {S α : Type} {P : α → Prop} {L : α → ℤ} (prm : Param S α P L) (m : ℕ) :
    {a | P a ∧ L a = m}.ncard = Nat.card {s // prm.d s = m} := by
  have he : {a | P a ∧ L a = m} = prm.ψ '' {s | prm.d s = m} := by
    ext a
    constructor
    · rintro ⟨ha, hm⟩
      obtain ⟨s, rfl⟩ := prm.surj a ha
      refine ⟨s, ?_, rfl⟩
      change prm.d s = m
      exact_mod_cast ((prm.deg s).symm.trans hm)
    · rintro ⟨s, hs, rfl⟩
      change prm.d s = m at hs
      exact ⟨prm.mem s, by rw [prm.deg, hs]⟩
  rw [he, Set.ncard_image_of_injective _ prm.inj] <;>
    first | rfl | exact (Set.Nat.card_coe_set_eq {s | prm.d s = m}).symm

/-- Change the predicate and the grading to equivalent ones. -/
def Param.mono {S α : Type} {P P' : α → Prop} {L L' : α → ℤ} (prm : Param S α P L)
    (hP : ∀ a, P a ↔ P' a) (hL : ∀ a, P a → L a = L' a) : Param S α P' L' where
  ψ := prm.ψ
  d := prm.d
  inj := prm.inj
  mem s := (hP _).1 (prm.mem s)
  surj a ha := prm.surj a ((hP a).2 ha)
  deg s := by rw [← hL _ (prm.mem s)]; exact prm.deg s
  fin := prm.fin

/-- Parametrise through an equivalent parameter type. -/
def Param.congr {S S' α : Type} {P : α → Prop} {L : α → ℤ} (prm : Param S α P L) (e : S' ≃ S)
    (hfin : FinFib (prm.d ∘ e)) : Param S' α P L where
  ψ := prm.ψ ∘ e
  d := prm.d ∘ e
  inj := prm.inj.comp e.injective
  mem s := prm.mem (e s)
  surj a ha := by
    obtain ⟨s, hs⟩ := prm.surj a ha
    exact ⟨e.symm s, by simp [hs]⟩
  deg s := prm.deg (e s)
  fin := hfin


/-- The join: a pair of parametrisations of two blocks parametrises the direct sum. -/
def Param.sumElim {SA SB A B : Type} {PA : (A → ℤ) → Prop} {PB : (B → ℤ) → Prop}
    {LA : (A → ℤ) → ℤ} {LB : (B → ℤ) → ℤ} (pA : Param SA (A → ℤ) PA LA)
    (pB : Param SB (B → ℤ) PB LB) :
    Param (SA × SB) (A ⊕ B → ℤ) (fun v => PA (fun a => v (.inl a)) ∧ PB (fun b => v (.inr b)))
      (fun v => LA (fun a => v (.inl a)) + LB (fun b => v (.inr b))) where
  ψ s := Sum.elim (pA.ψ s.1) (pB.ψ s.2)
  d s := pA.d s.1 + pB.d s.2
  inj := by
    intro x y h
    apply Prod.ext
    · apply pA.inj
      funext a
      exact congrFun h (.inl a)
    · apply pB.inj
      funext b
      exact congrFun h (.inr b)
  mem s := by exact ⟨pA.mem s.1, pB.mem s.2⟩
  surj a ha := by
    obtain ⟨s, hs⟩ := pA.surj _ ha.1
    obtain ⟨t, ht⟩ := pB.surj _ ha.2
    refine ⟨(s, t), ?_⟩
    funext i
    cases i with
    | inl i => exact congrFun hs i
    | inr i => exact congrFun ht i
  deg s := by
    change LA (pA.ψ s.1) + LB (pB.ψ s.2) = ((pA.d s.1 + pB.d s.2 : ℕ) : ℤ)
    rw [pA.deg, pB.deg, Nat.cast_add]
  fin := finFib_prod _ _ pA.fin pB.fin

/-! ## The cone over Q -/

abbrev QIdx := Fin 3 ⊕ Fin 2


/-- q is fixed by the permutation p of its x-coordinates. -/
def FixQ (p : Perm (Fin 3)) (q : QIdx → ℤ) : Prop := ∀ k, q (.inl (p k)) = q (.inl k)

/-- Pairs (r, j) with j ≤ r₀ + r₁ + r₂ + a and r fixed by p. -/
def Tp (p : Perm (Fin 3)) (a : ℕ) : Type :=
  {t : (Fin 3 → ℕ) × ℕ // t.2 ≤ t.1 0 + t.1 1 + t.1 2 + a ∧ ∀ k, t.1 (p k) = t.1 k}

def dT {p : Perm (Fin 3)} {a : ℕ} (s : Tp p a) : ℕ := s.1.1 0 + s.1.1 1 + s.1.1 2

/-- Parameters (τ, n, r, j): τ = t for the left summand and t + 3 for the right one. -/
abbrev SQ (p : Perm (Fin 3)) : Type := (Fin 3 × ℕ × Tp p 0) ⊕ (Fin 3 × ℕ × Tp p 1)

/-- x_i = j − r_i, h = n + R + ⌈τ/2⌉, w = h − τ − 2R with R = r₀ + r₁ + r₂. -/
def qOf (τ n : ℕ) (r : Fin 3 → ℕ) (j : ℕ) : QIdx → ℤ :=
  Sum.elim (fun i => (j : ℤ) - (r i : ℤ))
    ![(n : ℤ) + ((r 0 + r 1 + r 2 : ℕ) : ℤ) + (((τ + 1) / 2 : ℕ) : ℤ) - (τ : ℤ)
        - 2 * ((r 0 + r 1 + r 2 : ℕ) : ℤ),
      (n : ℤ) + ((r 0 + r 1 + r 2 : ℕ) : ℤ) + (((τ + 1) / 2 : ℕ) : ℤ)]

def ψQ (p : Perm (Fin 3)) : SQ p → QIdx → ℤ
  | .inl (t, n, s) => qOf t.val n s.1.1 s.1.2
  | .inr (t, n, s) => qOf (t.val + 3) n s.1.1 s.1.2

def dQ (p : Perm (Fin 3)) : SQ p → ℕ
  | .inl (t, n, s) => (t.val + 1) / 2 + n + dT s
  | .inr (t, n, s) => (t.val + 4) / 2 + n + dT s

theorem finFib_dQ (p : Perm (Fin 3)) : FinFib (dQ p) := by
  intro m
  let E := Fin 3 × Fin (m + 1) × (Fin 3 → Fin (m + 1)) × Fin (m + 2)
  let enc {a : ℕ} (t : Fin 3) (n : ℕ) (s : Tp p a)
      (hb : n + dT s ≤ m ∧ a ≤ 1) : E :=
    (t, ⟨n, by have h := hb.1; omega⟩, fun i => ⟨s.1.1 i, by
      have h := hb.1
      unfold dT at h
      fin_cases i
      · change s.1.1 0 < m + 1
        omega
      · change s.1.1 1 < m + 1
        omega
      · change s.1.1 2 < m + 1
        omega⟩, ⟨s.1.2, by
      have h := hb.1
      have ha := hb.2
      have hj := s.2.1
      change s.1.2 ≤ dT s + a at hj
      omega⟩)
  let f : {s : SQ p // dQ p s = m} → E ⊕ E
    | ⟨.inl (t, n, s), h⟩ => .inl (enc t n s (by
        change (t.val + 1) / 2 + n + dT s = m at h
        constructor <;> omega))
    | ⟨.inr (t, n, s), h⟩ => .inr (enc t n s (by
        change (t.val + 4) / 2 + n + dT s = m at h
        constructor <;> omega))
  let forget (e : E) : Fin 3 × ℕ × (Fin 3 → ℕ) × ℕ :=
    (e.1, e.2.1.val, fun i => (e.2.2.1 i).val, e.2.2.2.val)
  have liftEq {a : ℕ} {t u : Fin 3} {n k : ℕ} {s z : Tp p a}
      (h : (t, n, s.val) = (u, k, z.val)) : (t, n, s) = (u, k, z) := by
    obtain ⟨ht, h'⟩ := Prod.mk.inj h
    obtain ⟨hn, hs⟩ := Prod.mk.inj h'
    exact Prod.ext ht (Prod.ext hn (Subtype.ext hs))
  apply Finite.of_injective f
  rintro ⟨(⟨t, n, s⟩ | ⟨t, n, s⟩), hx⟩ ⟨(⟨u, k, z⟩ | ⟨u, k, z⟩), hy⟩ h
  · exact Subtype.ext (congrArg Sum.inl (liftEq (congrArg forget (Sum.inl.inj h))))
  · cases h
  · cases h
  · exact Subtype.ext (congrArg Sum.inr (liftEq (congrArg forget (Sum.inr.inj h))))

/-- The lattice points of the cone over Q fixed by p, graded by height. -/
def paramQ (p : Perm (Fin 3)) :
    Param (SQ p) (QIdx → ℤ) (fun q => InConeQ q ∧ FixQ p q) (fun q => q (.inr 1)) where
  ψ := ψQ p
  d := dQ p
  inj := by
    have uniq {u v n k j l : ℕ} {r s : Fin 3 → ℕ} (hu : u < 6) (hv : v < 6)
        (e : qOf u n r j = qOf v k s l) : u = v ∧ n = k ∧ r = s ∧ j = l := by
      have ex (i : Fin 3) : (j : ℤ) - r i = (l : ℤ) - s i := congrFun e (.inl i)
      have e0 := ex 0
      have e1 := ex 1
      have e2 := ex 2
      have ew := congrFun e (.inr 0)
      have eh := congrFun e (.inr 1)
      simp [qOf] at ew eh
      have hT : (u : ℤ) + 6 * (j : ℤ) = (v : ℤ) + 6 * (l : ℤ) := by omega
      have hj : j = l := by omega
      have huv : u = v := by omega
      subst l
      subst v
      have hrs : r = s := by
        funext i
        have h := ex i
        omega
      subst s
      exact ⟨rfl, by omega, rfl, rfl⟩
    rintro (⟨t, n, ⟨⟨r, j⟩, hr⟩⟩ | ⟨t, n, ⟨⟨r, j⟩, hr⟩⟩)
      (⟨u, k, ⟨⟨s, l⟩, hs⟩⟩ | ⟨u, k, ⟨⟨s, l⟩, hs⟩⟩) e
    all_goals
      have ht := t.isLt
      have hu := u.isLt
      simp only [ψQ] at e
      obtain ⟨he, rfl, rfl, rfl⟩ := uniq (by omega) (by omega) e
    · have htu : t = u := Fin.ext he
      subst u
      rfl
    · omega
    · omega
    · have htu : t = u := Fin.ext (by omega)
      subst u
      rfl
  mem s := by
    have mk {a τ n j : ℕ} {r : Fin 3 → ℕ} (hj : j ≤ r 0 + r 1 + r 2 + a)
        (ha : 3 * a ≤ τ) (hf : ∀ i, r (p i) = r i) :
        InConeQ (qOf τ n r j) ∧ FixQ p (qOf τ n r j) := by
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · simp [qOf] <;> omega
      · simp [qOf] <;> omega
      · simp [qOf] <;> omega
      · intro i
        simp [qOf] <;> omega
      · intro i
        simp [qOf, hf i]
    rcases s with ⟨t, n, z⟩ | ⟨t, n, z⟩
    · exact mk (τ := t.val) (n := n) (a := 0) z.2.1 (by omega) z.2.2
    · exact mk (τ := t.val + 3) (n := n) (a := 1) z.2.1 (by omega) z.2.2
  surj q hq := by
    rcases hq with ⟨⟨hpos, hj0, hT, hx⟩, hfix⟩
    let x (i : Fin 3) := q (.inl i)
    let w := q (.inr 0)
    let h := q (.inr 1)
    let X := x 0 + x 1 + x 2
    let T := h - w + 2 * X
    change 0 ≤ w + h at hpos
    change 0 ≤ h - w - X at hj0
    change 0 ≤ T at hT
    change ∀ i : Fin 3, 6 * x i ≤ T at hx
    let τ := (T % 6).toNat
    let j := (T / 6).toNat
    have hτ : (τ : ℤ) = T % 6 := by dsimp only [τ]; omega
    have hj : (j : ℤ) = T / 6 := by dsimp only [j]; omega
    have hlt : τ < 6 := by omega
    have hsplit : T = (τ : ℤ) + 6 * (j : ℤ) := by omega
    let r (i : Fin 3) := ((j : ℤ) - x i).toNat
    have hr (i : Fin 3) : (r i : ℤ) = (j : ℤ) - x i := by
      have hi := hx i
      dsimp only [r]
      omega
    let R := r 0 + r 1 + r 2
    have hR : (R : ℤ) = 3 * (j : ℤ) - X := by
      simp only [R, Nat.cast_add, hr, X] <;> ring
    have hdiff : h - w = (τ : ℤ) + 2 * (R : ℤ) := by
      change h - w + 2 * X = _ at hsplit
      omega
    let b := (τ + 1) / 2
    have hnon : 0 ≤ h - (R : ℤ) - (b : ℤ) := by
      dsimp only [b]
      omega
    let n := (h - (R : ℤ) - (b : ℤ)).toNat
    have hn : (n : ℤ) = h - (R : ℤ) - (b : ℤ) := Int.toNat_of_nonneg hnon
    have hbound : 3 * (j : ℤ) ≤ 3 * (R : ℤ) + (τ : ℤ) := by omega
    have hfixed (i : Fin 3) : r (p i) = r i := by
      have hf : x (p i) = x i := hfix i
      simp only [r, hf]
    have heq : qOf τ n r j = q := by
      funext i
      rcases i with i | i
      · change (j : ℤ) - (r i : ℤ) = x i
        have hi := hr i
        omega
      · fin_cases i
        · change (n : ℤ) + (R : ℤ) + (b : ℤ) - (τ : ℤ) - 2 * (R : ℤ) = w
          omega
        · change (n : ℤ) + (R : ℤ) + (b : ℤ) = h
          omega
    by_cases hsmall : τ < 3
    · let z : Tp p 0 := ⟨(r, j), by
        refine ⟨?_, hfixed⟩
        change j ≤ R + 0
        omega⟩
      exact ⟨.inl (⟨τ, hsmall⟩, n, z), heq⟩
    · let t : Fin 3 := ⟨τ - 3, by omega⟩
      let z : Tp p 1 := ⟨(r, j), by
        refine ⟨?_, hfixed⟩
        change j ≤ R + 1
        omega⟩
      refine ⟨.inr (t, n, z), ?_⟩
      change qOf (τ - 3 + 3) n r j = q
      rwa [show τ - 3 + 3 = τ by omega]
  deg s := by
    rcases s with ⟨t, n, z⟩ | ⟨t, n, z⟩ <;>
      simp [ψQ, qOf, dQ, dT, Nat.add_assoc] <;> omega
  fin := finFib_dQ p

/-! ## One five-coordinate block of R -/


/-- Parities β ∈ {0,1}⁵ of even weight. -/
def Box : Type := {β : Fin 5 → Fin 2 // ((β 0).val + (β 1).val + (β 2).val + (β 3).val + (β 4).val) % 2 = 0}

instance : Fintype Box := by unfold Box; infer_instance

def boxDeg (β : Box) : ℕ := ((β.1 0).val + (β.1 1).val + (β.1 2).val + (β.1 3).val + (β.1 4).val) / 2

/-- a_k = β_k + 2 y_k, and c is the unique vector with c_k + c_{k−1} = a_k:
c_k = (a_{k+1} − a_{k+2} + a_{k+3} − a_{k+4} + a_k) / 2. -/
def cOf (β : Fin 5 → Fin 2) (y : Fin 5 → ℕ) : Fin 5 → ℤ := fun k =>
  let a : Fin 5 → ℤ := fun i => ((β i).val : ℤ) + 2 * (y i : ℤ)
  (a (k + 1) - a (k + 2) + a (k + 3) - a (k + 4) + a k) / 2

theorem finFib_R1 : FinFib (fun s : Box × (Fin 5 → ℕ) => boxDeg s.1 + ∑ i, s.2 i) := by
  intro m
  let f (z : {s : Box × (Fin 5 → ℕ) // boxDeg s.1 + (∑ i, s.2 i) = m}) :
      Box × (Fin 5 → Fin (m + 1)) :=
    (z.1.1, fun i => ⟨z.1.2 i, by
      have h := z.2
      have hi : z.1.2 i ≤ ∑ j, z.1.2 j :=
        Finset.single_le_sum (fun j _ => Nat.zero_le (z.1.2 j)) (Finset.mem_univ i)
      omega⟩)
  let forget (w : Box × (Fin 5 → Fin (m + 1))) : Box × (Fin 5 → ℕ) :=
    (w.1, fun i => (w.2 i).val)
  apply Finite.of_injective f
  intro u v h
  have huv := congrArg forget h
  exact Subtype.ext huv

private theorem cOf_edge (β : Box) (y : Fin 5 → ℕ) (k : Fin 5) :
    cOf β.1 y k + cOf β.1 y (k - 1) = ((β.1 k).val : ℤ) + 2 * (y k : ℤ) := by
  let a (i : Fin 5) : ℤ := ((β.1 i).val : ℤ) + 2 * (y i : ℤ)
  let u : ℤ := (boxDeg β : ℤ) + y 0 + y 1 + y 2 + y 3 + y 4
  have hu : a 0 + a 1 + a 2 + a 3 + a 4 = 2 * u := by
    have hb := β.property
    dsimp only [a, u, boxDeg]
    omega
  have hcycle (i : Fin 5) :
      a i + a (i + 1) + a (i + 2) + a (i + 3) + a (i + 4) = 2 * u := by
    have rot {b c d e f : ℤ} (hr : b + c + d + e + f = 2 * u) :
        c + d + e + f + b = 2 * u := by
      linear_combination hr
    fin_cases i
    · exact hu
    · exact rot hu
    · exact rot (rot hu)
    · exact rot (rot (rot hu))
    · exact rot (rot (rot (rot hu)))
  have hcoord (i : Fin 5) : cOf β.1 y i = u - a (i + 2) - a (i + 4) := by
    change (a (i + 1) - a (i + 2) + a (i + 3) - a (i + 4) + a i) / 2 = _
    have hnum : a (i + 1) - a (i + 2) + a (i + 3) - a (i + 4) + a i =
        2 * (u - a (i + 2) - a (i + 4)) := by
      linear_combination hcycle i
    rw [hnum] <;> omega
  have h₁ : k - 1 + 2 = k + 1 := by fin_cases k <;> rfl
  have h₃ : k - 1 + 4 = k + 3 := by fin_cases k <;> rfl
  change cOf β.1 y k + cOf β.1 y (k - 1) = a k
  rw [hcoord k, hcoord (k - 1), h₁, h₃]
  have hk := hcycle k
  omega

def paramR1 : Param (Box × (Fin 5 → ℕ)) (Fin 5 → ℤ) InConeR (fun c => ∑ j, c j) where
  ψ s := cOf s.1.1 s.2
  d s := boxDeg s.1 + ∑ i, s.2 i
  inj := by
    rintro ⟨β, y⟩ ⟨γ, z⟩ e
    change cOf β.1 y = cOf γ.1 z at e
    have he (i : Fin 5) : ((β.1 i).val : ℤ) + 2 * (y i : ℤ) =
        ((γ.1 i).val : ℤ) + 2 * (z i : ℤ) := by
      rw [← cOf_edge β y i, ← cOf_edge γ z i, e]
    have hi (i : Fin 5) : (β.1 i).val = (γ.1 i).val ∧ y i = z i := by
      have h := he i
      have hb := (β.1 i).isLt
      have hg := (γ.1 i).isLt
      have hy : y i = z i := by omega
      exact ⟨by omega, hy⟩
    exact Prod.ext (Subtype.ext (funext (fun i => Fin.ext (hi i).1)))
      (funext (fun i => (hi i).2))
  mem s := by
    intro i
    change 0 ≤ cOf s.1.1 s.2 i + cOf s.1.1 s.2 (i - 1)
    rw [cOf_edge s.1 s.2 i]
    positivity
  surj c hc := by
    let a (i : Fin 5) := c i + c (i - 1)
    let b (i : Fin 5) : Fin 2 := ⟨(a i % 2).toNat, by omega⟩
    let y (i : Fin 5) := (a i / 2).toNat
    have hdecomp (i : Fin 5) : ((b i).val : ℤ) + 2 * (y i : ℤ) = a i := by
      have hi : 0 ≤ a i := hc i
      dsimp only [b, y]
      omega
    have hsum : a 0 + a 1 + a 2 + a 3 + a 4 = 2 * (c 0 + c 1 + c 2 + c 3 + c 4) := by
      change c 0 + c 4 + (c 1 + c 0) + (c 2 + c 1) + (c 3 + c 2) + (c 4 + c 3) = _
      ring
    let B := (b 0).val + (b 1).val + (b 2).val + (b 3).val + (b 4).val
    have hB : (B : ℤ) = 2 * ((c 0 + c 1 + c 2 + c 3 + c 4) -
        ((y 0 : ℤ) + y 1 + y 2 + y 3 + y 4)) := by
      simp only [B, Nat.cast_add]
      linear_combination hdecomp 0 + hdecomp 1 + hdecomp 2 + hdecomp 3 + hdecomp 4 + hsum
    have hmod : (B : ℤ) % 2 = 0 := by rw [hB] <;> simp <;> omega
    let β : Box := ⟨b, by change B % 2 = 0; omega⟩
    refine ⟨(β, y), ?_⟩
    funext i
    change cOf b y i = c i
    have halt : a (i + 1) - a (i + 2) + a (i + 3) - a (i + 4) + a i = 2 * c i := by
      fin_cases i <;> norm_num [a] <;> ring!
    simp only [cOf, hdecomp, halt] <;> omega
  deg s := by
    rcases s with ⟨β, y⟩
    let c := cOf β.1 y
    let B := (β.1 0).val + (β.1 1).val + (β.1 2).val + (β.1 3).val + (β.1 4).val
    have edge (i : Fin 5) : c i + c (i - 1) = ((β.1 i).val : ℤ) + 2 * (y i : ℤ) :=
      cOf_edge β y i
    have htotal : 2 * (∑ i, c i) = (B : ℤ) + 2 * ((∑ i, y i : ℕ) : ℤ) := by
      have h0 : c 0 + c 4 = ((β.1 0).val : ℤ) + 2 * (y 0 : ℤ) := edge 0
      have h1 : c 1 + c 0 = ((β.1 1).val : ℤ) + 2 * (y 1 : ℤ) := edge 1
      have h2 : c 2 + c 1 = ((β.1 2).val : ℤ) + 2 * (y 2 : ℤ) := edge 2
      have h3 : c 3 + c 2 = ((β.1 3).val : ℤ) + 2 * (y 3 : ℤ) := edge 3
      have h4 : c 4 + c 3 = ((β.1 4).val : ℤ) + 2 * (y 4 : ℤ) := edge 4
      have sum5 {M : Type} [AddCommMonoid M] (g : Fin 5 → M) :
          (∑ i, g i) = g 0 + (g 1 + (g 2 + (g 3 + g 4))) := by
        simp [Fin.sum_univ_succ, add_assoc] <;> rfl
      rw [sum5 c, sum5 y]
      simp only [B, Nat.cast_add]
      linear_combination h0 + h1 + h2 + h3 + h4
    change (∑ i, c i) = ((B / 2 + (∑ i, y i) : ℕ) : ℤ)
    omega
  fin := finFib_R1


-- Pieces



private theorem tpExt {p : Perm (Fin 3)} {a : ℕ} {t u : Tp p a}
    (h0 : t.1.1 0 = u.1.1 0) (h1 : t.1.1 1 = u.1.1 1)
    (h2 : t.1.1 2 = u.1.1 2) (hj : t.1.2 = u.1.2) : t = u := by
  apply Subtype.ext
  exact Prod.ext (by funext i; fin_cases i <;> assumption) hj

private theorem tagExt {n m : ℕ} {x y : Fin n × (Fin m → ℕ)}
    (hk : x.1.val = y.1.val) (hv : ∀ i, x.2 i = y.2 i) : x = y :=
  Prod.ext (Fin.ext hk) (funext hv)

/-! p = 1: the range 0 ≤ j ≤ R + a splits as j ≤ r₀, then r₀ < j ≤ r₀ + r₁ (+a), then the rest. -/

private abbrev OneCode := Fin 3 × (Fin 4 → ℕ)

private def oneMk (a x y z j : ℕ) (h : j ≤ x + y + z + a) : Tp 1 a :=
  ⟨(![x, y, z], j), h, fun _ => rfl⟩

private def oneOut {a : ℕ} (t : Tp 1 a) : OneCode :=
  let r := t.1.1
  let j := t.1.2
  if j ≤ r 0 then
    (0, ![j, r 0 - j, r 1, r 2])
  else if j ≤ r 0 + r 1 + a then
    (1, ![r 0, j - r 0 - 1, r 0 + r 1 + a - j, r 2])
  else
    (2, ![r 0, r 1, j - (r 0 + r 1 + a + 1), r 0 + r 1 + r 2 + a - j])

private def oneIn (a : ℕ) (s : OneCode) : Tp 1 a :=
  let y := s.2
  ![oneMk a (y 0 + y 1) (y 2) (y 3) (y 0) (by omega),
    oneMk a (y 0) (y 1 + y 2 + (1 - a)) (y 3) (y 0 + 1 + y 1) (by omega),
    oneMk a (y 0) (y 1) (y 2 + y 3 + 1) (y 0 + y 1 + a + 1 + y 2) (by omega)] s.1

private theorem oneLeft (a : ℕ) (ha : a ≤ 1) (t : Tp 1 a) :
    oneIn a (oneOut t) = t := by
  have hb := t.2.1
  dsimp only [oneOut]
  split_ifs <;> apply tpExt <;> simp [oneIn, oneMk, Matrix.cons_val_succ] <;> omega

set_option maxHeartbeats 2000000 in
private theorem oneRight (a : ℕ) (ha : a ≤ 1) (s : OneCode) :
    oneOut (oneIn a s) = s := by
  rcases s with ⟨k, y⟩
  fin_cases k <;> apply tagExt
  all_goals try (intro i; fin_cases i)
  all_goals
    dsimp only [oneOut] <;> (try split_ifs) <;>
      (try simp [oneIn, oneMk, Matrix.cons_val_succ] at *) <;> omega

private def oneEquiv0 : Tp 1 0 ≃ OneCode where
  toFun := oneOut
  invFun := oneIn 0
  left_inv := oneLeft 0 (by decide)
  right_inv := oneRight 0 (by decide)

private def oneEquiv1 : Tp 1 1 ≃ OneCode where
  toFun := oneOut
  invFun := oneIn 1
  left_inv := oneLeft 1 (by decide)
  right_inv := oneRight 1 (by decide)

theorem tp1_0 : ∃ e : Tp 1 0 ≃ Fin 3 × (Fin 4 → ℕ),
    ∀ t, dT t = ![0, 1, 1] (e t).1 + 1 * ∑ i, (e t).2 i := by
  refine ⟨oneEquiv0, fun t => ?_⟩
  obtain ⟨⟨k, y⟩, rfl⟩ := oneEquiv0.symm.surjective t
  simp only [oneEquiv0.apply_symm_apply]
  change dT (oneIn 0 (k, y)) = _
  fin_cases k <;> simp [dT, oneIn, oneMk, Fin.sum_univ_succ, Matrix.cons_val_succ] <;> omega

theorem tp1_1 : ∃ e : Tp 1 1 ≃ Fin 3 × (Fin 4 → ℕ),
    ∀ t, dT t = ![0, 0, 1] (e t).1 + 1 * ∑ i, (e t).2 i := by
  refine ⟨oneEquiv1, fun t => ?_⟩
  obtain ⟨⟨k, y⟩, rfl⟩ := oneEquiv1.symm.surjective t
  simp only [oneEquiv1.apply_symm_apply]
  change dT (oneIn 1 (k, y)) = _
  fin_cases k <;> simp [dT, oneIn, oneMk, Fin.sum_univ_succ, Matrix.cons_val_succ] <;> omega

/-! p = swap 0 1: r = (ρ, ρ, r₂), degree 2ρ + r₂. -/

private abbrev SwapCode := ((Fin 2 → ℕ) × ℕ) ⊕ (Fin 2 × (ℕ × (Fin 2 → ℕ)))

private def swapMk (a b z j : ℕ) (h : j ≤ b + b + z + a) : Tp (swap 0 1) a :=
  ⟨(![b, b, z], j), h, by
    intro k
    fin_cases k <;> first | rfl | simp [Equiv.swap_apply_def]⟩

private def sShift (a e : ℕ) : ℕ := if e + 1 ≤ a then 0 else 1

private def swapOut {a : ℕ} (t : Tp (swap 0 1) a) : SwapCode :=
  let r := t.1.1
  let j := t.1.2
  if j ≤ r 2 then
    .inl (![j, r 2 - j], r 0)
  else
    let n := j - r 2 - 1
    let e : Fin 2 := ⟨n % 2, Nat.mod_lt _ (by decide)⟩
    .inr (e, r 2, ![n / 2, r 0 - (n / 2 + sShift a e.val)])

private def swapIn (a : ℕ) : SwapCode → Tp (swap 0 1) a
  | .inl (y, b) => swapMk a b (y 0 + y 1) (y 0) (by omega)
  | .inr (e, z, q) =>
    swapMk a (q 0 + q 1 + sShift a e.val) z (z + 1 + 2 * q 0 + e.val) (by
      have he := e.isLt
      unfold sShift
      split_ifs <;> omega)

private theorem swapLeft (a : ℕ) (ha : a ≤ 1) (t : Tp (swap 0 1) a) :
    swapIn a (swapOut t) = t := by
  have hb := t.2.1
  have h10 : t.1.1 1 = t.1.1 0 := by
    simpa using t.2.2 (0 : Fin 3)
  dsimp only [swapOut]
  split_ifs with hj
  · apply tpExt
    · rfl
    · exact h10.symm
    · change t.1.2 + (t.1.1 2 - t.1.2) = t.1.1 2
      omega
    · rfl
  · let n := t.1.2 - t.1.1 2 - 1
    have hr : n / 2 + (t.1.1 0 - (n / 2 + sShift a (n % 2))) +
        sShift a (n % 2) = t.1.1 0 := by
      dsimp only [n, sShift]
      split_ifs <;> omega
    apply tpExt
    · exact hr
    · exact hr.trans h10.symm
    · rfl
    · change t.1.1 2 + 1 + 2 * (n / 2) + n % 2 = t.1.2
      dsimp only [n]
      omega

private theorem swapRight (a : ℕ) (s : SwapCode) : swapOut (swapIn a s) = s := by
  rcases s with ⟨y, b⟩ | ⟨e, z, q⟩
  · have h : (swapIn a (.inl (y, b))).1.2 ≤ (swapIn a (.inl (y, b))).1.1 2 := by
      change y 0 ≤ y 0 + y 1
      omega
    dsimp only [swapOut]
    rw [if_pos h]
    apply congrArg Sum.inl
    apply Prod.ext
    · funext i
      fin_cases i
      · rfl
      · change y 0 + y 1 - y 0 = y 1
        omega
    · rfl
  · have h : ¬ (swapIn a (.inr (e, z, q))).1.2 ≤ (swapIn a (.inr (e, z, q))).1.1 2 := by
      change ¬ z + 1 + 2 * q 0 + e.val ≤ z
      omega
    let n := z + 1 + 2 * q 0 + e.val - z - 1
    have he := e.isLt
    have hm : n % 2 = e.val := by dsimp only [n]; omega
    have hd : n / 2 = q 0 := by dsimp only [n]; omega
    dsimp only [swapOut]
    rw [if_neg h]
    apply congrArg Sum.inr
    apply Prod.ext
    · exact Fin.ext hm
    · apply Prod.ext
      · rfl
      · funext i
        fin_cases i
        · exact hd
        · change q 0 + q 1 + sShift a e.val - (n / 2 + sShift a (n % 2)) = q 1
          rw [hd, hm] <;> omega

private def swapEquiv0 : Tp (swap 0 1) 0 ≃ SwapCode where
  toFun := swapOut
  invFun := swapIn 0
  left_inv := swapLeft 0 (by decide)
  right_inv := swapRight 0

private def swapEquiv1 : Tp (swap 0 1) 1 ≃ SwapCode where
  toFun := swapOut
  invFun := swapIn 1
  left_inv := swapLeft 1 (by decide)
  right_inv := swapRight 1

theorem tps_0 : ∃ e : Tp (swap 0 1) 0 ≃ ((Fin 2 → ℕ) × ℕ) ⊕ (Fin 2 × (ℕ × (Fin 2 → ℕ))),
    ∀ t, dT t = Sum.elim (fun s => 1 * ∑ i, s.1 i + 2 * s.2)
      (fun s => ![2, 2] s.1 + (1 * s.2.1 + 2 * ∑ i, s.2.2 i)) (e t) := by
  refine ⟨swapEquiv0, fun t => ?_⟩
  obtain ⟨s, rfl⟩ := swapEquiv0.symm.surjective t
  simp only [swapEquiv0.apply_symm_apply]
  change dT (swapIn 0 s) = _
  rcases s with ⟨y, b⟩ | ⟨e, z, q⟩
  · simp [dT, swapIn, swapMk, Fin.sum_univ_succ] <;> omega
  · fin_cases e <;> simp [dT, swapIn, swapMk, sShift, Fin.sum_univ_succ] <;> omega

theorem tps_1 : ∃ e : Tp (swap 0 1) 1 ≃ ((Fin 2 → ℕ) × ℕ) ⊕ (Fin 2 × (ℕ × (Fin 2 → ℕ))),
    ∀ t, dT t = Sum.elim (fun s => 1 * ∑ i, s.1 i + 2 * s.2)
      (fun s => ![0, 2] s.1 + (1 * s.2.1 + 2 * ∑ i, s.2.2 i)) (e t) := by
  refine ⟨swapEquiv1, fun t => ?_⟩
  obtain ⟨s, rfl⟩ := swapEquiv1.symm.surjective t
  simp only [swapEquiv1.apply_symm_apply]
  change dT (swapIn 1 s) = _
  rcases s with ⟨y, b⟩ | ⟨e, z, q⟩
  · simp [dT, swapIn, swapMk, Fin.sum_univ_succ] <;> omega
  · fin_cases e <;> simp [dT, swapIn, swapMk, sShift, Fin.sum_univ_succ] <;> omega

/-! p = finRotate 3: r = (ρ, ρ, ρ), degree 3ρ, and j = 3q + ε. -/

private abbrev CycleCode := Fin 3 × (Fin 2 → ℕ)

private def cShift (a e : ℕ) : ℕ := if e ≤ a then 0 else 1

private def cycleOut {a : ℕ} (t : Tp (finRotate 3) a) : CycleCode :=
  let j := t.1.2
  (⟨j % 3, Nat.mod_lt _ (by decide)⟩, ![j / 3, t.1.1 0 - (j / 3 + cShift a (j % 3))])

private def cycleIn (a : ℕ) (s : CycleCode) : Tp (finRotate 3) a :=
  let b := s.2 0 + s.2 1 + cShift a s.1.val
  ⟨((fun _ => b), 3 * s.2 0 + s.1.val), by
    change 3 * s.2 0 + s.1.val ≤ b + b + b + a
    have he := s.1.isLt
    dsimp only [b, cShift]
    split_ifs <;> omega, fun _ => rfl⟩

private theorem cycleLeft (a : ℕ) (ha : a ≤ 1) (t : Tp (finRotate 3) a) :
    cycleIn a (cycleOut t) = t := by
  have hb := t.2.1
  have h10 : t.1.1 1 = t.1.1 0 := by
    simpa only [show finRotate 3 (0 : Fin 3) = 1 by decide] using t.2.2 0
  have h21 : t.1.1 2 = t.1.1 1 := by
    simpa only [show finRotate 3 (1 : Fin 3) = 2 by decide] using t.2.2 1
  let j := t.1.2
  have hr : j / 3 + (t.1.1 0 - (j / 3 + cShift a (j % 3))) +
      cShift a (j % 3) = t.1.1 0 := by
    dsimp only [j, cShift]
    split_ifs <;> omega
  apply tpExt
  · exact hr
  · exact hr.trans h10.symm
  · exact hr.trans (h21.trans h10).symm
  · change 3 * (j / 3) + j % 3 = j
    omega

private theorem cycleRight (a : ℕ) (s : CycleCode) : cycleOut (cycleIn a s) = s := by
  rcases s with ⟨e, q⟩
  have he := e.isLt
  let j := 3 * q 0 + e.val
  have hm : j % 3 = e.val := by dsimp only [j]; omega
  have hd : j / 3 = q 0 := by dsimp only [j]; omega
  apply tagExt
  · exact hm
  · intro i
    fin_cases i
    · exact hd
    · change q 0 + q 1 + cShift a e.val - (j / 3 + cShift a (j % 3)) = q 1
      rw [hd, hm] <;> omega

private def cycleEquiv0 : Tp (finRotate 3) 0 ≃ CycleCode where
  toFun := cycleOut
  invFun := cycleIn 0
  left_inv := cycleLeft 0 (by decide)
  right_inv := cycleRight 0

private def cycleEquiv1 : Tp (finRotate 3) 1 ≃ CycleCode where
  toFun := cycleOut
  invFun := cycleIn 1
  left_inv := cycleLeft 1 (by decide)
  right_inv := cycleRight 1

theorem tpc_0 : ∃ e : Tp (finRotate 3) 0 ≃ Fin 3 × (Fin 2 → ℕ),
    ∀ t, dT t = ![0, 3, 3] (e t).1 + 3 * ∑ i, (e t).2 i := by
  refine ⟨cycleEquiv0, fun t => ?_⟩
  obtain ⟨⟨e, q⟩, rfl⟩ := cycleEquiv0.symm.surjective t
  simp only [cycleEquiv0.apply_symm_apply]
  change dT (cycleIn 0 (e, q)) = _
  fin_cases e <;> simp [dT, cycleIn, cShift, Fin.sum_univ_succ] <;> omega

theorem tpc_1 : ∃ e : Tp (finRotate 3) 1 ≃ Fin 3 × (Fin 2 → ℕ),
    ∀ t, dT t = ![0, 0, 3] (e t).1 + 3 * ∑ i, (e t).2 i := by
  refine ⟨cycleEquiv1, fun t => ?_⟩
  obtain ⟨⟨e, q⟩, rfl⟩ := cycleEquiv1.symm.surjective t
  simp only [cycleEquiv1.apply_symm_apply]
  change dT (cycleIn 1 (e, q)) = _
  fin_cases e <;> simp [dT, cycleIn, cShift, Fin.sum_univ_succ] <;> omega

end Stapledon122
