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

namespace LBMatrix

def dot {H K : Type} [Fintype H] [Field K] (a v : H → K) : K := ∑ h, a h * v h

def KerEq {K I Q : Type} [Field K] [Fintype I] [Fintype Q]
    (μ : K) (O : I → (I ⊕ Q) → K) (L R : Q → (I ⊕ Q) → K)
    (lp rt : Q → K) (v : (I ⊕ Q) → K) : Prop :=
  (∀ i, dot (O i) v = μ * v (.inl i)) ∧
    ∀ j, v (.inr j) = rt j * dot (L j) v + lp j * dot (R j) v

end LBMatrix

namespace LBFinite

open LBMatrix

structure Aff (K H : Type) where
  bias : K
  wt : H → K

noncomputable def realize {K H I : Type} [Field K] [Fintype H] (a : Aff K H)
    (Y : H → MvPolynomial I K) : MvPolynomial I K :=
  C a.bias + ∑ h, C (a.wt h) * Y h

structure Tape (K I : Type) [Field K] [Fintype I] (q : ℕ)
    (f : I → MvPolynomial I K) where
  z : Fin q → MvPolynomial I K
  L : Fin q → Aff K (I ⊕ Fin q)
  R : Fin q → Aff K (I ⊕ Fin q)
  O : I → Aff K (I ⊕ Fin q)
  earlier : ∀ t j, t ≤ j → (L t).wt (.inr j) = 0 ∧ (R t).wt (.inr j) = 0
  gate : ∀ t, z t = realize (L t) (Sum.elim X z) * realize (R t) (Sum.elim X z)
  output : ∀ i, realize (O i) (Sum.elim X z) = f i

theorem affine_diff {K H I : Type} [Field K] [Fintype H] (a : Aff K H)
    (Y : H → MvPolynomial I K) (p t : I → K) :
    eval p (realize a Y) - eval t (realize a Y) =
      dot a.wt (fun h => eval p (Y h) - eval t (Y h)) := by
  simp only [realize, dot, map_add, map_sum, map_mul, eval_C, mul_sub,
    Finset.sum_sub_distrib]
  ring

noncomputable def dir {K I : Type} [Field K] [Fintype I] (p v : I → K)
    (f : MvPolynomial I K) : K :=
  ∑ i, eval p (pderiv i f) * v i

theorem dir_X {K I : Type} [Field K] [Fintype I] (p v : I → K) (j : I) :
    dir p v (X j) = v j := by
  classical
  unfold dir
  rw [Finset.sum_eq_single j]
  · simp [pderiv_X]
  · intro i _ hij
    simp [pderiv_X, Pi.single_eq_of_ne hij.symm]
  · simp

theorem dir_C {K I : Type} [Field K] [Fintype I] (p v : I → K) (a : K) :
    dir p v (C a) = 0 := by simp [dir]

theorem dir_add {K I : Type} [Field K] [Fintype I] (p v : I → K)
    (f g : MvPolynomial I K) : dir p v (f + g) = dir p v f + dir p v g := by
  simp [dir, add_mul, Finset.sum_add_distrib]

theorem dir_mul {K I : Type} [Field K] [Fintype I] (p v : I → K)
    (f g : MvPolynomial I K) : dir p v (f * g) =
      eval p f * dir p v g + eval p g * dir p v f := by
  simp only [dir, Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem dir_sum {K I H : Type} [Field K] [Fintype I] [Fintype H] (p v : I → K)
    (Y : H → MvPolynomial I K) : dir p v (∑ h, Y h) = ∑ h, dir p v (Y h) := by
  simp only [dir, map_sum, Finset.sum_mul]
  exact Finset.sum_comm

theorem dir_aff {K H I : Type} [Field K] [Fintype H] [Fintype I] (a : Aff K H)
    (Y : H → MvPolynomial I K) (p v : I → K) :
    dir p v (realize a Y) = dot a.wt (fun h => dir p v (Y h)) := by
  simp [realize, dot, dir_add, dir_C, dir_sum, dir_mul]

theorem dot_earlier {K I : Type} [Field K] [Fintype I] {q : ℕ}
    (a : Aff K (I ⊕ Fin q)) (t : Fin q) (ha : ∀ j, t ≤ j → a.wt (.inr j) = 0)
    {v w : I ⊕ Fin q → K} (hi : ∀ i, v (.inl i) = w (.inl i))
    (hj : ∀ j < t, v (.inr j) = w (.inr j)) : dot a.wt v = dot a.wt w := by
  unfold dot
  apply Finset.sum_congr rfl
  rintro (i | j) _
  · rw [hi]
  · by_cases h : j < t
    · rw [hj j h]
    · simp [ha j (le_of_not_gt h)]

theorem dir_X_pow {K I : Type} [Field K] [Fintype I] (p v : I → K) (i : I) (m : ℕ) :
    dir p v ((X i)^m) = ((m : K) * p i ^ (m-1)) * v i := by
  induction m with
  | zero => simp [dir]
  | succ m ih =>
    rw [pow_succ, dir_mul, dir_X, ih, map_pow, eval_X]
    cases m with
    | zero => simp
    | succ m =>
      simp only [Nat.succ_sub_one, Nat.cast_succ, pow_succ]
      ring

theorem tape_kernels {K I S : Type} [Field K] [Fintype I] {q n : ℕ}
    (T : Tape K I q (fun i => (X i)^n))
    (x : S → I → K) (hinj : Function.Injective x) (μ b : K)
    (hfiber : ∀ p i, x p i ^ n = μ * x p i + b)
    (hsep : ∀ p i, (n : K) * x p i ^ (n-1) - μ ≠ 0) :
    ∃ left right : S → Fin q → K,
      (∀ t v, KerEq μ (fun i => (T.O i).wt) (fun j => (T.L j).wt)
        (fun j => (T.R j).wt) (left t) (right t) v → v = 0) ∧
      ∀ p t : S, p ≠ t → ∃ v, v ≠ 0 ∧ KerEq μ (fun i => (T.O i).wt)
        (fun j => (T.L j).wt) (fun j => (T.R j).wt) (left p) (right t) v := by
  classical
  let Y : I ⊕ Fin q → MvPolynomial I K := Sum.elim X T.z
  let E (p : S) (a : Aff K (I ⊕ Fin q)) := eval (x p) (realize a Y)
  refine ⟨fun p j => E p (T.L j), fun p j => E p (T.R j), ?_, ?_⟩
  · intro p v hv
    let u (i : I) := v (.inl i)
    let w (a : I ⊕ Fin q) := dir (x p) u (Y a)
    have hbase (i : I) : v (.inl i) = w (.inl i) := (dir_X (x p) u i).symm
    have aux : ∀ m : ℕ, ∀ j : Fin q, j.val < m → v (.inr j) = w (.inr j) := by
      intro m
      induction m with
      | zero => intro j hj; omega
      | succ m ih =>
        intro j hj
        have prev (k : Fin q) (hk : k < j) : v (.inr k) = w (.inr k) := by
          apply ih
          change k.val < j.val at hk
          omega
        have hl := dot_earlier (T.L j) j (fun k h => (T.earlier j k h).1) hbase prev
        have hr := dot_earlier (T.R j) j (fun k h => (T.earlier j k h).2) hbase prev
        rw [hv.2 j, hl, hr]
        change E p (T.R j) * dot (T.L j).wt w + E p (T.L j) * dot (T.R j).wt w =
          dir (x p) u (T.z j)
        rw [T.gate j, dir_mul]
        change E p (T.R j) * dot (T.L j).wt w + E p (T.L j) * dot (T.R j).wt w =
          E p (T.L j) * dir (x p) u (realize (T.R j) Y) +
          E p (T.R j) * dir (x p) u (realize (T.L j) Y)
        rw [dir_aff, dir_aff]
        exact add_comm _ _
    have hvw : v = w := by
      funext a
      cases a with
      | inl i => exact hbase i
      | inr j => exact aux q j j.isLt
    have hu : u = 0 := by
      funext i
      have eqn : ((n : K) * x p i ^ (n-1)) * u i = μ * u i := calc
        _ = dir (x p) u ((X i)^n) := (dir_X_pow _ _ _ _).symm
        _ = dir (x p) u (realize (T.O i) Y) := congrArg _ (T.output i).symm
        _ = dot (T.O i).wt w := dir_aff _ _ _ _
        _ = dot (T.O i).wt v := congrArg _ hvw.symm
        _ = _ := hv.1 i
      have hz : ((n : K) * x p i ^ (n-1) - μ) * u i = 0 := by linear_combination eqn
      exact (mul_eq_zero.mp hz).resolve_left (hsep p i)
    rw [hvw]
    funext a
    simp [w, hu, dir]
  · intro p t hpt
    let δ (a : I ⊕ Fin q) := eval (x p) (Y a) - eval (x t) (Y a)
    have hD (a : Aff K (I ⊕ Fin q)) : dot a.wt δ = E p a - E t a :=
      (affine_diff a Y (x p) (x t)).symm
    have hinput (i : I) : δ (.inl i) = x p i - x t i := by simp [δ, Y]
    refine ⟨δ, ?_, ?_, ?_⟩
    · intro hz
      apply hpt
      apply hinj
      funext i
      apply sub_eq_zero.mp
      exact (hinput i).symm.trans (congrFun hz (.inl i))
    · intro i
      rw [hD, hinput]
      change eval (x p) (realize (T.O i) (Sum.elim X T.z)) -
        eval (x t) (realize (T.O i) (Sum.elim X T.z)) = _
      rw [T.output i]
      simp only [map_pow, eval_X, hfiber]
      ring
    · intro j
      rw [hD, hD]
      change eval (x p) (T.z j) - eval (x t) (T.z j) = _
      rw [T.gate j]
      simp only [map_mul]
      change E p (T.L j) * E p (T.R j) - E t (T.L j) * E t (T.R j) = _
      ring

end LBFinite



end Problem
