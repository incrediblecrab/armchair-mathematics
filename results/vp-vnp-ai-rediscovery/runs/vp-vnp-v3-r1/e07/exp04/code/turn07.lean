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

section

theorem bp_rank_factor {K I J : Type} [Field K] [Fintype I] [Fintype J]
    (A : Matrix I J K) :
    ∃ (U : Matrix I (Fin A.rank) K) (W : Matrix (Fin A.rank) J K), A = U * W := by
  classical
  let S := Submodule.span K (Set.range A.col)
  let c (j : J) : S := ⟨A.col j, Submodule.subset_span ⟨j, rfl⟩⟩
  let b := Module.finBasis K S
  have h : A.rank = Module.finrank K S := A.rank_eq_finrank_span_cols
  rw [h]
  refine ⟨fun i u => (b u).val i, fun u j => b.repr (c j) u, ?_⟩
  ext i j
  let ev : S →ₗ[K] K := (LinearMap.proj i).comp S.subtype
  have hh := congrArg ev (b.sum_repr (c j))
  change A i j = ∑ u, ev (b u) * (b.repr (c j)) u
  calc
    _ = ev (c j) := rfl
    _ = ∑ u, (b.repr (c j)) u * ev (b u) := by
      simpa only [map_sum, map_smul, smul_eq_mul] using hh.symm
    _ = _ := Finset.sum_congr rfl fun _ _ => mul_comm _ _

noncomputable def bpLinear {K V I : Type} [CommSemiring K] [Fintype I]
    (L : I → MvPolynomial V K) (u : I → K) : MvPolynomial V K :=
  ∑ i, C (u i) * L i

noncomputable def bpRead {K V I J : Type} [CommSemiring K] [Fintype I] [Fintype J]
    (L : I → MvPolynomial V K) (R : J → MvPolynomial V K)
    (A : Matrix I J K) : MvPolynomial V K :=
  ∑ i, ∑ j, C (A i j) * (L i * R j)

theorem bp_cycle_sum {I J T M : Type} [Fintype I] [Fintype J] [Fintype T]
    [AddCommMonoid M] (H : I → J → T → M) :
    (∑ i, ∑ j, ∑ k, H i j k) = ∑ k, ∑ i, ∑ j, H i j k := by
  calc
    _ = ∑ i, ∑ k, ∑ j, H i j k := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem bpRead_mul {K V I J T : Type} [CommSemiring K]
    [Fintype I] [Fintype J] [Fintype T]
    (L : I → MvPolynomial V K) (R : J → MvPolynomial V K)
    (U : Matrix I T K) (W : Matrix T J K) :
    bpRead L R (U * W) =
      ∑ k, bpLinear L (fun i => U i k) * bpLinear R (W k) := by
  classical
  simp only [bpRead, bpLinear, Matrix.mul_apply, map_sum, map_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [bp_cycle_sum]
  apply Finset.sum_congr rfl
  intro k _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem bp_budget_iff {K V D : Type} [Field K] [Fintype D]
    {I J : D → Type} [∀ z, Fintype (I z)] [∀ z, Fintype (J z)]
    (L : ∀ z, I z → MvPolynomial V K) (R : ∀ z, J z → MvPolynomial V K)
    (p : MvPolynomial V K) (t : ℕ) :
    (∃ A : ∀ z, Matrix (I z) (J z) K,
      (∑ z, (A z).rank) ≤ t ∧ p = ∑ z, bpRead (L z) (R z) (A z)) ↔
    ∃ (m : D → ℕ) (u : ∀ z, Fin (m z) → I z → K) (w : ∀ z, Fin (m z) → J z → K),
      (∑ z, m z) ≤ t ∧
        p = ∑ z, ∑ k, bpLinear (L z) (u z k) * bpLinear (R z) (w z k) := by
  classical
  constructor
  · rintro ⟨A, ht, hp⟩
    choose U W h using fun z => bp_rank_factor (A z)
    refine ⟨fun z => (A z).rank, fun z k i => U z i k, W, ht, hp.trans ?_⟩
    exact Finset.sum_congr rfl fun z _ =>
      (congrArg (bpRead (L z) (R z)) (h z)).trans (bpRead_mul _ _ _ _)
  · rintro ⟨m, u, w, ht, hp⟩
    let U (z : D) : Matrix (I z) (Fin (m z)) K := fun i k => u z k i
    let W (z : D) : Matrix (Fin (m z)) (J z) K := w z
    have hr (z : D) : (U z * W z).rank ≤ m z := by
      exact (Matrix.rank_mul_le_left (U z) (W z)).trans (by simpa using (U z).rank_le_card_width)
    exact ⟨fun z => U z * W z, (Finset.sum_le_sum fun z _ => hr z).trans ht,
      hp.trans (Finset.sum_congr rfl fun z _ => (bpRead_mul (L z) (R z) (U z) (W z)).symm)⟩

abbrev bpExp (V : Type) (n : ℕ) := {a : V →₀ ℕ // Finsupp.degree a = n}

noncomputable instance bpExpFintype (V : Type) [Fintype V] (n : ℕ) :
    Fintype (bpExp V n) := by
  classical
  let e (a : bpExp V n) (i : V) : Fin (n+1) :=
    ⟨a.val i, Nat.lt_succ_of_le ((Finsupp.le_degree i a.val).trans_eq a.property)⟩
  apply Fintype.ofInjective e
  intro a b hab
  apply Subtype.ext
  ext i
  exact congrArg Fin.val (congrFun hab i)

noncomputable def bpMon (K V : Type) [CommSemiring K] (n : ℕ) (a : bpExp V n) :
    MvPolynomial V K := monomial a.val 1

theorem bpRead_coeff {K V : Type} [Field K] [Fintype V] [DecidableEq V] {i j : ℕ}
    (A : Matrix (bpExp V i) (bpExp V j) K) (a : V →₀ ℕ) :
    (bpRead (bpMon K V i) (bpMon K V j) A).coeff a =
      ∑ u, ∑ v, if u.val + v.val = a then A u v else 0 := by
  classical
  simp [bpRead, bpMon, C_mul_monomial, coeff_monomial, eq_comm]

theorem bpMon_linear_coeff {K V : Type} [Field K] [Fintype V] {n : ℕ}
    (u : bpExp V n → K) (a : V →₀ ℕ) :
    (bpLinear (bpMon K V n) u).coeff a =
      if h : Finsupp.degree a = n then u ⟨a,h⟩ else 0 := by
  classical
  simp only [bpLinear, bpMon, C_mul_monomial, mul_one, coeff_sum, coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨a,h⟩ : bpExp V n)]
    · simp
    · intro b _ hb
      have hh : b.val ≠ a := fun he => hb (Subtype.ext he)
      simp [hh]
    · simp
  · apply Finset.sum_eq_zero
    intro b _
    have hh : b.val ≠ a := fun he => h (he ▸ b.property)
    simp [hh]

theorem bpMon_linear_repr {K V : Type} [Field K] [Fintype V] {n : ℕ}
    {q : MvPolynomial V K} (hq : q.IsHomogeneous n) :
    bpLinear (bpMon K V n) (fun u => q.coeff u.val) = q := by
  apply MvPolynomial.ext
  intro a
  rw [bpMon_linear_coeff]
  split_ifs with h
  · rfl
  · exact (hq.coeff_eq_zero h).symm

theorem bpMon_linear_homogeneous {K V : Type} [Field K] [Fintype V] {n : ℕ}
    (u : bpExp V n → K) :
    (bpLinear (bpMon K V n) u).IsHomogeneous n := by
  classical
  simp only [bpLinear, bpMon, C_mul_monomial, mul_one]
  exact MvPolynomial.IsHomogeneous.sum _ _ _ fun a _ => isHomogeneous_monomial _ a.property

set_option maxHeartbeats 800000 in
theorem bp_split_budget {K V D : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype D]
    (i j : D → ℕ) (p : MvPolynomial V K) (t : ℕ) :
    (∃ A : ∀ z, Matrix (bpExp V (i z)) (bpExp V (j z)) K,
      (∑ z, (A z).rank) ≤ t ∧ ∀ a : V →₀ ℕ, p.coeff a =
        ∑ z, ∑ u, ∑ v, if u.val + v.val = a then A z u v else 0) ↔
    ∃ (m : D → ℕ) (u w : ∀ z, Fin (m z) → MvPolynomial V K),
      (∑ z, m z) ≤ t ∧ (∀ z k, (u z k).IsHomogeneous (i z)) ∧
      (∀ z k, (w z k).IsHomogeneous (j z)) ∧ p = ∑ z, ∑ k, u z k * w z k := by
  classical
  have read_iff (A : ∀ z, Matrix (bpExp V (i z)) (bpExp V (j z)) K) :
      p = (∑ z, bpRead (bpMon K V (i z)) (bpMon K V (j z)) (A z)) ↔
      ∀ a : V →₀ ℕ, p.coeff a =
        ∑ z, ∑ u, ∑ v, if u.val + v.val = a then A z u v else 0 := by
    constructor
    · intro h a
      simpa only [coeff_sum, bpRead_coeff] using
        congrArg (fun q : MvPolynomial V K => q.coeff a) h
    · intro h
      apply MvPolynomial.ext
      intro a
      simpa only [coeff_sum, bpRead_coeff] using h a
  have B := bp_budget_iff (fun z => bpMon K V (i z)) (fun z => bpMon K V (j z)) p t
  constructor
  · rintro ⟨A, ht, ha⟩
    obtain ⟨m, u, w, hm, he⟩ := B.mp ⟨A, ht, (read_iff A).mpr ha⟩
    exact ⟨m, fun z k => bpLinear (bpMon K V (i z)) (u z k),
      fun z k => bpLinear (bpMon K V (j z)) (w z k), hm,
      fun z k => bpMon_linear_homogeneous (u z k),
      fun z k => bpMon_linear_homogeneous (w z k), he⟩
  · rintro ⟨m, u, w, hm, hu, hw, he⟩
    obtain ⟨A, ht, ha⟩ := B.mpr
      ⟨m, fun z k a => (u z k).coeff a.val, fun z k a => (w z k).coeff a.val, hm,
        he.trans (Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun k _ =>
          congrArg₂ (· * ·) (bpMon_linear_repr (hu z k)).symm (bpMon_linear_repr (hw z k)).symm)⟩
    exact ⟨A, ht, (read_iff A).mp ha⟩

variable {K V : Type} [Field K]

theorem bp_homogeneous_origin {n : ℕ} (hn : 0 < n)
    {q : MvPolynomial V K} (hq : q.IsHomogeneous n) : constantCoeff q = 0 := by
  rw [constantCoeff_eq]
  exact hq.coeff_eq_zero (by simpa only [map_zero] using Nat.ne_of_lt hn)

noncomputable def bpCoord (K : Type) [Field K] (s : Finset V) : Ideal (MvPolynomial V K) :=
  Ideal.span (X '' (s : Set V))

noncomputable def bpKill (K : Type) [Field K] (s : Finset V) :
    MvPolynomial V K →ₐ[K] MvPolynomial V K := by
  classical
  exact aeval (fun v => if v ∈ s then 0 else X v)

theorem bpCoord_eq_ker (s : Finset V) :
    bpCoord K s = RingHom.ker (bpKill K s).toRingHom := by
  classical
  let q := Ideal.Quotient.mkₐ K (bpCoord K s)
  have he : q.comp (bpKill K s) = q := by
    ext1 v
    by_cases hv : v ∈ s
    · have hq : q (X v) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.subset_span ⟨v, hv, rfl⟩)
      simp [bpKill, hv, hq]
    · simp [bpKill, hv]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨v, hv, rfl⟩
    change bpKill K s (X v) = 0
    simpa [bpKill] using hv
  · intro p hp
    change bpKill K s p = 0 at hp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q p = 0
    rw [← he, AlgHom.comp_apply, hp, map_zero]

theorem bpCoord_height [Fintype V] (s : Finset V) :
    (s.card : ℕ∞) ≤ (bpCoord K s).height := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert v s hv ih =>
    letI : (bpCoord K s).IsPrime := by rw [bpCoord_eq_ker]; apply RingHom.ker_isPrime
    letI : (bpCoord K (insert v s)).IsPrime := by rw [bpCoord_eq_ker]; apply RingHom.ker_isPrime
    have hlt : bpCoord K s < bpCoord K (insert v s) := by
      apply lt_of_le_of_ne
      · exact Ideal.span_mono (Set.image_mono (by intro x hx; exact Finset.mem_insert_of_mem hx))
      · intro he
        have hx : X v ∈ bpCoord K (insert v s) :=
          Ideal.subset_span ⟨v, Finset.mem_insert_self _ _, rfl⟩
        rw [← he, bpCoord_eq_ker] at hx
        change bpKill K s (X v) = 0 at hx
        simp [bpKill, hv] at hx
    rw [Finset.card_insert_of_notMem hv, Nat.cast_add, Nat.cast_one]
    exact (add_le_add ih (le_refl (1 : ℕ∞))).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime hlt)

noncomputable def bpTerm (K : Type) [Field K] {h : ℕ} (i : Fin h) :
    MvPolynomial (Fin h × Fin 4) K :=
  X (i, 0) * X (i, 1) * X (i, 2) * X (i, 3)

noncomputable def bpQuart (K : Type) [Field K] (h : ℕ) :
    MvPolynomial (Fin h × Fin 4) K := ∑ i, bpTerm K i

theorem bpQuart_deriv {h : ℕ} (i : Fin h) (j : Fin 4) :
    pderiv (i,j) (bpQuart K h) = pderiv (i,j) (bpTerm K i) := by
  classical
  rw [bpQuart, map_sum]
  apply Finset.sum_eq_single i
  · intro k _ hk
    simp [bpTerm, pderiv_X, hk]
  · simp

theorem bpQuart_two {h : ℕ} (p : Ideal (MvPolynomial (Fin h × Fin 4) K))
    (hp : p.IsPrime) (hg : ∀ i j, pderiv (i,j) (bpQuart K h) ∈ p) (i : Fin h) :
    ∃ a b : Fin 4, a ≠ b ∧ X (i,a) ∈ p ∧ X (i,b) ∈ p := by
  classical
  have hex (j : Fin 4) : ∃ k : Fin 4, k ≠ j ∧ X (i,k) ∈ p := by
    have hh := hg i j
    rw [bpQuart_deriv] at hh
    fin_cases j <;>
      simp +decide [bpTerm, pderiv_X, hp.mul_mem_iff_mem_or_mem, or_assoc] at hh <;>
      rcases hh with ha | ha | ha <;>
      first | exact ⟨0, by decide, ha⟩ | exact ⟨1, by decide, ha⟩
            | exact ⟨2, by decide, ha⟩ | exact ⟨3, by decide, ha⟩
  obtain ⟨a, _, ha⟩ := hex 0
  obtain ⟨b, hba, hb⟩ := hex a
  exact ⟨a, b, Ne.symm hba, ha, hb⟩

theorem bpQuart_height {h : ℕ} (p : Ideal (MvPolynomial (Fin h × Fin 4) K))
    (hp : p.IsPrime) (hg : ∀ i j, pderiv (i,j) (bpQuart K h) ∈ p) :
    ((h * 2 : ℕ) : ℕ∞) ≤ p.height := by
  classical
  choose a b hab ha hb using bpQuart_two p hp hg
  let f (z : Fin h × Bool) : Fin h × Fin 4 := (z.1, if z.2 then a z.1 else b z.1)
  have hf : Function.Injective f := by
    rintro ⟨i,u⟩ ⟨j,v⟩ he
    have hij : i = j := congrArg Prod.fst he
    subst j
    have hs := congrArg Prod.snd he
    cases u <;> cases v <;> first | rfl | simp [f, hab i, Ne.symm (hab i)] at hs
  let s := Finset.univ.image f
  have hc : s.card = h * 2 := by simp [s, Finset.card_image_of_injective _ hf]
  have hle : bpCoord K s ≤ p := by
    apply Ideal.span_le.mpr
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨⟨i,t⟩, _, rfl⟩ := Finset.mem_image.mp (show v ∈ Finset.univ.image f from hv)
    cases t
    · exact hb i
    · exact ha i
  rw [← hc]
  exact (bpCoord_height (K := K) s).trans (Ideal.height_mono hle)

theorem bpQuart_product_lb {h t : ℕ}
    (u w : Fin t → MvPolynomial (Fin h × Fin 4) K)
    (hu : ∀ k, constantCoeff (u k) = 0) (hw : ∀ k, constantCoeff (w k) = 0)
    (he : bpQuart K h = ∑ k, u k * w k) : h ≤ t := by
  classical
  let g (z : Fin t × Bool) := if z.2 then u z.1 else w z.1
  let s := Finset.univ.image g
  let I : Ideal (MvPolynomial (Fin h × Fin 4) K) := Ideal.span (s : Set _)
  have hm (k : Fin t) (b : Bool) : g (k,b) ∈ I :=
    Ideal.subset_span (show g (k,b) ∈ s from Finset.mem_image.mpr ⟨(k,b), Finset.mem_univ _, rfl⟩)
  let c := (constantCoeff : MvPolynomial (Fin h × Fin 4) K →+* K)
  have hle : I ≤ RingHom.ker c := by
    apply Ideal.span_le.mpr
    intro x hx
    obtain ⟨⟨k,b⟩, _, rfl⟩ := Finset.mem_image.mp (show x ∈ Finset.univ.image g from hx)
    cases b
    · exact hw k
    · exact hu k
  have hI : I ≠ ⊤ := ne_top_of_le_ne_top (RingHom.ker_isPrime c).ne_top hle
  obtain ⟨⟨p,hp⟩⟩ := Ideal.nonempty_minimalPrimes hI
  have hpP : p.IsPrime := hp.1.1
  have hIp : I ≤ p := hp.1.2
  have hgrad (i : Fin h) (j : Fin 4) : pderiv (i,j) (bpQuart K h) ∈ p := by
    rw [he, map_sum]
    apply p.sum_mem
    intro k _
    rw [pderiv_mul]
    exact p.add_mem (p.mul_mem_left _ (hIp (hm k false))) (p.mul_mem_right _ (hIp (hm k true)))
  have hub : p.height ≤ (s.card : ℕ∞) := by
    simpa using Ideal.height_le_ncard_of_mem_minimalPrimes_span s.finite_toSet hp
  have hc : h * 2 ≤ s.card := ENat.natCast_le_natCast.mp ((bpQuart_height p hpP hgrad).trans hub)
  have hs : s.card ≤ t * 2 := by
    calc
      _ ≤ (Finset.univ : Finset (Fin t × Bool)).card := Finset.card_image_le
      _ = _ := by simp
  omega

theorem bpQuart_min (h : ℕ) :
    IsLeast {t : ℕ | ∃ u w : Fin t → MvPolynomial (Fin h × Fin 4) K,
      (∀ k, (u k).IsHomogeneous 2) ∧ (∀ k, (w k).IsHomogeneous 2) ∧
      bpQuart K h = ∑ k, u k * w k} h := by
  constructor
  · refine ⟨fun k => X (k,0) * X (k,1), fun k => X (k,2) * X (k,3), ?_, ?_, ?_⟩
    · intro k
      exact (isHomogeneous_X K (k, (0 : Fin 4))).mul (isHomogeneous_X K (k, (1 : Fin 4)))
    · intro k
      exact (isHomogeneous_X K (k, (2 : Fin 4))).mul (isHomogeneous_X K (k, (3 : Fin 4)))
    · change (∑ i : Fin h, bpTerm K i) = _
      exact Finset.sum_congr rfl fun i _ => by simp only [bpTerm, mul_assoc]
  · rintro t ⟨u, w, hu, hw, he⟩
    exact bpQuart_product_lb u w (fun k => bp_homogeneous_origin (by decide) (hu k))
      (fun k => bp_homogeneous_origin (by decide) (hw k)) he

set_option maxHeartbeats 800000 in
theorem bpQuart_matrix_budget (h t : ℕ) :
    (∃ A : Matrix (bpExp (Fin h × Fin 4) 2) (bpExp (Fin h × Fin 4) 2) K,
      A.rank ≤ t ∧ bpQuart K h =
        bpRead (bpMon K (Fin h × Fin 4) 2) (bpMon K (Fin h × Fin 4) 2) A) ↔ h ≤ t := by
  classical
  let L := bpMon K (Fin h × Fin 4) 2
  constructor
  · rintro ⟨A, ht, he⟩
    obtain ⟨U, W, hA⟩ := bp_rank_factor A
    have hr : h ≤ A.rank := by
      apply (bpQuart_min (K := K) h).2
      exact ⟨fun k => bpLinear L (fun i => U i k), fun k => bpLinear L (W k),
        fun k => bpMon_linear_homogeneous (fun i => U i k),
        fun k => bpMon_linear_homogeneous (W k),
        he.trans ((congrArg (bpRead L L) hA).trans (bpRead_mul L L U W))⟩
    exact hr.trans ht
  · intro ht
    obtain ⟨u,w,hu,hw,he⟩ := (bpQuart_min (K := K) h).1
    let U : Matrix (bpExp (Fin h × Fin 4) 2) (Fin h) K := fun a k => (u k).coeff a.val
    let W : Matrix (Fin h) (bpExp (Fin h × Fin 4) 2) K := fun k a => (w k).coeff a.val
    refine ⟨U * W, ?_, he.trans ?_⟩
    · calc
        (U * W).rank ≤ U.rank := Matrix.rank_mul_le_left U W
        _ ≤ h := by simpa using U.rank_le_card_width
        _ ≤ t := ht
    · rw [bpRead_mul]
      exact Finset.sum_congr rfl fun k _ => congrArg₂ (· * ·)
        (bpMon_linear_repr (hu k)).symm (bpMon_linear_repr (hw k)).symm

end



end Problem
