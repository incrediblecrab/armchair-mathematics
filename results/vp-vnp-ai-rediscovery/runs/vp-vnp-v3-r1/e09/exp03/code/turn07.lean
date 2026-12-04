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

noncomputable section
namespace PencilScreen

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R]

def expOf (f : ι → ι) : ι →₀ ℕ := ∑ i, Finsupp.single (f i) 1

theorem exp_eq_iff (f : ι → ι) : expOf f = expOf id ↔ Function.Bijective f := by
  classical
  constructor
  · intro h
    apply (Fintype.bijective_iff_surjective_and_card f).2
    refine ⟨?_, rfl⟩
    intro j
    by_contra hj
    have hh := DFunLike.congr_fun h j
    have hn (i : ι) : f i ≠ j := fun he => hj ⟨i, he⟩
    simp [expOf, Finsupp.finsetSum_apply, Finsupp.single_apply, hn] at hh
  · intro h
    exact (Equiv.ofBijective f h).sum_comp (fun j => Finsupp.single j 1)

def linearForm (w : ι → R) : MvPolynomial ι R :=
  ∑ j, monomial (Finsupp.single j 1) (w j)

theorem prod_mono (s : Finset ι) (f : ι → ι) (v : ι → R) :
    (∏ i ∈ s, monomial (Finsupp.single (f i) 1) (v i)) =
      monomial (∑ i ∈ s, Finsupp.single (f i) 1) (∏ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ih]

theorem coeff_prod_forms (M : Matrix ι ι R) :
    (∏ i, linearForm (M i)).coeff (expOf id) =
      ∑ σ : Equiv.Perm ι, ∏ i, M i (σ i) := by
  classical
  unfold linearForm
  rw [Finset.prod_univ_sum, coeff_sum]
  simp only [Fintype.piFinset_univ, prod_mono, coeff_monomial]
  change (∑ f : ι → ι, if expOf f = expOf id then ∏ i, M i (f i) else 0) = _
  simp only [exp_eq_iff, ← Finset.sum_filter]
  apply Finset.sum_bij (fun f hf => Equiv.ofBijective f (Finset.mem_filter.mp hf).2)
  · simp
  · intro f hf g hg h
    exact congrArg DFunLike.coe h
  · intro σ _
    exact ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩, Equiv.ext fun _ => rfl⟩
  · intros
    rfl

def pencil (A : ι → Matrix ι ι R) : Matrix ι ι (MvPolynomial ι R) :=
  fun i j => linearForm fun k => A k i j

def mixed (A : ι → Matrix ι ι R) : R := (pencil A).det.coeff (expOf id)

def viewM (A : ι → Matrix ι ι R) (σ : Equiv.Perm ι) : Matrix ι ι R :=
  fun i k => A k (σ i) i

theorem pencil_left (A : ι → Matrix ι ι R) (S : Matrix ι ι R) :
    pencil (fun k => S * A k) = (C : R →+* MvPolynomial ι R).mapMatrix S * pencil A := by
  classical
  apply Matrix.ext
  intro i j
  change (∑ k, monomial (Finsupp.single k 1) (∑ q, S i q * A k q j)) =
    ∑ q, C (S i q) * ∑ k, monomial (Finsupp.single k 1) (A k q j)
  simp only [map_sum, Finset.mul_sum, C_mul_monomial]
  exact Finset.sum_comm

theorem mixed_left (A : ι → Matrix ι ι R) (S : Matrix ι ι R) :
    mixed (fun k => S * A k) = S.det * mixed A := by
  unfold mixed
  rw [pencil_left, Matrix.det_mul, ← RingHom.map_det, coeff_C_mul]

variable [CharP R 2]

theorem sign_cast_one (σ : Equiv.Perm ι) : (↑(↑(Equiv.Perm.sign σ) : ℤ) : R) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, CharTwo.neg_eq]

theorem det_no_sign (M : Matrix ι ι R) :
    M.det = ∑ σ : Equiv.Perm ι, ∏ i, M (σ i) i := by
  simp only [Matrix.det_apply', sign_cast_one, one_mul]

theorem mixed_expand (A : ι → Matrix ι ι R) :
    mixed A = ∑ σ : Equiv.Perm ι, (viewM A σ).det := by
  classical
  rw [mixed, det_no_sign, coeff_sum]
  apply Finset.sum_congr rfl
  intro σ _
  change (∏ i, linearForm (viewM A σ i)).coeff _ = _
  rw [coeff_prod_forms, ← Matrix.det_transpose (viewM A σ), det_no_sign]
  rfl

theorem mixed_color (A : ι → Matrix ι ι R) (B : Matrix ι ι R) :
    mixed (fun c i j => ∑ k, A k i j * B k c) = mixed A * B.det := by
  classical
  rw [mixed_expand (fun (c i j : ι) => ∑ k, A k i j * B k c), mixed_expand A, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  exact Matrix.det_mul (viewM A σ) B

theorem view_inv_det (A : ι → Matrix ι ι R) (hs : ∀ k, (A k).IsSymm) (σ : Equiv.Perm ι) :
    (viewM A σ⁻¹).det = (viewM A σ).det := by
  have hh : viewM A σ⁻¹ = (viewM A σ).submatrix (⇑σ⁻¹) id := by
    ext i k
    change A k (σ⁻¹ i) i = A k (σ (σ⁻¹ i)) (σ⁻¹ i)
    simpa using (hs k).apply i (σ⁻¹ i)
  rw [hh, Matrix.det_permute, sign_cast_one, one_mul]

theorem mixed_symm (A : ι → Matrix ι ι R) (hs : ∀ k, (A k).IsSymm) :
    mixed A = (viewM A 1).det := by
  classical
  rw [mixed_expand, ← Finset.sum_erase_add _ _ (Finset.mem_univ (1 : Equiv.Perm ι))]
  suffices hh : ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm ι), (viewM A σ).det = 0 by rw [hh, zero_add]
  apply Finset.sum_involution (fun σ _ => σ⁻¹)
  · intro σ _
    rw [view_inv_det A hs, CharTwo.add_self_eq_zero]
  · intro σ hσ hn he
    have hne := (Finset.mem_erase.mp hσ).1
    have hmove : ∃ i, σ i ≠ i := by
      by_contra! h
      exact hne (Equiv.ext h)
    obtain ⟨i, hi⟩ := hmove
    have hfix : σ (σ i) = i := by
      calc
        σ (σ i) = σ (σ⁻¹ i) := congrArg σ (congrFun (congrArg DFunLike.coe he.symm) i)
        _ = i := σ.apply_symm_apply i
    have hrow : viewM A σ (σ i) = viewM A σ i := by
      funext k
      change A k (σ (σ i)) (σ i) = A k (σ i) i
      rw [hfix]
      exact (hs k).apply _ _
    exact hn (Matrix.det_zero_of_row_eq hi hrow)
  · intro σ hσ
    simpa using hσ
  · simp

theorem symmetrizer_certificate (A : ι → Matrix ι ι R) (S : Matrix ι ι R)
    (hs : ∀ k, (S * A k).IsSymm) :
    S.det * mixed A = Matrix.det (fun j k => (S * A k) j j) :=
  (mixed_left A S).symm.trans (mixed_symm _ hs)

def bump {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (u v : Fin (n+1)) (t : R) : Matrix (Fin (n+1)) (Fin (n+1)) R :=
  fun i j => M i j + if i = u ∧ j = v then t else 0

theorem exposed_entry {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (u v : Fin (n+1)) (t : R) :
    (bump M u v t).det = M.det + t * (M.submatrix u.succAbove v.succAbove).det := by
  classical
  have hm (j : Fin (n+1)) :
      (bump M u v t).submatrix u.succAbove j.succAbove = M.submatrix u.succAbove j.succAbove := by
    ext a b
    simp [Matrix.submatrix_apply, bump, Fin.succAbove_ne]
  rw [Matrix.det_succ_row (bump M u v t) u, Matrix.det_succ_row M u]
  simp only [hm]
  simp [bump, CharTwo.neg_eq, add_mul, Finset.sum_add_distrib, ite_mul]

end PencilScreen

namespace CompilerScreen

variable {ρ κ τ β R : Type} [Fintype ρ] [CommRing R]

theorem symm_zero_col (S : Matrix κ ρ R) (A : Matrix ρ κ R)
    (hs : (S * A).IsSymm) (j p : κ) (hz : ∀ i, A i j = 0) :
    (S * A) j p = 0 := by
  rw [← hs.apply j p, Matrix.mul_apply]
  simp [hz]

-- V a is the occurrence slice containing token a. H a is a clause slice
-- covering a, or the zero slice if that clause direction was deleted.
theorem kills_tokens
    (owner : τ → β) (block : κ → Option β) (tokens : τ → ρ → R)
    (V H : τ → Matrix ρ κ R) (p q : τ → κ) (w : τ → R) (edge : τ → Finset τ)
    (mem : ∀ a, a ∈ edge a)
    (separate : ∀ a b, b ∈ edge a → b ≠ a → owner b ≠ owner a)
    (rep : ∀ a i, tokens a i = w a * V a i (p a))
    (vzero : ∀ a j, block j ≠ some (owner a) → ∀ i, V a i j = 0)
    (cover : ∀ a i, (∑ b ∈ edge a, tokens b i) = H a i (q a))
    (hzero : ∀ a j, block j = some (owner a) → ∀ i, H a i j = 0)
    (S : Matrix κ ρ R)
    (sv : ∀ a, (S * V a).IsSymm) (sh : ∀ a, (S * H a).IsSymm) :
    ∀ a j, (∑ i, S j i * tokens a i) = 0 := by
  classical
  let z (a : τ) (j : κ) : R := ∑ i, S j i * tokens a i
  have loc (a : τ) (j : κ) (hj : block j ≠ some (owner a)) : z a j = 0 := by
    calc
      z a j = ∑ i, w a * (S j i * V a i (p a)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [rep]
        ring
      _ = w a * (S * V a) j (p a) := by rw [Matrix.mul_apply, Finset.mul_sum]
      _ = 0 := by rw [symm_zero_col S _ (sv a) j (p a) (vzero a j hj), mul_zero]
  have rel (a : τ) (j : κ) (hj : block j = some (owner a)) :
      (∑ b ∈ edge a, z b j) = 0 := by
    change (∑ b ∈ edge a, ∑ i, S j i * tokens b i) = 0
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, cover]
    exact symm_zero_col S _ (sh a) j (q a) (hzero a j hj)
  intro a j
  change z a j = 0
  by_cases hj : block j = some (owner a)
  · calc
      z a j = ∑ b ∈ edge a, z b j := by
        symm
        apply Finset.sum_eq_single a
        · intro b hb hba
          apply loc b j
          intro he
          exact separate a b hb hba (Option.some.inj (he.symm.trans hj))
        · exact fun hn => (hn (mem a)).elim
      _ = 0 := rel a j hj
  · exact loc a j hj

theorem symmetrizer_zero [DecidableEq ρ] (S : Matrix κ ρ R) (tokens : τ → ρ → R)
    (coords : ∀ i : ρ, ∃ a, ∀ k, tokens a k = if k = i then 1 else 0)
    (killed : ∀ a j, (∑ i, S j i * tokens a i) = 0) : S = 0 := by
  classical
  ext j i
  obtain ⟨a, ha⟩ := coords i
  simpa [ha, mul_ite] using killed a j

end CompilerScreen
end



end Problem
