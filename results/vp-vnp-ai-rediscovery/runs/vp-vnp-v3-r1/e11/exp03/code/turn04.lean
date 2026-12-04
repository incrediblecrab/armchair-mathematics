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

variable {K L V I : Type} [Field K] [Field L] [Algebra K L] [Fintype I]

def rsCoord (u : L →ₗ[K] K) (p : MvPolynomial V L) : MvPolynomial V K :=
  ∑ m ∈ p.support, monomial m (u (p.coeff m))

theorem rsCoord_coeff (u : L →ₗ[K] K) (p : MvPolynomial V L) (m : V →₀ ℕ) :
    (rsCoord u p).coeff m = u (p.coeff m) := by
  classical
  by_cases hm : m ∈ p.support
  · simp [rsCoord, MvPolynomial.coeff_monomial, hm]
  · have hz : p.coeff m = 0 := by simpa [MvPolynomial.mem_support_iff] using hm
    simp [rsCoord, MvPolynomial.coeff_monomial, hm, hz]

theorem rsCoord_add (u : L →ₗ[K] K) (p q : MvPolynomial V L) :
    rsCoord u (p+q) = rsCoord u p + rsCoord u q := by
  ext m
  simp [rsCoord_coeff]

theorem rsCoord_sum {J : Type} (u : L →ₗ[K] K) (t : Finset J)
    (p : J → MvPolynomial V L) :
    rsCoord u (∑ j ∈ t, p j) = ∑ j ∈ t, rsCoord u (p j) := by
  ext m
  simp [rsCoord_coeff]

abbrev rsLift (L : Type) [Field L] [Algebra K L] (p : MvPolynomial V K) :
    MvPolynomial V L := MvPolynomial.map (algebraMap K L) p

theorem rsCoord_scaledLift (u : L →ₗ[K] K) (a : L) (p : MvPolynomial V K) :
    rsCoord u (C a * rsLift L p) = C (u a) * p := by
  ext m
  simp only [rsCoord_coeff, MvPolynomial.coeff_C_mul, rsLift, MvPolynomial.coeff_map]
  rw [mul_comm a, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

theorem rsCoord_X (u : L →ₗ[K] K) (v : V) :
    rsCoord u (X v) = C (u 1) * X v := by
  simpa [rsLift] using rsCoord_scaledLift u 1 (X v : MvPolynomial V K)

theorem rsCoord_C (u : L →ₗ[K] K) (a : L) :
    rsCoord u (C a : MvPolynomial V L) = C (u a) := by
  simpa [rsLift] using rsCoord_scaledLift u a (1 : MvPolynomial V K)

def rsMix (w : I → L) (v : I → MvPolynomial V K) :
    MvPolynomial V L := ∑ i, C (w i) * rsLift L (v i)

theorem rsMix_coords (b : Module.Basis I K L) (p : MvPolynomial V L) :
    rsMix b (fun i => rsCoord (b.coord i) p) = p := by
  ext m
  simp only [rsMix, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
    rsLift, MvPolynomial.coeff_map, rsCoord_coeff]
  simpa only [Module.Basis.coord_apply, Algebra.smul_def, mul_comm] using b.sum_repr (p.coeff m)

theorem rsCoord_mix (b : Module.Basis I K L) (i : I) (v : I → MvPolynomial V K) :
    rsCoord (b.coord i) (rsMix b v) = v i := by
  classical
  simp [rsMix, rsCoord_sum, rsCoord_scaledLift, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply, apply_ite]

set_option maxHeartbeats 1600000 in
theorem rsCoord_mul (b : Module.Basis I K L) (u : L →ₗ[K] K) (p q : MvPolynomial V L) :
    rsCoord u (p*q) = ∑ i, ∑ j,
      C (u (b i * b j)) * (rsCoord (b.coord i) p * rsCoord (b.coord j) q) := by
  let v := fun i => rsCoord (b.coord i) p
  let w := fun i => rsCoord (b.coord i) q
  have term (i j : I) :
      (C (b i) * rsLift L (v i)) * (C (b j) * rsLift L (w j)) =
        C (b i * b j) * rsLift L (v i * w j) := by
    simp only [rsLift, map_mul]
    ring
  calc
    _ = rsCoord u (rsMix b v * rsMix b w) := by
      rw [show rsMix b v = p from rsMix_coords b p,
          show rsMix b w = q from rsMix_coords b q]
    _ = _ := by
      simp only [rsMix, Finset.sum_mul, Finset.mul_sum, rsCoord_sum, term, rsCoord_scaledLift]
      rfl

def rsBits {R : Type} [CommSemiring R] {r : ℕ} (e : Fin r → Bool) :
    MvPolynomial (V ⊕ Fin r) R →ₐ[R] MvPolynomial V R :=
  aeval (Sum.elim X fun i => if e i then 1 else 0)

theorem rsBits_lift {r : ℕ} (e : Fin r → Bool) (p : MvPolynomial (V ⊕ Fin r) K) :
    rsBits e (rsLift L p) = rsLift L (rsBits e p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [rsBits, rsLift]
  | add p q hp hq => simp only [rsLift, map_add, hp, hq]
  | mul_X p v hp =>
    cases v with
    | inl v => simpa [rsBits, rsLift] using congrArg (· * X v) hp
    | inr j => cases hj : e j <;> simp_all [rsBits, rsLift]

theorem rsBits_scaled {r : ℕ} (e : Fin r → Bool) (a : L)
    (p : MvPolynomial (V ⊕ Fin r) K) :
    rsBits e (C a * rsLift L p) = C a * rsLift L (rsBits e p) := by
  simp only [map_mul, rsBits_lift]
  simp [rsBits]

theorem rsBits_mix (b : Module.Basis I K L) {r : ℕ} (e : Fin r → Bool)
    (v : I → MvPolynomial (V ⊕ Fin r) K) :
    rsBits e (rsMix b v) = rsMix b (fun i => rsBits e (v i)) := by
  simp only [rsMix, map_sum, rsBits_scaled]

theorem rsCoord_boolean_sum (b : Module.Basis I K L) (i : I) {r : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) L) :
    rsCoord (b.coord i) (∑ e : Fin r → Bool, rsBits e p) =
      ∑ e : Fin r → Bool, rsBits e (rsCoord (b.coord i) p) := by
  rw [rsCoord_sum]
  apply Finset.sum_congr rfl
  intro e _
  conv_lhs => rw [← rsMix_coords b p, rsBits_mix, rsCoord_mix]

theorem rsCoord_degree (u : L →ₗ[K] K) (p : MvPolynomial V L) :
    (rsCoord u p).totalDegree ≤ p.totalDegree := by
  apply Finset.sup_le
  intro m hm
  apply MvPolynomial.le_totalDegree
  rw [MvPolynomial.mem_support_iff] at hm ⊢
  intro h
  exact hm (by simp [rsCoord_coeff, h])

theorem rsMix_degree (w : I → L) (p : I → MvPolynomial V K) (D : ℕ)
    (h : ∀ i, (p i).totalDegree ≤ D) : (rsMix w p).totalDegree ≤ D := by
  apply Finset.sup_le
  intro m hm
  by_contra hle
  have hz (i : I) : (p i).coeff m = 0 := by
    by_contra hn
    exact hle ((MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hn)).trans (h i))
  exact MvPolynomial.mem_support_iff.mp hm (by simp [rsMix, MvPolynomial.coeff_C_mul, rsLift, hz])

theorem rsPad {R W : Type} [CommSemiring R] {p : MvPolynomial W R} {s t : ℕ}
    (h : Computes p s) (hst : s ≤ t) : Computes p t := by
  obtain ⟨l,hl,k,hk,he⟩ := h
  refine ⟨fun j => if j<s then l j else C 0, ?_, k, lt_of_lt_of_le hk hst, by simp [hk,he]⟩
  intro j _
  by_cases hj : j<s
  · simp only [if_pos hj]
    rcases hl j hj with hx | hc | ⟨a,ha,b,hb,hv⟩ | ⟨a,ha,b,hb,hv⟩
    · exact Or.inl hx
    · exact Or.inr (Or.inl hc)
    · exact Or.inr (Or.inr (Or.inl ⟨a,ha,b,hb,by simpa [ha.trans hj,hb.trans hj] using hv⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨a,ha,b,hb,by simpa [ha.trans hj,hb.trans hj] using hv⟩))
  · exact Or.inr (Or.inl ⟨0,if_neg hj⟩)

theorem rsAbsorb (a c : ℕ) :
    ∃ b : ℕ, ∀ n : ℕ, c*(n^a+a)+c ≤ n^b+b := by
  let b := a+c*(a+2)+c
  refine ⟨b, fun n => ?_⟩
  by_cases hn : n ≤ 1
  · have h1 : n^a ≤ 1 := by simpa using Nat.pow_le_pow_left hn a
    have H := Nat.mul_le_mul_left c (Nat.add_le_add_right h1 a)
    dsimp [b]
    rw [Nat.mul_add c 1 a, Nat.mul_one] at H
    rw [Nat.mul_add c a 2]
    omega
  · have h2 : 2 ≤ n := by omega
    have hpow : c ≤ n^c := (Nat.le_of_lt (Nat.lt_two_pow_self)).trans (Nat.pow_le_pow_left h2 c)
    have hba : a+c ≤ b := by dsimp [b]; omega
    have hm : c*n^a ≤ n^b := calc
      _ ≤ n^c*n^a := Nat.mul_le_mul_right _ hpow
      _ = n^(a+c) := by rw [pow_add, mul_comm]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) hba
    dsimp [b] at *
    rw [Nat.mul_add c (n^a) a, Nat.mul_add c a 2]
    omega

theorem rsCommon (a : I → ℕ) :
    ∃ A : ℕ, ∀ i n, n^(a i)+a i ≤ n^A+A := by
  classical
  let S := ∑ i, a i
  refine ⟨S+1, fun i n => ?_⟩
  have hi : a i ≤ S := Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)
  by_cases hn : n = 0
  · have hz : n^(a i) ≤ 1 := by
      apply le_trans (Nat.pow_le_pow_left (show n ≤ 1 by omega) (a i))
      simp
    omega
  · have hp := Nat.pow_le_pow_right (show 0 < n by omega) (show a i ≤ S+1 by omega)
    omega

def rsFam (W : ℕ → Type) [∀ n, Fintype (W n)] {R : Type} [CommSemiring R]
    (p : ∀ n, MvPolynomial (W n) R) : Family R := { vars := W, poly := p }

def rsSimOK (b : Module.Basis I K L) (c : ℕ) : Prop :=
  ∀ {W : Type} (p : MvPolynomial W L) (s : ℕ), Computes p s →
    ∀ i, Computes (rsCoord (b.coord i) p) (s*c)

def rsMixOK (K L : Type) [Field K] [Field L] [Algebra K L] : Prop :=
  ∀ {J W : Type} [Fintype J] (w : J → L) (p : J → MvPolynomial W K) (s : ℕ),
    (∀ i, Computes (p i) s) → Computes (rsMix w p) (1+Fintype.card J*(s+3))

variable {W : ℕ → Type} [∀ n, Fintype (W n)]

theorem rsCoord_vp (b : Module.Basis I K L) {c : ℕ} (H : rsSimOK b c)
    (p : ∀ n, MvPolynomial (W n) L) (hp : rsFam W p ∈ VP L) (i : I) :
    rsFam W (fun n => rsCoord (b.coord i) (p n)) ∈ VP K := by
  obtain ⟨a,ha⟩ := hp
  obtain ⟨B,hB⟩ := rsAbsorb a (c+1)
  refine ⟨B,fun n => ?_⟩
  obtain ⟨hv,hd,hs⟩ := ha n
  have h := hB n
  rw [Nat.add_mul, one_mul] at h
  refine ⟨hv.trans (by omega), (rsCoord_degree _ _).trans (hd.trans (by omega)), ?_⟩
  apply rsPad (H _ _ hs i)
  rw [Nat.mul_comm]
  omega

theorem rsMix_vp [Nonempty I] (H : rsMixOK K L) (w : I → L)
    (p : I → ∀ n, MvPolynomial (W n) K) (hp : ∀ i, rsFam W (p i) ∈ VP K) :
    rsFam W (fun n => rsMix w (fun i => p i n)) ∈ VP L := by
  classical
  choose a ha using hp
  obtain ⟨A,hA⟩ := rsCommon a
  let d := Fintype.card I
  obtain ⟨B,hB⟩ := rsAbsorb A (3*d+1)
  refine ⟨B,fun n => ?_⟩
  let S := n^A+A
  have hh : (3*d+1)*S+(3*d+1) ≤ n^B+B := hB n
  have hS : S ≤ n^B+B := by rw [Nat.add_mul,one_mul] at hh; omega
  have hcost : 1+d*(S+3) ≤ n^B+B := by
    have hds := Nat.mul_le_mul_right S (show d ≤ 3*d+1 by omega)
    rw [Nat.mul_add]
    omega
  let i := Classical.choice (inferInstance : Nonempty I)
  refine ⟨((ha i n).1.trans (hA i n)).trans hS, ?_, ?_⟩
  · exact (rsMix_degree _ _ S (fun j => (ha j n).2.1.trans (hA j n))).trans hS
  · exact rsPad (H w _ S (fun j => rsPad (ha j n).2.2 (hA j n))) hcost

theorem rsScaled_vp (H : rsMixOK K L) (a : L) (p : ∀ n, MvPolynomial (W n) K)
    (hp : rsFam W p ∈ VP K) : rsFam W (fun n => C a * rsLift L (p n)) ∈ VP L := by
  simpa only [rsMix, Fintype.sum_unique] using
    rsMix_vp H (fun _ : Unit => a) (fun _ : Unit => p) (fun _ => hp)

theorem rsCoord_vnp (b : Module.Basis I K L) {c : ℕ} (H : rsSimOK b c)
    (p : ∀ n, MvPolynomial (W n) L) (hp : rsFam W p ∈ VNP L) (i : I) :
    rsFam W (fun n => rsCoord (b.coord i) (p n)) ∈ VNP K := by
  obtain ⟨r,g,hg,he⟩ := hp
  refine ⟨r,fun n => rsCoord (b.coord i) (g n), rsCoord_vp b H g hg i,fun n => ?_⟩
  change rsCoord (b.coord i) (p n) = _
  rw [show p n = ∑ e, rsBits e (g n) from he n]
  exact rsCoord_boolean_sum b i (g n)

theorem rsScaled_vnp (H : rsMixOK K L) (a : L) (p : ∀ n, MvPolynomial (W n) K)
    (hp : rsFam W p ∈ VNP K) : rsFam W (fun n => C a * rsLift L (p n)) ∈ VNP L := by
  obtain ⟨r,g,hg,he⟩ := hp
  refine ⟨r,fun n => C a * rsLift L (g n), rsScaled_vp H a g hg,fun n => ?_⟩
  change C a * rsLift L (p n) = ∑ e, rsBits e (C a * rsLift L (g n))
  rw [show p n = ∑ e, rsBits e (g n) from he n]
  simp only [rsBits_scaled, rsLift, map_sum, Finset.mul_sum]

theorem rsTransfer [Nonempty I] (b : Module.Basis I K L) {c : ℕ}
    (S : rsSimOK b c) (M : rsMixOK K L) : VP L = VNP L ↔ VP K = VNP K := by
  classical
  constructor
  · intro h
    apply Set.Subset.antisymm (vp_subset_vnp K)
    intro f hf
    let i := Classical.choice (inferInstance : Nonempty I)
    have hl := rsScaled_vnp M (b i) f.poly hf
    rw [← h] at hl
    have hk := rsCoord_vp b S _ hl i
    simpa only [rsCoord_scaledLift, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same, map_one, one_mul, rsFam] using hk
  · intro h
    apply Set.Subset.antisymm (vp_subset_vnp L)
    intro f hf
    have H (i : I) := rsCoord_vnp b S f.poly hf i
    simp only [← h] at H
    have hm := rsMix_vp M (fun i => b i) (fun i n => rsCoord (b.coord i) (f.poly n)) H
    simpa only [rsMix_coords, rsFam] using hm

#check Nat.lt_two_pow_self
#check FiniteDimensional.finBasis
#check Module.finrank_pos
end



end Problem
