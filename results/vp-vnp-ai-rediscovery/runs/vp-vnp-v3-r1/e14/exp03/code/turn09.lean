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

namespace FiberDelta

abbrev K := ZMod 2
abbrev Bits (r : ℕ) := Fin r → Bool
abbrev Visible (r : ℕ) := MvPolynomial (Fin r) K
abbrev Both (r : ℕ) := MvPolynomial (Fin r ⊕ Fin r) K

def val : Bool → K
  | false => 0
  | true => 1

theorem deltaFactor (a b : Bool) :
    1 + val a + val b = if a = b then 1 else 0 := by
  cases a <;> cases b <;> decide

noncomputable def kernel (r : ℕ) : Both r :=
  ∏ i : Fin r, (1 + X (Sum.inl i) + X (Sum.inr i))

noncomputable def row {r : ℕ} (e : Bits r) : Visible r :=
  ∏ i : Fin r, (1 + X i + C (val (e i)))

theorem plug_kernel {r : ℕ} (e : Bits r) : plugBits e (kernel r) = row e := by
  classical
  simp only [kernel, row, plugBits, map_prod, map_add, map_one, aeval_X,
    Sum.elim_inl, Sum.elim_inr]
  apply Finset.prod_congr rfl
  intro i _
  cases he : e i <;> simp [val]

theorem row_eval {r : ℕ} (a e : Bits r) :
    eval (fun i => val (a i)) (row e) = if a = e then 1 else 0 := by
  classical
  simp only [row, map_prod, map_add, map_one, eval_X, eval_C]
  simp_rw [deltaFactor]
  by_cases h : a = e
  · subst e
    simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ e i := by
      by_contra! hh
      exact h (funext hh)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem row_injective (r : ℕ) : Function.Injective (row (r := r)) := by
  intro a e he
  by_contra h
  have hh := congrArg (eval (fun i => val (a i))) he
  simp [row_eval, h] at hh

theorem recover_weight {r : ℕ} (w : Bits r → K) (a : Bits r) :
    eval (fun i => val (a i)) (∑ e : Bits r, C (w e) * row e) = w a := by
  classical
  simp [row_eval, mul_ite]

theorem unique_weights {r : ℕ} (w : Bits r → K)
    (hw : (∑ e : Bits r, C (w e) * row e) = 1) : ∀ a, w a = 1 := by
  intro a
  rw [← recover_weight w a, hw, map_one]

theorem sum_kernel (r : ℕ) : (∑ e : Bits r, plugBits e (kernel r)) = 1 := by
  classical
  simp only [plug_kernel, row]
  rw [← Fintype.prod_sum (fun (i : Fin r) (b : Bool) => (1 + X i + C (val b) : Visible r))]
  apply Finset.prod_eq_one
  intro i _
  let u : Visible r := 1 + X i
  change (∑ b : Bool, (u + C (val b))) = 1
  simp only [Fintype.sum_bool, val, map_one, map_zero, add_zero]
  linear_combination CharTwo.add_self_eq_zero u

theorem all_rows_needed_even_with_polynomial_weights {r : ℕ}
    (T : Finset (Bits r)) (w : Bits r → Visible r)
    (hw : (∑ e ∈ T, (w e * plugBits e (kernel r))) = 1) : T = Finset.univ := by
  classical
  apply Finset.eq_univ_of_forall
  intro a
  by_contra ha
  have hh := congrArg (eval (fun i => val (a i))) hw
  simp only [map_sum, map_mul, plug_kernel, row_eval, map_one] at hh
  have hz : (∑ e ∈ T, (eval (fun i => val (a i)) (w e) *
      (if a = e then (1 : K) else 0))) = 0 := by
    apply Finset.sum_eq_zero
    intro e he
    have hne : a ≠ e := fun h => ha (h ▸ he)
    rw [if_neg hne, mul_zero]
  exact zero_ne_one (hz.symm.trans hh)

theorem cut_injective {r : ℕ} {B : Type} (h : Bits r → B) (v : B → Visible r)
    (hf : ∀ e, plugBits e (kernel r) = v (h e)) : Function.Injective h := by
  intro a b hab
  apply row_injective r
  calc
    row a = plugBits a (kernel r) := (plug_kernel a).symm
    _ = v (h a) := hf a
    _ = v (h b) := congrArg v hab
    _ = plugBits b (kernel r) := (hf b).symm
    _ = row b := plug_kernel b

noncomputable def oddImage {r k : ℕ} (h : Bits r → Bits k) : Finset (Bits k) := by
  classical
  exact Finset.univ.filter fun b => (∑ e : Bits r, if b = h e then (1 : K) else 0) = 1

theorem oddImage_of_injective {r k : ℕ} (h : Bits r → Bits k) (hinj : Function.Injective h) :
    oddImage h = Finset.univ.image h := by
  classical
  ext b
  by_cases hb : ∃ a, h a = b
  · obtain ⟨a, rfl⟩ := hb
    have hh : (∑ e : Bits r, if h a = h e then (1 : K) else 0) = 1 := by
      calc
        _ = (if h a = h a then (1 : K) else 0) := Finset.sum_eq_single a (by
          intro e _ hne
          exact if_neg (fun he => hne (hinj he).symm)) (by simp)
        _ = 1 := if_pos rfl
    exact iff_of_true (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)
      (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
  · have hh (e : Bits r) : b ≠ h e := fun he => hb ⟨e, he.symm⟩
    simp [oddImage, hh, Finset.mem_image, hb]

theorem oddImage_card_of_injective {r k : ℕ} (h : Bits r → Bits k)
    (hinj : Function.Injective h) : (oddImage h).card = 2 ^ r := by
  classical
  rw [oddImage_of_injective h hinj, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  simp [Bits, Fintype.card_pi]

theorem all_exact_cuts_exponential {r k : ℕ} (h : Bits r → Bits k) (v : Bits k → Visible r)
    (hf : ∀ e, plugBits e (kernel r) = v (h e)) : (oddImage h).card = 2 ^ r :=
  oddImage_card_of_injective h (cut_injective h v hf)

theorem kernel_degree (r : ℕ) : (kernel r).totalDegree ≤ r := by
  calc
    _ ≤ ∑ i : Fin r, (1 + X (Sum.inl i) + X (Sum.inr i) : Both r).totalDegree :=
      totalDegree_finsetProd _ _
    _ ≤ ∑ _i : Fin r, 1 := Finset.sum_le_sum fun i _ =>
      (totalDegree_add _ _).trans (max_le
        ((totalDegree_add _ _).trans (max_le (by simp) (by simp))) (by simp))
    _ = r := by simp

private def Gate {V R : Type} [CommSemiring R] (l : ℕ → MvPolynomial V R) (k : ℕ) :=
  (∃ v : V, l k = X v) ∨ (∃ a : R, l k = C a) ∨
    (∃ i < k, ∃ j < k, l k = l i + l j) ∨ (∃ i < k, ∃ j < k, l k = l i * l j)

private theorem copyGate {V R : Type} [CommSemiring R] {l L : ℕ → MvPolynomial V R}
    (d : ℕ) {k : ℕ} (hg : Gate l k) (hc : ∀ i ≤ k, L (d + i) = l i) :
    Gate L (d + k) := by
  unfold Gate
  rw [hc k le_rfl]
  rcases hg with hv | ha | ⟨i, hi, j, hj, he⟩ | ⟨i, hi, j, hj, he⟩
  · exact Or.inl hv
  · exact Or.inr (Or.inl ha)
  · exact Or.inr (Or.inr (Or.inl ⟨d+i, by omega, d+j, by omega, by
      rw [hc i hi.le, hc j hj.le]; exact he⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨d+i, by omega, d+j, by omega, by
      rw [hc i hi.le, hc j hj.le]; exact he⟩))

private theorem joinGate {V R : Type} [CommSemiring R] {p q f : MvPolynomial V R}
    {s t : ℕ} (hp : Computes p s) (hq : Computes q t) (hf : f = p+q ∨ f = p*q) :
    Computes f (s+t+1) := by
  obtain ⟨l, hl, i, hi, hout⟩ := hp
  obtain ⟨u, hu, j, hj, jout⟩ := hq
  let L (n : ℕ) := if n < s then l n else if n < s+t then u (n-s) else f
  refine ⟨L, ?_, s+t, by omega, by simp [L]⟩
  intro n hn
  change Gate L n
  by_cases hn₁ : n < s
  · have hh : Gate L (0+n) := copyGate 0 (l := l) (hl n hn₁) (by
      intro z hz
      simp [L, show z < s by omega])
    simpa using hh
  · by_cases hn₂ : n < s+t
    · have hh : Gate L (s+(n-s)) := copyGate s (l := u) (hu (n-s) (by omega)) (by
        intro z hz
        simp [L, show s+z < s+t by omega, show ¬ s+z < s by omega])
      simpa only [show s+(n-s) = n by omega] using hh
    · have he : n = s+t := by omega
      subst n
      have h₁ : L i = p := by simp [L, hi, hout]
      have h₂ : L (s+j) = q := by
        simp [L, jout, show ¬ s+j < s by omega, show s+j < s+t by omega]
      have h₃ : L (s+t) = f := by simp [L]
      rcases hf with ha | hm
      · exact Or.inr (Or.inr (Or.inl ⟨i, by omega, s+j, by omega, by rw [h₁, h₂, h₃, ha]⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨i, by omega, s+j, by omega, by rw [h₁, h₂, h₃, hm]⟩))

private theorem leaf {V R : Type} [CommSemiring R] {p : MvPolynomial V R}
    (hp : (∃ i, p = X i) ∨ ∃ c, p = C c) : Computes p 1 :=
  ⟨fun _ => p, fun _ _ => hp.elim Or.inl (fun h => Or.inr (Or.inl h)), 0, by decide, rfl⟩

private theorem prod_tape {V R I : Type} [CommSemiring R] (p : I → MvPolynomial V R)
    {s : ℕ} (hp : ∀ i, Computes (p i) s) (T : Finset I) :
    Computes (∏ i ∈ T, p i) (1 + T.card * (s+1)) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, Nat.zero_mul, Nat.add_zero]
    exact leaf (Or.inr ⟨1, by simp⟩)
  | @insert a T ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    convert joinGate (hp a) ih (Or.inr rfl) using 1 <;> ring

theorem kernel_tape (r : ℕ) : Computes (kernel r) (1 + r * 6) := by
  have h₁ : Computes (1 : Both r) 1 := leaf (Or.inr ⟨1, by simp⟩)
  have hx (v : Fin r ⊕ Fin r) : Computes (X v : Both r) 1 := leaf (Or.inl ⟨v, rfl⟩)
  have hf (i : Fin r) : Computes (1 + X (Sum.inl i) + X (Sum.inr i) : Both r) 5 :=
    joinGate (joinGate h₁ (hx _) (Or.inl rfl)) (hx _) (Or.inl rfl)
  simpa [kernel] using prod_tape _ hf Finset.univ

noncomputable def tagged {R : Type} [CommRing R] {r : ℕ}
    (q : Bits r → R) (e : Bits r) : MvPolynomial (Fin r) R :=
  C (q e) + ∑ i : Fin r, if e i then X i else 0

private theorem eval_tag_zero {R : Type} [CommRing R] {r : ℕ}
    (q : Bits r → R) (e : Bits r) :
    eval (fun _ => (0 : R)) (tagged q e) = q e := by
  classical
  have hz : (∑ i : Fin r, eval (fun _ : Fin r => (0 : R))
      (if e i then X i else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    cases he : e i <;> simp [he]
  simp only [tagged, map_add, eval_C, map_sum, hz, add_zero]

private theorem eval_tag_bit {R : Type} [CommRing R] {r : ℕ}
    (q : Bits r → R) (e : Bits r) (i : Fin r) :
    eval (fun j => if j = i then (1 : R) else 0) (tagged q e) =
      q e + (if e i then 1 else 0) := by
  classical
  simp only [tagged, map_add, eval_C, map_sum]
  congr 1
  let φ := eval (fun j => if j = i then (1 : R) else 0)
  calc
    _ = φ (if e i then X i else 0) := Finset.sum_eq_single i (by
      intro j _ hji
      cases he : e j <;> simp [φ, he, hji]) (by simp)
    _ = _ := by cases he : e i <;> simp [φ, he]

theorem tagged_injective {R : Type} [CommRing R] [Nontrivial R] {r : ℕ}
    (q : Bits r → R) : Function.Injective (tagged q) := by
  intro a b hab
  have hq : q a = q b := by
    simpa only [eval_tag_zero] using congrArg (eval (fun _ : Fin r => (0 : R))) hab
  funext i
  have hs := congrArg (eval (fun j => if j = i then (1 : R) else 0)) hab
  simp only [eval_tag_bit, hq] at hs
  have he := add_left_cancel hs
  cases ha : a i <;> cases hb : b i <;> simp_all

private theorem sum_bit {r : ℕ} {R : Type} [CommRing R] [CharP R 2]
    (hr : 2 ≤ r) (i : Fin r) (u : R) :
    (∑ e : Bits r, if e i then u else 0) = 0 := by
  classical
  obtain ⟨j, hji⟩ : ∃ j : Fin r, j ≠ i := by
    by_cases hz : i.val = 0
    · refine ⟨⟨1, by omega⟩, ?_⟩
      intro he
      have ht : (1 : ℕ) = i.val := congrArg Fin.val he
      omega
    · exact ⟨⟨0, by omega⟩, fun he => hz (congrArg Fin.val he).symm⟩
  let flip (e : Bits r) := Function.update e j (!(e j))
  apply Finset.sum_ninvolution flip
  · intro e
    have hs : flip e i = e i := by simp [flip, Function.update_of_ne (Ne.symm hji)]
    simp only [hs, CharTwo.add_self_eq_zero]
  · intro e _ he
    have hh := congrFun he j
    cases hb : e j <;> simp [flip, hb] at hh
  · simp
  · intro e
    funext l
    by_cases hl : l = j
    · subst l
      simp [flip]
    · simp [flip, Function.update_of_ne hl]

theorem sum_tagged {R : Type} [CommRing R] [Nontrivial R] [CharP R 2] {r : ℕ}
    (hr : 2 ≤ r) (q : Bits r → R) :
    (∑ e : Bits r, tagged q e) = C (∑ e : Bits r, q e) := by
  classical
  have hz : (∑ e : Bits r, ∑ i : Fin r,
      if e i then (X i : MvPolynomial (Fin r) R) else 0) = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero (fun i _ => sum_bit hr i _)
  simp only [tagged, Finset.sum_add_distrib, map_sum, hz, add_zero]

theorem all_tagged_cuts_exponential {R : Type} [CommRing R] [Nontrivial R] {r k : ℕ}
    (q : Bits r → R) (h : Bits r → Bits k) (v : Bits k → MvPolynomial (Fin r) R)
    (hf : ∀ e, tagged q e = v (h e)) : (oddImage h).card = 2 ^ r := by
  apply oddImage_card_of_injective
  intro a b he
  exact tagged_injective q (((hf a).trans (congrArg v he)).trans (hf b).symm)

end FiberDelta



end Problem
