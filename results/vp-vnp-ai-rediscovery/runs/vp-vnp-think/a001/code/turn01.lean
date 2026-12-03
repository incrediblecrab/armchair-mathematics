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

-- library carried over from vp-vnp-v3-r1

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

structure GateVerifier (F : Type) [CommSemiring F] where
  vars : Type
  [fin : Fintype vars]
  bits : ℕ
  poly : MvPolynomial (vars ⊕ Fin bits) F

attribute [instance] GateVerifier.fin

noncomputable def GateVerifier.output {F : Type} [CommSemiring F] (v : GateVerifier F) :
    MvPolynomial v.vars F :=
  ∑ e : Fin v.bits → Bool,
    aeval (Sum.elim X fun i => if e i then 1 else 0) v.poly

def GateVerifier.Fits {F : Type} [CommSemiring F] (v : GateVerifier F) (s : ℕ) : Prop :=
  Fintype.card v.vars + v.bits ≤ s ∧ v.poly.totalDegree ≤ s ∧ Computes v.poly s

def GateVerifier.OutputFits {F : Type} [CommSemiring F] (v : GateVerifier F) (s : ℕ) : Prop :=
  v.output.totalDegree ≤ s ∧ Computes v.output s

private theorem gv_computes_mono {F V : Type} [CommSemiring F]
    {p : MvPolynomial V F} {s t : ℕ} (hp : Computes p s) (hst : s ≤ t) :
    Computes p t := by
  obtain ⟨l, hl, k, hk, hout⟩ := hp
  let m : ℕ → MvPolynomial V F := fun i => if i < s then l i else C 0
  refine ⟨m, ?_, k, lt_of_lt_of_le hk hst, by simpa [m, hk] using hout⟩
  intro i _
  by_cases hi : i < s
  · rcases hl i hi with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨j, hj, u, hu, he⟩ | ⟨j, hj, u, hu, he⟩
    · exact Or.inl ⟨v, by simpa [m, hi] using hv⟩
    · exact Or.inr (Or.inl ⟨c, by simpa [m, hi] using hc⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨j, hj, u, hu,
        by simpa [m, hi, hj.trans hi, hu.trans hi] using he⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨j, hj, u, hu,
        by simpa [m, hi, hj.trans hi, hu.trans hi] using he⟩))
  · exact Or.inr (Or.inl ⟨0, by simp [m, hi]⟩)

private theorem gv_fits_mono {F : Type} [CommSemiring F] {v : GateVerifier F}
    {s t : ℕ} (hv : v.Fits s) (h : s ≤ t) : v.Fits t :=
  ⟨hv.1.trans h, hv.2.1.trans h, gv_computes_mono hv.2.2 h⟩

private theorem gv_output_mono {F : Type} [CommSemiring F] {v : GateVerifier F}
    {s t : ℕ} (hv : v.OutputFits s) (h : s ≤ t) : v.OutputFits t :=
  ⟨hv.1.trans h, gv_computes_mono hv.2 h⟩

private theorem gv_bound_mono (n : ℕ) {a b : ℕ} (h : a ≤ b) :
    n ^ a + a ≤ n ^ b + b := by
  cases n with
  | zero => cases a <;> cases b <;> simp_all <;> omega
  | succ n => exact Nat.add_le_add (Nat.pow_le_pow_right (Nat.succ_pos n) h) h

private theorem gv_comp_bound (a b : ℕ) :
    ∃ c : ℕ, a ≤ c ∧ ∀ n : ℕ, (n ^ a + a) ^ b + b ≤ n ^ c + c := by
  let m := a + 2
  let c := (m ^ a + a) ^ b + b + (a + 2) * b + a
  refine ⟨c, by dsimp [c]; omega, ?_⟩
  intro n
  by_cases hn : n ≤ m
  · have h₁ := Nat.pow_le_pow_left hn a
    have h₂ := Nat.pow_le_pow_left (Nat.add_le_add_right h₁ a) b
    dsimp [c]
    omega
  · have hn₂ : 2 ≤ n := by dsimp [m] at hn; omega
    have han : a ≤ n := by dsimp [m] at hn; omega
    have hp : 0 < n := by omega
    have h₁ : n ^ a ≤ n ^ (a + 1) := Nat.pow_le_pow_right hp (by omega)
    have h₂ : n ≤ n ^ (a + 1) := by
      calc
        n = n ^ 1 := (pow_one n).symm
        _ ≤ _ := Nat.pow_le_pow_right hp (by omega)
    have h₃ : n ^ a + a ≤ n ^ (a + 2) := by
      calc
        n ^ a + a ≤ n ^ (a + 1) + n ^ (a + 1) :=
          Nat.add_le_add h₁ (han.trans h₂)
        _ = n ^ (a + 1) * 2 := by omega
        _ ≤ n ^ (a + 1) * n := Nat.mul_le_mul_left _ hn₂
        _ = n ^ (a + 2) := (pow_succ n (a + 1)).symm
    have h₄ : (n ^ a + a) ^ b ≤ n ^ ((a + 2) * b) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left h₃ b
    have h₅ : (a + 2) * b ≤ c := by dsimp [c]; omega
    have h₆ : b ≤ c := by dsimp [c]; omega
    exact Nat.add_le_add (h₄.trans (Nat.pow_le_pow_right hp h₅)) h₆

/-- Collapse is equivalent to one polynomial bound for all individual verifiers.
In particular, to separate the classes it suffices to refute each exponent with a
finite instance; the instances need not be supplied as a compatible family. -/
theorem vp_eq_vnp_iff_uniform_verifier_bound (F : Type) [CommSemiring F] :
    VP F = VNP F ↔ ∃ b : ℕ, ∀ (s : ℕ) (v : GateVerifier F),
      v.Fits s → v.OutputFits (s ^ b + b) := by
  classical
  constructor
  · intro hEq
    let Bad (n k : ℕ) : Prop := ∃ v : GateVerifier F,
      v.Fits (n + 1) ∧ ¬ v.OutputFits (n ^ k + k)
    let K (n : ℕ) := (Finset.range (n + 1)).filter (Bad n)
    -- At index n choose a verifier defeating the largest attainable exponent ≤ n.
    have exv (n : ℕ) : ∃ v : GateVerifier F, v.Fits (n + 1) ∧
        ∀ k ≤ n, Bad n k → ¬ v.OutputFits (n ^ k + k) := by
      by_cases hne : (K n).Nonempty
      · let m := (K n).max' hne
        have hm : m ∈ K n := Finset.max'_mem _ _
        have hbad : Bad n m := (Finset.mem_filter.mp hm).2
        obtain ⟨v, hv, hfail⟩ := hbad
        refine ⟨v, hv, ?_⟩
        intro k hk hbk hsmall
        have hk' : k ∈ K n :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hbk⟩
        have hkm : k ≤ m := Finset.le_max' _ _ hk'
        exact hfail (gv_output_mono hsmall (gv_bound_mono n hkm))
      · let z : GateVerifier F := { vars := Fin 0, bits := 0, poly := 0 }
        refine ⟨z, ?_, ?_⟩
        · refine ⟨by simp [z], by simp [z], ?_⟩
          refine ⟨fun _ => 0, ?_, 0, Nat.zero_lt_succ n, rfl⟩
          intro i _
          exact Or.inr (Or.inl ⟨0, by simp⟩)
        · intro k hk hbk
          have hk' : k ∈ K n :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hbk⟩
          exact (hne ⟨k, hk'⟩).elim
    choose v hfit hworst using exv
    let f : Family F := { vars := fun n => (v n).vars, poly := fun n => (v n).output }
    have hf : f ∈ VNP F := by
      refine ⟨fun n => (v n).bits, fun n => (v n).poly, ⟨1, ?_⟩, fun n => rfl⟩
      intro n
      change Fintype.card ((v n).vars ⊕ Fin (v n).bits) ≤ n ^ 1 + 1 ∧
        (v n).poly.totalDegree ≤ n ^ 1 + 1 ∧ Computes (v n).poly (n ^ 1 + 1)
      simpa [GateVerifier.Fits] using hfit n
    rw [← hEq] at hf
    obtain ⟨a, ha⟩ := hf
    have hgood (n : ℕ) (han : a ≤ n) : ¬ Bad n a := by
      intro hb
      exact hworst n a han hb (ha n).2
    refine ⟨a ^ a + a, ?_⟩
    intro s w hw
    let n := max a s
    have hsn : s ≤ n := le_max_right _ _
    have han : a ≤ n := le_max_left _ _
    have hout : w.OutputFits (n ^ a + a) :=
      Classical.byContradiction fun h => hgood n han ⟨w, gv_fits_mono hw (by omega), h⟩
    apply gv_output_mono hout
    by_cases h : a ≤ s
    · simpa only [n, max_eq_right h] using
        (gv_bound_mono s (show a ≤ a ^ a + a by omega))
    · have hsa : s ≤ a := by omega
      simp only [n, max_eq_left hsa]
      omega
  · rintro ⟨b, hb⟩
    apply Set.Subset.antisymm (vp_subset_vnp F)
    intro f hf
    obtain ⟨r, g, ⟨a, ha⟩, he⟩ := hf
    obtain ⟨c, hac, hc⟩ := gv_comp_bound a b
    refine ⟨c, fun n => ?_⟩
    let v : GateVerifier F := { vars := f.vars n, bits := r n, poly := g n }
    obtain ⟨hcard, hdeg, hcirc⟩ := ha n
    change Fintype.card (f.vars n ⊕ Fin (r n)) ≤ n ^ a + a at hcard
    have hcard' : Fintype.card (f.vars n) + r n ≤ n ^ a + a := by simpa using hcard
    have hfit : v.Fits (n ^ a + a) := ⟨hcard', hdeg, hcirc⟩
    have hout := gv_output_mono (hb _ v hfit) (hc n)
    have hid := gv_bound_mono n hac
    have he' : f.poly n = v.output := he n
    rw [he']
    exact ⟨by omega, hout⟩



end Problem
