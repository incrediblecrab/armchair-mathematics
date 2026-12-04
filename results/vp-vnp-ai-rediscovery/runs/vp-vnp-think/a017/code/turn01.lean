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

namespace WitnessProfile

structure Test (F : Type) [CommSemiring F] where
  vars : Type
  [fin : Fintype vars]
  bits : ℕ
  verifier : MvPolynomial (vars ⊕ Fin bits) F

attribute [instance] Test.fin

noncomputable def Test.output {F : Type} [CommSemiring F] (v : Test F) :
    MvPolynomial v.vars F :=
  ∑ e : Fin v.bits → Bool,
    aeval (Sum.elim X fun i => if e i then 1 else 0) v.verifier

def Bounded {F V : Type} [CommSemiring F] [Fintype V]
    (p : MvPolynomial V F) (s : ℕ) : Prop :=
  Fintype.card V ≤ s ∧ p.totalDegree ≤ s ∧ Computes p s

def UniformProfile (F : Type) [CommSemiring F] : Prop :=
  ∃ a : ℕ, ∀ (m : ℕ) (v : Test F),
    Bounded v.verifier m → Bounded v.output (m ^ a + a)

private theorem pad {F V : Type} [CommSemiring F] {p : MvPolynomial V F}
    {s t : ℕ} (hp : Computes p s) (hst : s ≤ t) : Computes p t := by
  obtain ⟨l, hl, o, ho, hout⟩ := hp
  let u : ℕ → MvPolynomial V F := fun i => if i < s then l i else C 0
  refine ⟨u, ?_, o, lt_of_lt_of_le ho hst, ?_⟩
  · intro k hk
    by_cases hks : k < s
    · rcases hl k hks with ⟨v, hv⟩ | ⟨c, hc⟩ |
          ⟨i, hi, j, hj, hadd⟩ | ⟨i, hi, j, hj, hmul⟩
      · exact Or.inl ⟨v, by simpa [u, hks] using hv⟩
      · exact Or.inr (Or.inl ⟨c, by simpa [u, hks] using hc⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by
          simpa [u, hks, lt_trans hi hks, lt_trans hj hks] using hadd⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by
          simpa [u, hks, lt_trans hi hks, lt_trans hj hks] using hmul⟩))
    · exact Or.inr (Or.inl ⟨0, by simp [u, hks]⟩)
  · simpa [u, ho] using hout

private theorem bounded_mono {F V : Type} [CommSemiring F] [Fintype V]
    {p : MvPolynomial V F} {s t : ℕ} (hp : Bounded p s) (hst : s ≤ t) :
    Bounded p t :=
  ⟨hp.1.trans hst, hp.2.1.trans hst, pad hp.2.2 hst⟩

private noncomputable def emptyTest (F : Type) [CommSemiring F] : Test F where
  vars := Fin 0
  bits := 0
  verifier := C 0

private theorem empty_fits (F : Type) [CommSemiring F] (n : ℕ) :
    Bounded (emptyTest F).verifier (n + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [emptyTest, Fintype.card_sum]
  · simp [emptyTest]
  · refine ⟨fun _ => C 0, ?_, 0, by omega, rfl⟩
    intro k hk
    exact Or.inr (Or.inl ⟨0, rfl⟩)

-- Maximizing only up to a cutoff avoids assuming any uniform output bound.
private theorem capped_extremum (F : Type) [CommSemiring F] (n cap : ℕ) :
    ∃ u : Test F, Bounded u.verifier (n + 1) ∧
      ∀ s < cap, Bounded u.output s →
        ∀ v : Test F, Bounded v.verifier (n + 1) → Bounded v.output s := by
  classical
  induction cap with
  | zero =>
      exact ⟨emptyTest F, empty_fits F n, fun s hs => (Nat.not_lt_zero s hs).elim⟩
  | succ k ih =>
      by_cases h : ∃ v : Test F, Bounded v.verifier (n + 1) ∧ ¬ Bounded v.output k
      · obtain ⟨v, hv, hbad⟩ := h
        refine ⟨v, hv, ?_⟩
        intro s hs hvs
        exact (hbad (bounded_mono hvs (by omega))).elim
      · obtain ⟨u, hu, hprev⟩ := ih
        refine ⟨u, hu, ?_⟩
        intro s hs hus v hv
        by_cases he : s = k
        · subst s
          by_contra hbad
          exact h ⟨v, hv, hbad⟩
        · exact hprev s (by omega) hus v hv

private noncomputable def representative (F : Type) [CommSemiring F] (n : ℕ) : Test F :=
  Classical.choose (capped_extremum F n (n ^ n + n + 1))

private theorem representative_spec (F : Type) [CommSemiring F] (n : ℕ) :
    Bounded (representative F n).verifier (n + 1) ∧
      ∀ s < n ^ n + n + 1, Bounded (representative F n).output s →
        ∀ v : Test F, Bounded v.verifier (n + 1) → Bounded v.output s :=
  Classical.choose_spec (capped_extremum F n (n ^ n + n + 1))

noncomputable def criticalFamily (F : Type) [CommSemiring F] : Family F where
  vars := fun n => (representative F n).vars
  fin := fun n => (representative F n).fin
  poly := fun n => (representative F n).output

theorem criticalFamily_mem_VNP (F : Type) [CommSemiring F] :
    criticalFamily F ∈ VNP F := by
  refine ⟨fun n => (representative F n).bits,
    fun n => (representative F n).verifier, ?_, fun _ => rfl⟩
  refine ⟨1, fun n => ?_⟩
  change Bounded (representative F n).verifier (n ^ 1 + 1)
  simpa only [pow_one] using (representative_spec F n).1

private theorem absorb (a b : ℕ) :
    ∃ d : ℕ, ∀ n : ℕ, (max (n ^ b + b) (a + 1)) ^ a + a ≤ n ^ d + d := by
  let k := a + b + 1
  let d := (k ^ a + a) + k * a
  refine ⟨d, ?_⟩
  intro n
  by_cases hn : 2 ≤ n
  · have hnpos : 0 < n := by omega
    have grow (i : ℕ) : i + 1 ≤ n ^ i := by
      induction i with
      | zero => simp
      | succ i ih =>
          rw [pow_succ]
          calc
            i.succ + 1 ≤ (i + 1) * 2 := by omega
            _ ≤ n ^ i * n := Nat.mul_le_mul ih hn
    have hsum : n ^ b + b ≤ n ^ (b + 1) := by
      rw [pow_succ]
      have h₁ := grow b
      have h₂ := Nat.mul_le_mul_left (n ^ b) hn
      omega
    have hbk : n ^ (b + 1) ≤ n ^ k :=
      Nat.pow_le_pow_right hnpos (by dsimp only [k]; omega)
    have hak : n ^ a ≤ n ^ k :=
      Nat.pow_le_pow_right hnpos (by dsimp only [k]; omega)
    have hm : max (n ^ b + b) (a + 1) ≤ n ^ k :=
      max_le (hsum.trans hbk) ((grow a).trans hak)
    have hexp : k * a ≤ d := by dsimp only [d]; omega
    have hconst : a ≤ d := by dsimp only [d]; omega
    calc
      _ ≤ (n ^ k) ^ a + a :=
        Nat.add_le_add_right (Nat.pow_le_pow_left hm a) a
      _ = n ^ (k * a) + a := by rw [pow_mul]
      _ ≤ n ^ d + d := Nat.add_le_add (Nat.pow_le_pow_right hnpos hexp) hconst
  · have hn₁ : n ≤ 1 := by omega
    have hnb : n ^ b ≤ 1 := by
      simpa only [one_pow] using Nat.pow_le_pow_left hn₁ b
    have hm : max (n ^ b + b) (a + 1) ≤ k :=
      max_le (by dsimp only [k]; omega) (by dsimp only [k]; omega)
    have hd : k ^ a + a ≤ d := by dsimp only [d]; omega
    exact (Nat.add_le_add_right (Nat.pow_le_pow_left hm a) a).trans (by omega)

private theorem profile_of_critical {F : Type} [CommSemiring F]
    (h : criticalFamily F ∈ VP F) : UniformProfile F := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨d, hd⟩ := absorb a 1
  refine ⟨d, ?_⟩
  intro m v hv
  let t := max (m ^ 1 + 1) (a + 1)
  have ht : a + 1 ≤ t := le_max_right _ _
  have hm : m ≤ t + 1 := by
    have hle : m ^ 1 + 1 ≤ t := le_max_left _ _
    simp only [pow_one] at hle
    omega
  have hcut : t ^ a + a < t ^ t + t + 1 := by
    have hpow : t ^ a ≤ t ^ t := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hout : Bounded (representative F t).output (t ^ a + a) := ha t
  exact bounded_mono
    ((representative_spec F t).2 _ hcut hout v (bounded_mono hv hm)) (hd m)

private theorem collapse_of_profile {F : Type} [CommSemiring F]
    (hp : UniformProfile F) : VP F = VNP F := by
  obtain ⟨a, hc⟩ := hp
  refine Set.Subset.antisymm (vp_subset_vnp F) ?_
  rintro f ⟨r, g, ⟨b, hb⟩, hout⟩
  obtain ⟨d, hd⟩ := absorb a b
  refine ⟨d, fun n => ?_⟩
  let v : Test F := { vars := f.vars n, fin := f.fin n, bits := r n, verifier := g n }
  have hv : Bounded v.verifier (n ^ b + b) := hb n
  change Bounded (f.poly n) (n ^ d + d)
  rw [hout n]
  change Bounded v.output (n ^ d + d)
  apply bounded_mono (hc _ v hv)
  exact (Nat.add_le_add_right
    (Nat.pow_le_pow_left (le_max_left (n ^ b + b) (a + 1)) a) a).trans (hd n)

theorem notP_iff_uniformProfile :
    ¬ P ↔ ∃ (F : Type) (_ : Field F), UniformProfile F := by
  rw [notP_iff_field_eq]
  constructor
  · rintro ⟨F, inst, heq⟩
    letI : Field F := inst
    refine ⟨F, inst, profile_of_critical ?_⟩
    rw [heq]
    exact criticalFamily_mem_VNP F
  · rintro ⟨F, inst, hp⟩
    letI : Field F := inst
    exact ⟨F, inst, collapse_of_profile hp⟩

end WitnessProfile



end Problem
