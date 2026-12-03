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

namespace UniversalVerifier

abbrev Slots (m : ℕ) := Fin m ⊕ Fin m
abbrev Public (A : Type) (m : ℕ) := A ⊕ (Fin m ⊕ Fin m)

def wire {A : Type} {m : ℕ} : A ⊕ Slots m → Public A m ⊕ Fin m
  | .inl a => .inl (.inl a)
  | .inr (.inl v) => .inl (.inr (.inl v))
  | .inr (.inr j) => .inr j

noncomputable def masked {A F : Type} [CommRing F] {m : ℕ}
    (q : MvPolynomial (A ⊕ Slots m) F) : MvPolynomial (Public A m ⊕ Fin m) F :=
  (∏ j : Fin m, (1 - X (.inl (.inr (.inr j))) * X (.inr j))) * rename wire q

noncomputable def padCoeff {J K : Type} (A : Type) [Zero A] [One A] (ι : J ↪ K) (k : K) : A := by
  classical
  exact if k ∈ Set.range ι then 0 else 1

noncomputable def padMask {V J K R : Type} [CommRing R] [Fintype K] (ι : J ↪ K) :
    MvPolynomial (V ⊕ K) R :=
  ∏ k : K, (1 - C (padCoeff R ι k) * X (.inr k))

noncomputable def liftFree {V W K R : Type} [CommSemiring R] (θ : V → MvPolynomial W R) :
    MvPolynomial (V ⊕ K) R →ₐ[R] MvPolynomial (W ⊕ K) R :=
  aeval (Sum.elim (fun v => rename Sum.inl (θ v)) (fun k => X (.inr k)))

noncomputable def decode {V K F : Type} [CommSemiring F] (ι : V ↪ K) (k : K) :
    MvPolynomial V F := by
  classical
  exact if h : ∃ v, ι v = k then X h.choose else C 0

@[simp] theorem decode_image {V K F : Type} [CommSemiring F] (ι : V ↪ K) (v : V) :
    decode (F := F) ι (ι v) = X v := by
  classical
  have hv : ∃ z, ι z = ι v := ⟨v, rfl⟩
  simp only [decode, dif_pos hv]
  rw [ι.injective hv.choose_spec]

theorem decode_leaf {V K F : Type} [CommSemiring F] (ι : V ↪ K) (k : K) :
    (∃ v, decode (F := F) ι k = X v) ∨ ∃ c, decode (F := F) ι k = C c := by
  classical
  unfold decode
  split
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr ⟨_, rfl⟩

noncomputable def routing {A V J F : Type} [CommRing F] {m : ℕ}
    (c : A → F) (ι : V ↪ Fin m) (κ : J ↪ Fin m) : Public A m → MvPolynomial V F
  | .inl a => C (c a)
  | .inr (.inl i) => decode ι i
  | .inr (.inr j) => C (padCoeff F κ j)

noncomputable def slotEval {V F : Type} [CommRing F] {m : ℕ} (ι : V ↪ Fin m) :
    Slots m → MvPolynomial (V ⊕ Fin m) F :=
  Sum.elim (fun v => rename Sum.inl (decode ι v)) (fun j => X (.inr j))

theorem slotEval_recovers {V J F : Type} [CommRing F] {m : ℕ}
    (ι : V ↪ Fin m) (κ : J ↪ Fin m) (g : MvPolynomial (V ⊕ J) F) :
    aeval (slotEval ι) (rename (Sum.map ι κ) g) = rename (Sum.map id κ) g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    cases i <;> simp [slotEval]

theorem routed_core {A V J F : Type} [CommRing F] {m : ℕ}
    (c : A → F) (ι : V ↪ Fin m) (κ : J ↪ Fin m) (q : MvPolynomial (A ⊕ Slots m) F) :
    liftFree (routing c ι κ) (rename wire q) =
      aeval (slotEval ι) (aeval (Sum.elim (fun a => C (c a)) X) q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [liftFree]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p z hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp]
    congr 1
    rcases z with a | (i | j) <;> simp [wire, routing, slotEval, liftFree]

theorem masked_fixed_projection {A V J F : Type} [CommRing F] {m : ℕ}
    (ι : V ↪ Fin m) (κ : J ↪ Fin m)
    (q : MvPolynomial (A ⊕ Slots m) F) (g : MvPolynomial (V ⊕ J) F)
    (hr : ∃ c : A → F, aeval (Sum.elim (fun a => C (c a)) X) q = rename (Sum.map ι κ) g) :
    ∃ θ : Public A m → MvPolynomial V F,
      (∀ u, (∃ v, θ u = X v) ∨ ∃ a, θ u = C a) ∧
        liftFree θ (masked q) = padMask κ * rename (Sum.map id κ) g := by
  obtain ⟨c, hc⟩ := hr
  refine ⟨routing c ι κ, ?_, ?_⟩
  · rintro (a | (i | j))
    · exact Or.inr ⟨c a, rfl⟩
    · exact decode_leaf ι i
    · exact Or.inr ⟨padCoeff F κ j, rfl⟩
  · unfold masked
    rw [map_mul, routed_core, hc, slotEval_recovers]
    congr 1
    unfold padMask
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro j _
    simp [liftFree, routing]

noncomputable def extendBits {J K : Type} (ι : J ↪ K) (b : J → Bool) (k : K) : Bool := by
  classical
  exact if h : ∃ j, ι j = k then b h.choose else false

@[simp] theorem extendBits_at {J K : Type} (ι : J ↪ K) (b : J → Bool) (j : J) :
    extendBits ι b (ι j) = b j := by
  classical
  have h : ∃ i, ι i = ι j := ⟨j, rfl⟩
  simp only [extendBits, dif_pos h]
  rw [ι.injective h.choose_spec]

theorem extendBits_characterization {J K : Type} (ι : J ↪ K) (e : K → Bool) (b : J → Bool) :
    e = extendBits ι b ↔ (∀ k, k ∉ Set.range ι → e k = false) ∧ (fun j => e (ι j)) = b := by
  classical
  constructor
  · rintro rfl
    refine ⟨fun k hk => ?_, funext (extendBits_at ι b)⟩
    exact dif_neg hk
  · rintro ⟨hpad, rfl⟩
    funext k
    by_cases hk : k ∈ Set.range ι
    · obtain ⟨j, rfl⟩ := hk
      simp
    · have hnot : ¬∃ j, ι j = k := hk
      simp [extendBits, hnot, hpad k hk]

theorem masked_padding_sum {J K A : Type} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]
    [CommRing A] (ι : J ↪ K) (f : (J → Bool) → A) :
    (∑ e : K → Bool, ((∏ k : K, (1 - padCoeff A ι k * (if e k then 1 else 0))) *
      f (fun j => e (ι j)))) = ∑ b : J → Bool, f b := by
  classical
  calc
    _ = ∑ e : K → Bool, ∑ b : J → Bool, if e = extendBits ι b then f b else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      by_cases good : ∀ k, k ∉ Set.range ι → e k = false
      · have hm : (∏ k : K, (1 - padCoeff A ι k * (if e k then 1 else 0))) = 1 := by
          apply Finset.prod_eq_one
          intro k _
          by_cases h : k ∈ Set.range ι
          · simp [padCoeff, h]
          · simp [padCoeff, h, good k h]
        let b₀ := fun j => e (ι j)
        have he : e = extendBits ι b₀ := (extendBits_characterization ι e b₀).mpr ⟨good, rfl⟩
        rw [hm, one_mul, Finset.sum_eq_single b₀]
        · rw [if_pos he]
        · intro b _ hb
          exact if_neg (fun h => hb ((extendBits_characterization ι e b).mp h).2.symm)
        · simp
      · have bad : ∃ k, k ∉ Set.range ι ∧ e k ≠ false := by
          push Not at good
          exact good
        obtain ⟨k, hk, hke⟩ := bad
        have hkt : e k = true := by cases h : e k <;> simp_all
        have hm : (∏ j : K, (1 - padCoeff A ι j * (if e j then 1 else 0))) = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_univ k)
          simp [padCoeff, hk, hkt]
        rw [hm, zero_mul]
        symm
        exact Finset.sum_eq_zero fun b _ => if_neg (fun h => good ((extendBits_characterization ι e b).mp h).1)
    _ = ∑ b : J → Bool, ∑ e : K → Bool, if e = extendBits ι b then f b else 0 :=
      Finset.sum_comm
    _ = _ := by simp [Finset.sum_ite_eq']

noncomputable def plug {V J R : Type} [CommSemiring R] (e : J → Bool) :
    MvPolynomial (V ⊕ J) R →ₐ[R] MvPolynomial V R :=
  aeval (Sum.elim X fun j => if e j then 1 else 0)

noncomputable def bitSum {V J R : Type} [CommSemiring R] [Fintype J] [DecidableEq J]
    (p : MvPolynomial (V ⊕ J) R) : MvPolynomial V R :=
  ∑ e : J → Bool, plug e p

@[simp] theorem plug_rename_inl {V K R : Type} [CommSemiring R]
    (e : K → Bool) (q : MvPolynomial V R) :
    plug e (rename (Sum.inl : V → V ⊕ K) q) = q := by
  induction q using MvPolynomial.induction_on <;> simp_all [plug]

@[simp] theorem plug_X_inl {V K R : Type} [CommSemiring R] (e : K → Bool) (v : V) :
    plug e (X (.inl v) : MvPolynomial (V ⊕ K) R) = X v := by simp [plug]

@[simp] theorem liftFree_X_inl {V W K R : Type} [CommSemiring R]
    (θ : V → MvPolynomial W R) (v : V) :
    liftFree θ (X (.inl v) : MvPolynomial (V ⊕ K) R) = rename Sum.inl (θ v) := by
  simp [liftFree]

theorem plug_liftFree {V W K R : Type} [CommSemiring R]
    (θ : V → MvPolynomial W R) (e : K → Bool) (q : MvPolynomial (V ⊕ K) R) :
    plug e (liftFree θ q) = aeval θ (plug e q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [liftFree, plug]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp]
    congr 1
    cases i with
    | inl v => simp
    | inr k => cases h : e k <;> simp [liftFree, plug, h]

theorem bitSum_liftFree {V W K R : Type} [CommSemiring R] [Fintype K] [DecidableEq K]
    (θ : V → MvPolynomial W R) (q : MvPolynomial (V ⊕ K) R) :
    bitSum (liftFree θ q) = aeval θ (bitSum q) := by
  simp [bitSum, plug_liftFree, map_sum]

theorem plug_padMask {V J K R : Type} [CommRing R] [Fintype K] (ι : J ↪ K) (e : K → Bool) :
    plug e (padMask (V := V) (R := R) ι) =
      ∏ k : K, (1 - padCoeff (MvPolynomial V R) ι k * (if e k then 1 else 0)) := by
  classical
  unfold padMask
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro k _
  by_cases hk : k ∈ Set.range ι <;> simp [plug, padCoeff, hk]

theorem plug_rename_bits {V J K R : Type} [CommSemiring R] (ι : J ↪ K)
    (e : K → Bool) (g : MvPolynomial (V ⊕ J) R) :
    plug e (rename (Sum.map id ι) g) = plug (fun j => e (ι j)) g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp [plug]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, hp]
    cases v <;> simp [plug]

theorem bitSum_padded {V J K R : Type} [CommRing R] [Fintype J] [Fintype K]
    [DecidableEq J] [DecidableEq K] (ι : J ↪ K) (g : MvPolynomial (V ⊕ J) R) :
    bitSum (padMask ι * rename (Sum.map id ι) g) = bitSum g := by
  unfold bitSum
  simp only [map_mul, plug_padMask, plug_rename_bits]
  exact masked_padding_sum ι fun b => plug b g

noncomputable def embedSlots {V : Type} [Fintype V] {m : ℕ} (hv : Fintype.card V ≤ m) : V ↪ Fin m :=
  (Fintype.equivFin V).toEmbedding.trans (Fin.castLEEmb hv)

theorem masked_sum_projects {A V F : Type} [CommRing F] [Fintype V] {m r : ℕ}
    (q : MvPolynomial (A ⊕ Slots m) F) (g : MvPolynomial (V ⊕ Fin r) F)
    (hu : ∀ p : MvPolynomial (Slots m) F, Computes p m → p.totalDegree ≤ m →
      ∃ c : A → F, aeval (Sum.elim (fun a => C (c a)) X) q = p)
    (hv : Fintype.card V + r ≤ m) (hs : Computes g m) (hd : g.totalDegree ≤ m) :
    ∃ θ : Public A m → MvPolynomial V F,
      (∀ u, (∃ v, θ u = X v) ∨ ∃ a, θ u = C a) ∧
      aeval θ (bitSum (masked q)) = bitSum g := by
  classical
  let ι : V ↪ Fin m := embedSlots (by omega)
  let κ : Fin r ↪ Fin m := Fin.castLEEmb (by omega)
  obtain ⟨θ, hθ, he⟩ := masked_fixed_projection ι κ q g
    (hu _ (computes_rename (Sum.map ι κ) hs) ((MvPolynomial.totalDegree_rename_le _ _).trans hd))
  exact ⟨θ, hθ, by rw [← bitSum_liftFree, he, bitSum_padded]⟩

end UniversalVerifier



end Problem
