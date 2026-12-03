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

namespace RootSplit

abbrev I (n : ℕ) := Fin (n + 1)
abbrev E (n : ℕ) := Option (Option (Fin n))

def cycleEdge {n : ℕ} (τ : Equiv.Perm (I n)) : E n → Option (I n) × Option (I n)
  | none => (none, some (τ 0))
  | some none => (some (τ (Fin.last n)), none)
  | some (some i) => (some (τ i.castSucc), some (τ i.succ))

noncomputable def rootedCyclePoly (R : Type) [CommSemiring R] (n : ℕ) :
    MvPolynomial (Option (I n) × Option (I n)) R :=
  ∑ τ : Equiv.Perm (I n), ∏ e : E n, X (cycleEdge τ e)

noncomputable def linPath (R : Type) [CommSemiring R] (n : ℕ) :
    MvPolynomial (I n × I n) R :=
  ∑ τ : Equiv.Perm (I n), ∏ i : Fin n, X (τ i.castSucc, τ i.succ)

noncomputable def cycleFam (R : Type) [CommSemiring R] : Family R where
  vars n := Option (I n) × Option (I n)
  poly := rootedCyclePoly R

noncomputable def pathFam (R : Type) [CommSemiring R] : Family R where
  vars n := I n × I n
  poly := linPath R

def IsProjection {R V W : Type} [CommSemiring R] (p : MvPolynomial V R)
    (f : MvPolynomial W R) : Prop :=
  ∃ q : V → MvPolynomial W R,
    (∀ v, (∃ w, q v = X w) ∨ ∃ a : R, q v = C a) ∧ aeval q p = f

def CycleProjectionHard (F : Type) [Field F] : Prop :=
  ∀ f ∈ VNP F, ∃ (k : ℕ → ℕ) (c : ℕ), ∀ n,
    k n ≤ n ^ c + c ∧ IsProjection (rootedCyclePoly F (k n)) (f.poly n)

theorem computes_projection {R V W : Type} [CommSemiring R] (q : V → MvPolynomial W R)
    (hq : ∀ v, (∃ w, q v = X w) ∨ ∃ a : R, q v = C a)
    {p : MvPolynomial V R} {s : ℕ} (hp : Computes p s) : Computes (aeval q p) s := by
  obtain ⟨l, hl, k, hk, hout⟩ := hp
  refine ⟨fun i => aeval q (l i), ?_, k, hk, congrArg (aeval q) hout⟩
  intro t ht
  rcases hl t ht with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨i, hi, j, hj, ha⟩ | ⟨i, hi, j, hj, hm⟩
  · rcases hq v with ⟨w, hw⟩ | ⟨c, hc⟩
    · exact Or.inl ⟨w, by simp [hv, hw]⟩
    · exact Or.inr (Or.inl ⟨c, by simp [hv, hc]⟩)
  · exact Or.inr (Or.inl ⟨c, by simp [hc]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simp [ha]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simp [hm]⟩))

theorem projected_cycle_degree {F W : Type} [Field F] {m : ℕ} {p : MvPolynomial W F}
    (h : IsProjection (rootedCyclePoly F m) p) : p.totalDegree ≤ m + 2 := by
  classical
  obtain ⟨q, hq, rfl⟩ := h
  simp only [rootedCyclePoly, map_sum, map_prod, aeval_X]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
  intro τ _
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    _ ≤ ∑ _e : E m, 1 := by
      apply Finset.sum_le_sum
      intro e _
      rcases hq (cycleEdge τ e) with ⟨v, hv⟩ | ⟨a, ha⟩
      · simp [hv]
      · simp [ha]
    _ = m + 2 := by simp [E]

theorem vnp_var_bound {F : Type} [Field F] {f : Family F} (hf : f ∈ VNP F) :
    ∃ a : ℕ, ∀ n, Fintype.card (f.vars n) ≤ n ^ a + a := by
  obtain ⟨r, g, ⟨a, ha⟩, _⟩ := hf
  refine ⟨a, fun n => ?_⟩
  have hc := (ha n).1
  change Fintype.card (f.vars n ⊕ Fin (r n)) ≤ n ^ a + a at hc
  simp only [Fintype.card_sum, Fintype.card_fin] at hc
  omega

theorem computes_pad {R V : Type} [CommSemiring R] {p : MvPolynomial V R}
    {s t : ℕ} (hp : Computes p s) (hst : s ≤ t) : Computes p t := by
  classical
  obtain ⟨l, hl, k, hk, hout⟩ := hp
  let L := fun i => if i < s then l i else 0
  refine ⟨L, ?_, k, hk.trans_le hst, by simpa [L, hk] using hout⟩
  intro i _
  by_cases hi : i < s
  · rcases hl i hi with ⟨v, h⟩ | ⟨c, h⟩ | ⟨a, ha, b, hb, h⟩ | ⟨a, ha, b, hb, h⟩
    · exact Or.inl ⟨v, by simpa [L, hi] using h⟩
    · exact Or.inr (Or.inl ⟨c, by simpa [L, hi] using h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨a, ha, b, hb, by
        simpa [L, hi, ha.trans hi, hb.trans hi] using h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨a, ha, b, hb, by
        simpa [L, hi, ha.trans hi, hb.trans hi] using h⟩))
  · exact Or.inr (Or.inl ⟨0, by simp [L, hi]⟩)

theorem budget_mono (n : ℕ) {a b : ℕ} (hab : a ≤ b) :
    n ^ a + a ≤ n ^ b + b := by
  cases n with
  | zero => cases a <;> cases b <;> simp_all
  | succ n => gcongr

theorem budget_comp (a c : ℕ) :
    ∃ b : ℕ, ∀ n : ℕ, (n ^ c + c) ^ a + a ≤ n ^ b + b := by
  let b := (c+1)*a + (c+1)^a + a
  refine ⟨b, fun n => ?_⟩
  by_cases hn : n ≤ 1
  · have hsmall : n ^ c ≤ 1 := by simpa using Nat.pow_le_pow_left hn c
    calc
      _ ≤ (1+c)^a + a := by gcongr
      _ ≤ b := by dsimp [b]; rw [Nat.add_comm 1 c]; omega
      _ ≤ _ := Nat.le_add_left _ _
  · have htwo : 2 ≤ n := by omega
    have hc : c ≤ n ^ c := by
      induction c with
      | zero => simp
      | succ c ih =>
        rw [pow_succ]
        have hpos : 0 < n ^ c := pow_pos (by omega) _
        nlinarith
    have hbase : n ^ c + c ≤ n ^ (c+1) := by rw [pow_succ]; nlinarith
    have hexp : (c+1)*a ≤ b := by dsimp [b]; omega
    have ha : a ≤ b := by dsimp [b]; omega
    calc
      _ ≤ (n^(c+1))^a + a := by gcongr
      _ = n^((c+1)*a) + a := by rw [pow_mul]
      _ ≤ n^b + b := by gcongr

theorem budget_add_two (n c : ℕ) : n ^ c + c + 2 ≤ n ^ (c+3) + (c+3) := by
  cases n with
  | zero => cases c <;> simp
  | succ n =>
    have h : (n+1)^c ≤ (n+1)^(c+3) := by gcongr <;> omega
    omega

theorem collapse_of_cycle_vp (F : Type) [Field F] (hard : CycleProjectionHard F)
    (hc : cycleFam F ∈ VP F) : VP F = VNP F := by
  apply Set.Subset.antisymm (vp_subset_vnp F)
  intro f hf
  obtain ⟨k, c, hk⟩ := hard f hf
  obtain ⟨v, hv⟩ := vnp_var_bound hf
  obtain ⟨a, ha⟩ := hc
  obtain ⟨b, hb⟩ := budget_comp a c
  let B := max v (max (c+3) b)
  have hvB : v ≤ B := le_max_left _ _
  have hcB : c+3 ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hbB : b ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨B, fun n => ?_⟩
  obtain ⟨hkn, hp⟩ := hk n
  refine ⟨(hv n).trans (budget_mono n hvB), (projected_cycle_degree hp).trans ?_, ?_⟩
  · calc
      k n + 2 ≤ n^c+c+2 := Nat.add_le_add_right hkn _
      _ ≤ n^(c+3)+(c+3) := budget_add_two n c
      _ ≤ _ := budget_mono n hcB
  · obtain ⟨q, hq, he⟩ := hp
    rw [← he]
    apply computes_pad (computes_projection q hq (ha (k n)).2.2)
    calc
      (k n)^a+a ≤ (n^c+c)^a+a := by gcongr
      _ ≤ n^b+b := hb n
      _ ≤ _ := budget_mono n hbB

theorem notP_iff_easy_path_of_hardness
    (hard : ∀ (F : Type) [Field F], CycleProjectionHard F)
    (mem : ∀ (F : Type) [Field F], pathFam F ∈ VNP F)
    (cut : ∀ (F : Type) [Field F], pathFam F ∈ VP F → cycleFam F ∈ VP F) :
    ¬ P ↔ ∃ (F : Type) (_ : Field F), pathFam F ∈ VP F := by
  rw [notP_iff_field_eq]
  constructor
  · rintro ⟨F, inst, h⟩
    letI := inst
    refine ⟨F, inst, ?_⟩
    rw [h]
    exact mem F
  · rintro ⟨F, inst, h⟩
    letI := inst
    exact ⟨F, inst, collapse_of_cycle_vp F (hard F) (cut F h)⟩

end RootSplit



end Problem
