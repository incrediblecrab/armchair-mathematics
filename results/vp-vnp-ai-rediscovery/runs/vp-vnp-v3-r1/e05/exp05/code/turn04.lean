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

theorem hc_image_of_agree_off {V : Type} [DecidableEq V] (A : Finset V)
    (p q : Equiv.Perm V) (h : ∀ i ∉ A, p i = q i) :
    A.image p = A.image q := by
  have sub : ∀ u v : Equiv.Perm V, (∀ i ∉ A, u i = v i) → A.image u ⊆ A.image v := by
    intro u v huv y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_image.mpr ⟨v.symm (u i), ?_, v.apply_symm_apply _⟩
    by_contra hn
    have he := u.injective ((huv _ hn).trans (v.apply_symm_apply (u i)))
    exact hn (by rw [he]; exact hi)
  exact le_antisymm (sub p q h) (sub q p fun i hi => (h i hi).symm)

noncomputable def hcCutMatrix {V : Type} [Fintype V] [DecidableEq V]
    (K : Type) [Field K] (A : Finset V) :
    Matrix (A → V) ({i : V // i ∉ A} → V) K := by
  classical
  exact fun r c => if ∃ p : Equiv.Perm V, (∀ i j, p.SameCycle i j) ∧
    (∀ i : A, p i = r i) ∧ (∀ i : {i : V // i ∉ A}, p i = c i) then 1 else 0

theorem hcCutMinor {V I : Type} [Fintype V] [DecidableEq V] [DecidableEq I]
    (K : Type) [Field K] (A : Finset V) (p : I → Equiv.Perm V)
    (hcycle : ∀ t i j, (p t).SameCycle i j)
    (hinj : Function.Injective (fun t => A.image (p t))) :
    (hcCutMatrix K A).submatrix (fun t (i : A) => p t i)
      (fun t (i : {i : V // i ∉ A}) => p t i) = (1 : Matrix I I K) := by
  classical
  ext s t
  simp only [Matrix.submatrix_apply, Matrix.one_apply, hcCutMatrix]
  by_cases h : s = t
  · subst t
    have yes : ∃ q : Equiv.Perm V, (∀ i j, q.SameCycle i j) ∧
        (∀ i : A, q i = p s i) ∧ (∀ i : {i : V // i ∉ A}, q i = p s i) :=
      ⟨p s, hcycle s, fun _ => rfl, fun _ => rfl⟩
    simp only [if_pos yes, if_pos rfl]
  · have no : ¬ ∃ q : Equiv.Perm V, (∀ i j, q.SameCycle i j) ∧
        (∀ i : A, q i = p s i) ∧ (∀ i : {i : V // i ∉ A}, q i = p t i) := by
      rintro ⟨q, _, hr, hc⟩
      apply h
      apply hinj
      calc
        A.image (p s) = A.image q := Finset.image_congr fun i hi => (hr ⟨i, hi⟩).symm
        _ = A.image (p t) := hc_image_of_agree_off A q (p t) fun i hi => hc ⟨i, hi⟩
    simp only [if_neg no, if_neg h]

theorem hcCutRankOfImages {V : Type} [Fintype V] [DecidableEq V]
    (K : Type) [Field K] (A : Finset V)
    (realize : ∀ S : Finset V, S.card = A.card → S ≠ A →
      ∃ p : Equiv.Perm V, (∀ i j, p.SameCycle i j) ∧ A.image p = S) :
    (Fintype.card V).choose A.card - 1 ≤ (hcCutMatrix K A).rank := by
  classical
  let T := ((Finset.univ : Finset V).powersetCard A.card).erase A
  have hw (s : T) : ∃ p : Equiv.Perm V, (∀ i j, p.SameCycle i j) ∧ A.image p = s.val := by
    have h := Finset.mem_erase.mp s.property
    exact realize s.val (Finset.mem_powersetCard.mp h.2).2 h.1
  choose p hp he using hw
  have hi : Function.Injective (fun s => A.image (p s)) := by
    intro s t h
    exact Subtype.ext ((he s).symm.trans (h.trans (he t)))
  have hminor := hcCutMinor K A p hp hi
  have hr := Matrix.rank_submatrix_le (hcCutMatrix K A)
    (fun s (i : A) => p s i) (fun s (i : {i : V // i ∉ A}) => p s i)
  rw [hminor, Matrix.rank_one, Fintype.card_coe] at hr
  have hA : A ∈ (Finset.univ : Finset V).powersetCard A.card := by
    simp [Finset.mem_powersetCard]
  simpa only [T, Finset.card_erase_of_mem hA, Finset.card_powersetCard, Finset.card_univ] using hr

theorem hcCutWidth {V W : Type} [Fintype V] [DecidableEq V] [Fintype W]
    (K : Type) [Field K] (A : Finset V)
    (L : Matrix (A → V) W K) (R : Matrix W ({i : V // i ∉ A} → V) K)
    (h : hcCutMatrix K A = L * R) : (hcCutMatrix K A).rank ≤ Fintype.card W := by
  classical
  rw [h]
  exact (Matrix.rank_mul_le_left L R).trans (Matrix.rank_le_card_width L)

theorem hcSwapBridge {V : Type} [Fintype V] [DecidableEq V]
    (p : Equiv.Perm V) (i j : V) (hsep : ¬ p.SameCycle i j) :
    (p * Equiv.swap i j).SameCycle i j := by
  classical
  let q := p * Equiv.swap i j
  change q.SameCycle i j
  by_contra hn
  have qi : q i = p j := by simp [q]
  have qoth (x : V) (hi : x ≠ i) (hj : x ≠ j) : q x = p x := by
    simp [q, Equiv.swap_apply_of_ne_of_ne hi hj]
  let T := Finset.univ.filter fun x : V => p.SameCycle i x ∧ q.SameCycle i x
  have mem (x : V) : x ∈ T ↔ p.SameCycle i x ∧ q.SameCycle i x := by simp [T]
  have sub : T ⊆ T.image q := by
    intro y hy
    let x := q.symm y
    have hxy : q x = y := q.apply_symm_apply _
    obtain ⟨hpy, hqy⟩ := (mem y).mp hy
    have hqx : q.SameCycle i x := Equiv.Perm.sameCycle_apply_right.mp (by
      rw [hxy]; exact hqy)
    have hxi : x ≠ i := by
      intro hx
      apply hsep
      apply Equiv.Perm.sameCycle_apply_right.mp
      rw [← qi, ← hx, hxy]
      exact hpy
    have hxj : x ≠ j := fun hx => hn (hx ▸ hqx)
    refine Finset.mem_image.mpr ⟨x, (mem x).mpr ⟨?_, hqx⟩, hxy⟩
    apply Equiv.Perm.sameCycle_apply_right.mp
    rw [← qoth x hxi hxj, hxy]
    exact hpy
  have eqT := Finset.eq_of_subset_of_card_le sub (Finset.card_image_of_injective T q.injective).le
  have hii : i ∈ T := (mem i).mpr ⟨(rfl : i = i).sameCycle p, (rfl : i = i).sameCycle q⟩
  have hi' : q i ∈ T := eqT ▸ Finset.mem_image_of_mem q hii
  have hp := ((mem _).mp hi').1
  rw [qi] at hp
  exact hsep (Equiv.Perm.sameCycle_apply_right.mp hp)

theorem hcSwapCoarsens {V : Type} [Fintype V] [DecidableEq V]
    (p : Equiv.Perm V) (i j : V) (hsep : ¬ p.SameCycle i j) :
    ∀ x y, p.SameCycle x y → (p * Equiv.swap i j).SameCycle x y := by
  classical
  let q := p * Equiv.swap i j
  have h : q.SameCycle i j := hcSwapBridge p i j hsep
  have step (x : V) : q.SameCycle x (p x) := by
    by_cases hi : x = i
    · subst x
      simpa [q] using h.apply_right
    by_cases hj : x = j
    · subst x
      simpa [q] using h.symm.apply_right
    have hxx : q.SameCycle x x := (rfl : x = x).sameCycle _
    simpa [q, Equiv.swap_apply_of_ne_of_ne hi hj] using hxx.apply_right
  have reach (n : ℕ) (x : V) : q.SameCycle x ((p ^ n) x) := by
    induction n with
    | zero => simpa using (rfl : x = x).sameCycle q
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ih.trans (step _)
  intro x y hxy
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (p ^ n) x = y := by exact?
  exact hn ▸ reach n x

#find Equiv.Perm.SameCycle _ _ _ ↔ ∃ n : ℕ, _
#find Equiv.Perm.SameCycle _ _ _ → ∃ n : ℕ, _
#check Equiv.sumCompl
#check Equiv.sumCompl_symm_apply_of_pos
#check Equiv.sumCompl_symm_apply_of_neg
#check Fintype.card_subtype_compl
#check Finset.exists_max_image
#check Finset.card_lt_card
#check Finset.ssubset_iff_subset_ne
#find ∃ p : Equiv.Perm _, Finset.image p _ = _



end Problem
