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

namespace LocalBudget

structure Test (F : Type) [CommSemiring F] where
  vars : Type
  [fin : Fintype vars]
  bits : ℕ
  verifier : MvPolynomial (vars ⊕ Fin bits) F

attribute [instance] Test.fin

variable {F : Type} [CommSemiring F]

noncomputable def target (c : Test F) : MvPolynomial c.vars F :=
  ∑ e : Fin c.bits → Bool,
    aeval (Sum.elim X fun i => if e i then 1 else 0) c.verifier

def Fits (c : Test F) (s : ℕ) : Prop :=
  Fintype.card (c.vars ⊕ Fin c.bits) ≤ s ∧
    c.verifier.totalDegree ≤ s ∧ Computes c.verifier s

private def Small (c : Test F) (s : ℕ) : Prop :=
  Fintype.card c.vars ≤ s ∧ (target c).totalDegree ≤ s ∧ Computes (target c) s

private theorem pad {V : Type} {p : MvPolynomial V F} {s t : ℕ}
    (hp : Computes p s) (hst : s ≤ t) : Computes p t := by
  obtain ⟨l, hl, o, ho, hout⟩ := hp
  refine ⟨fun i => if i < s then l i else 0, ?_, o, ho.trans_le hst, by simpa [ho] using hout⟩
  intro k _
  by_cases hk : k < s
  · simp only [if_pos hk]
    rcases hl k hk with h | h | ⟨i, hi, j, hj, he⟩ | ⟨i, hi, j, hj, he⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by
        simpa [hi.trans hk, hj.trans hk] using he⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by
        simpa [hi.trans hk, hj.trans hk] using he⟩))
  · exact Or.inr (Or.inl ⟨0, by simp [hk]⟩)

private theorem fits_mono {c : Test F} {s t : ℕ} (h : Fits c s) (hst : s ≤ t) :
    Fits c t :=
  ⟨h.1.trans hst, h.2.1.trans hst, pad h.2.2 hst⟩

private theorem small_mono {c : Test F} {s t : ℕ} (h : Small c s) (hst : s ≤ t) :
    Small c t :=
  ⟨h.1.trans hst, h.2.1.trans hst, pad h.2.2 hst⟩

private theorem absorb (u a : ℕ) :
    ∃ b : ℕ, ∀ n : ℕ, (n ^ u + u) ^ a + a ≤ n ^ b + b := by
  let b := (u + 1) * a + (1 + u) ^ a + a
  refine ⟨b, fun n => ?_⟩
  by_cases hn : n ≤ 1
  · have hn' : n ^ u ≤ 1 := by simpa using Nat.pow_le_pow_left hn u
    have h := Nat.pow_le_pow_left (Nat.add_le_add_right hn' u) a
    have hb : (1 + u) ^ a + a ≤ b := by dsimp only [b]; omega
    omega
  · have h2 : 2 ≤ n := by omega
    have aux (i : ℕ) : i ≤ 2 ^ i := by
      induction i with
      | zero => decide
      | succ i ih =>
        rw [pow_succ]
        have hpos : 0 < (2 : ℕ) ^ i := pow_pos (by decide) _
        omega
    have hu := (aux u).trans (Nat.pow_le_pow_left h2 u)
    have hbase : n ^ u + u ≤ n ^ (u + 1) := by
      rw [pow_succ]
      have hmul := Nat.mul_le_mul_left (n ^ u) h2
      omega
    have hpow := Nat.pow_le_pow_left hbase a
    rw [← pow_mul] at hpow
    have hexp : (u + 1) * a ≤ b := by dsimp only [b]; omega
    have ha : a ≤ b := by dsimp only [b]; omega
    exact Nat.add_le_add
      (hpow.trans (Nat.pow_le_pow_right (by omega : 0 < n) hexp)) ha

private theorem extend_on_indices {A : Type*} (I : ℕ → ℕ) (hinj : Function.Injective I)
    (C : ℕ → A) (d : A) (B : ℕ → A → Prop)
    (hC : ∀ k, B (I k) (C k)) (hd : ∀ n, B n d) :
    ∃ T : ℕ → A, (∀ n, B n (T n)) ∧ ∀ k, T (I k) = C k := by
  have fill (n : ℕ) : ∃ x : A, B n x ∧ ∀ j : ℕ, I j = n → x = C j := by
    rcases Classical.em (∃ k : ℕ, I k = n) with ⟨k, hk⟩ | h
    · refine ⟨C k, ?_, fun j hj => congrArg C (hinj (hk.trans hj.symm))⟩
      exact hk ▸ hC k
    · exact ⟨d, hd n, fun j hj => (h ⟨j, hj⟩).elim⟩
  exact ⟨fun n => (fill n).choose, fun n => (fill n).choose_spec.1,
    fun k => (fill (I k)).choose_spec.2 k rfl⟩

theorem linear_diagonal_of_obstructions
    (H : ∀ a t : ℕ, ∃ n : ℕ, t ≤ n ∧
      ∃ c : Test F, Fits c n ∧ ¬ Computes (target c) (n ^ a + a)) :
    ∃ (T : ℕ → Test F) (I : ℕ → ℕ), (∀ n, Fits (T n) (n + 1)) ∧
      StrictMono I ∧ ∀ a, ¬ Computes (target (T (I a))) (I a ^ a + a) := by
  classical
  let N (a t : ℕ) : ℕ := (H a t).choose
  let I : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (N 0 0)
    (fun k last => N (k + 1) (last + 1))
  have hI : StrictMono I := strictMono_nat_of_lt_succ fun k => by
    change I k + 1 ≤ N (k + 1) (I k + 1)
    exact (H (k + 1) (I k + 1)).choose_spec.1
  have ex (k : ℕ) : ∃ c : Test F, Fits c (I k) ∧ ¬ Computes (target c) (I k ^ k + k) := by
    cases k with
    | zero => exact (H 0 0).choose_spec.2
    | succ k => exact (H (k + 1) (I k + 1)).choose_spec.2
  let A (k : ℕ) : Test F := (ex k).choose
  let d : Test F := { vars := Fin 0, bits := 0, verifier := 0 }
  have hd : Fits d 1 := by
    refine ⟨by simp [d], by simp [d], ?_⟩
    exact ⟨fun _ => 0, fun _ _ => Or.inr (Or.inl ⟨0, by simp⟩), 0, by decide, rfl⟩
  obtain ⟨T, hT, atI⟩ := extend_on_indices I hI.injective A d
    (fun n c => Fits c (n + 1))
    (fun k => fits_mono (c := A k) (s := I k) (ex k).choose_spec.1 (Nat.le_succ _))
    (fun n => fits_mono hd (Nat.succ_le_succ (Nat.zero_le n)))
  refine ⟨T, I, hT, hI, fun a => ?_⟩
  rw [atI a]
  exact (ex a).choose_spec.2

private theorem strict_of_diagonal (T : ℕ → Test F) (I : ℕ → ℕ)
    (hT : ∀ n, Fits (T n) (n + 1))
    (hard : ∀ a, ¬ Computes (target (T (I a))) (I a ^ a + a)) :
    VP F ⊂ VNP F := by
  let f : Family F :=
    { vars := fun n => (T n).vars, fin := fun n => (T n).fin, poly := fun n => target (T n) }
  have fits (n : ℕ) : Fits (T n) (n ^ 1 + 1) := by simpa only [pow_one] using hT n
  have hf : f ∈ VNP F :=
    ⟨fun n => (T n).bits, fun n => (T n).verifier, ⟨1, fits⟩, fun _ => rfl⟩
  refine ⟨vp_subset_vnp F, fun h => ?_⟩
  obtain ⟨a, ha⟩ := h hf
  exact hard a (ha (I a)).2.2

private theorem spaced_of_strict (h : VP F ⊂ VNP F) (a t : ℕ) :
    ∃ n : ℕ, t ≤ n ∧ ∃ c : Test F, Fits c n ∧ ¬ Small c (n ^ a + a) := by
  classical
  let b := max a (t ^ a + a)
  have ex : ∃ (m : ℕ) (c : Test F), Fits c m ∧ ¬ Small c (m ^ b + b) := by
    by_contra hex
    have bound (m : ℕ) (c : Test F) (hc : Fits c m) : Small c (m ^ b + b) := by
      by_contra hn
      exact hex ⟨m, c, hc, hn⟩
    apply h.2
    intro f hf
    obtain ⟨r, g, ⟨u, hu⟩, he⟩ := hf
    obtain ⟨v, hv⟩ := absorb u b
    refine ⟨v, fun n => ?_⟩
    let c : Test F :=
      { vars := f.vars n, fin := f.fin n, bits := r n, verifier := g n }
    have hfit : Fits c (n ^ u + u) := hu n
    have hout : target c = f.poly n := (he n).symm
    rw [← hout]
    exact small_mono (bound _ c hfit) (hv n)
  obtain ⟨m, c, hf, hn⟩ := ex
  refine ⟨max t m, le_max_left _ _, c, fits_mono hf (le_max_right _ _),
    fun hs => hn (small_mono hs ?_)⟩
  by_cases hm : m ≤ t
  · rw [max_eq_left hm]
    have hb : t ^ a + a ≤ b := le_max_right _ _
    omega
  · rw [max_eq_right (by omega : t ≤ m)]
    have hab : a ≤ b := le_max_left _ _
    exact Nat.add_le_add (Nat.pow_le_pow_right (by omega : 0 < m) hab) hab

private theorem degSum {ι V : Type} (s : Finset ι) (q : ι → MvPolynomial V F)
    (b : ℕ) (h : ∀ i ∈ s, (q i).totalDegree ≤ b) :
    (∑ i ∈ s, q i).totalDegree ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le
      (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))))

private theorem degProd {ι V : Type} (s : Finset ι) (q : ι → MvPolynomial V F)
    (w : ι → ℕ) (h : ∀ i ∈ s, (q i).totalDegree ≤ w i) :
    (∏ i ∈ s, q i).totalDegree ≤ ∑ i ∈ s, w i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add
      (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))))

private theorem degPow {V : Type} {q : MvPolynomial V F}
    (hq : q.totalDegree ≤ 1) (k : ℕ) : (q ^ k).totalDegree ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ih hq)

private theorem degSubst {V W : Type} (φ : V → MvPolynomial W F)
    (hφ : ∀ v, (φ v).totalDegree ≤ 1) (p : MvPolynomial V F) :
    (aeval φ p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  apply degSum
  intro d hd
  rw [aeval_monomial]
  have hh : (∏ v ∈ d.support, φ v ^ d v).totalDegree ≤ ∑ v ∈ d.support, d v :=
    degProd d.support (fun v => φ v ^ d v) (fun v => d v) (fun v _ => degPow (hφ v) _)
  have hD : (∑ v ∈ d.support, d v) ≤ p.totalDegree := le_totalDegree hd
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  change (C _ : MvPolynomial W F).totalDegree +
    (∏ v ∈ d.support, φ v ^ d v).totalDegree ≤ p.totalDegree
  simpa using hh.trans hD

theorem target_degree_le [Nontrivial F] (c : Test F) :
    (target c).totalDegree ≤ c.verifier.totalDegree := by
  classical
  unfold target
  apply degSum
  intro e _
  apply degSubst
  rintro (v | i)
  · simp
  · cases h : e i <;> simp [h]

theorem strict_iff_unbounded_gate_obstruction [Nontrivial F] :
    VP F ⊂ VNP F ↔ ∀ a t : ℕ, ∃ m : ℕ, t ≤ m ∧
      ∃ c : Test F, Fits c m ∧ ¬ Computes (target c) (m ^ a + a) := by
  constructor
  · intro h a t
    obtain ⟨m, hm, c, hc, hn⟩ := spaced_of_strict h (a + 1) (max t 1)
    have hmpos : 0 < m := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right t 1).trans hm)
    have hp : m ^ 1 ≤ m ^ (a + 1) := Nat.pow_le_pow_right hmpos (by omega)
    rw [pow_one] at hp
    have hvars := hc.1
    simp only [Fintype.card_sum, Fintype.card_fin] at hvars
    have hdeg := (target_degree_le c).trans hc.2.1
    refine ⟨m, (le_max_left t 1).trans hm, c, hc, fun he => hn ?_⟩
    exact ⟨by omega, by omega, pad he
      (Nat.add_le_add (Nat.pow_le_pow_right hmpos (Nat.le_succ a)) (Nat.le_succ a))⟩
  · intro H
    obtain ⟨T, I, hT, _, hard⟩ := linear_diagonal_of_obstructions H
    exact strict_of_diagonal T I hT hard

theorem P_iff_unbounded_gate_obstruction :
    P ↔ ∀ (F : Type) [Field F] (a t : ℕ), ∃ m : ℕ, t ≤ m ∧
      ∃ c : Test F, Fits c m ∧ ¬ Computes (target c) (m ^ a + a) := by
  constructor
  · intro h F inst
    exact strict_iff_unbounded_gate_obstruction.mp (h F)
  · intro h F inst
    exact strict_iff_unbounded_gate_obstruction.mpr (h F)

theorem P_iff_linear_diagonal :
    P ↔ ∀ (F : Type) [Field F], ∃ (T : ℕ → Test F) (I : ℕ → ℕ),
      (∀ n, Fits (T n) (n + 1)) ∧ StrictMono I ∧
        ∀ a, ¬ Computes (target (T (I a))) (I a ^ a + a) := by
  constructor
  · intro h F inst
    exact linear_diagonal_of_obstructions (strict_iff_unbounded_gate_obstruction.mp (h F))
  · intro h F inst
    obtain ⟨T, I, hT, _, hard⟩ := h F
    exact strict_of_diagonal T I hT hard

end LocalBudget



end Problem
