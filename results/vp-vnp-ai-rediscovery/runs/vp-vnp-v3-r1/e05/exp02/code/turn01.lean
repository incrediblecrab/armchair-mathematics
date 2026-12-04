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

namespace DiagonalCircuit

variable {R V : Type} [CommSemiring R]

def Seen (l : ℕ → MvPolynomial V R) (n : ℕ) : Set (MvPolynomial V R) :=
  {p | ∃ i < n, l i = p}

def Gate (S : Set (MvPolynomial V R)) (p : MvPolynomial V R) : Prop :=
  (∃ v, p = X v) ∨ (∃ a, p = C a) ∨
    (∃ x ∈ S, ∃ y ∈ S, p = x + y) ∨ (∃ x ∈ S, ∃ y ∈ S, p = x * y)

def Good (S : Set (MvPolynomial V R)) (n : ℕ) : Prop :=
  ∃ l : ℕ → MvPolynomial V R, (∀ k < n, Gate (Seen l k) (l k)) ∧ S ⊆ Seen l n

theorem Gate.mono {S T : Set (MvPolynomial V R)} {p} (h : Gate S p) (hst : S ⊆ T) :
    Gate T p := by
  rcases h with hx | hc | ⟨x, hx, y, hy, he⟩ | ⟨x, hx, y, hy, he⟩
  · exact Or.inl hx
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr (Or.inl ⟨x, hst hx, y, hst hy, he⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨x, hst hx, y, hst hy, he⟩))

theorem Good.computes {S : Set (MvPolynomial V R)} {n p} (h : Good S n) (hp : p ∈ S) :
    Computes p n := by
  obtain ⟨l, hl, hs⟩ := h
  refine ⟨l, ?_, hs hp⟩
  intro k hk
  rcases hl k hk with hx | hc | ⟨x, ⟨i, hi, rfl⟩, y, ⟨j, hj, rfl⟩, he⟩ |
    ⟨x, ⟨i, hi, rfl⟩, y, ⟨j, hj, rfl⟩, he⟩
  · exact Or.inl hx
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, he⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, he⟩))

theorem Good.cut {S T : Set (MvPolynomial V R)} {n} (h : Good S n) (ht : T ⊆ S) :
    Good T n := by
  obtain ⟨l, hl, hs⟩ := h
  exact ⟨l, hl, ht.trans hs⟩

theorem good_empty : Good (∅ : Set (MvPolynomial V R)) 0 :=
  ⟨fun _ => 0, by simp, Set.empty_subset _⟩

theorem Good.push {S : Set (MvPolynomial V R)} {n p} (h : Good S n) (hp : Gate S p) :
    Good (insert p S) (n + 1) := by
  obtain ⟨l, hl, hs⟩ := h
  let l' : ℕ → MvPolynomial V R := fun i => if i = n then p else l i
  have he (i : ℕ) (hi : i < n) : l' i = l i := by simp [l', ne_of_lt hi]
  have hn : l' n = p := by simp [l']
  have inc (k : ℕ) (hk : k ≤ n) : Seen l k ⊆ Seen l' k := by
    rintro q ⟨i, hi, eq⟩
    exact ⟨i, hi, (he i (hi.trans_le hk)).trans eq⟩
  refine ⟨l', ?_, ?_⟩
  · intro k hk
    by_cases hkn : k = n
    · subst k
      rw [hn]
      exact hp.mono (hs.trans (inc n le_rfl))
    · have hlt : k < n := by omega
      rw [he k hlt]
      exact (hl k hlt).mono (inc k hlt.le)
  · intro q hq
    rcases hq with rfl | hq
    · exact ⟨n, by omega, hn⟩
    · obtain ⟨i, hi, eq⟩ := hs hq
      exact ⟨i, by omega, (he i hi).trans eq⟩

theorem Good.pad {S : Set (MvPolynomial V R)} {n m} (h : Good S n) (hm : n ≤ m) :
    Good S m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => exact h
  | succ d ih =>
    have h' := ih.push (p := C (0 : R)) (Or.inr (Or.inl ⟨0, rfl⟩))
    exact h'.cut (by intro q hq; exact Or.inr hq)

theorem Good.batch {S : Set (MvPolynomial V R)} {k} (h : Good S k)
    (p : ℕ → MvPolynomial V R) (m d : ℕ)
    (step : ∀ i < m, ∀ {T : Set (MvPolynomial V R)} {t : ℕ},
      S ⊆ T → Good T t → Good (insert (p i) T) (t + d)) :
    Good (S ∪ {q | ∃ i < m, p i = q}) (k + m * d) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    let T := S ∪ {q | ∃ i < m, p i = q}
    have hT : Good T (k + m * d) := ih (fun i hi => step i (by omega))
    have hs : S ⊆ T := by intro q hq; exact Or.inl hq
    have h' := step m (by omega) hs hT
    rw [Nat.succ_mul, ← Nat.add_assoc]
    apply h'.cut
    rintro q (hq | ⟨i, hi, eq⟩)
    · exact Or.inr (Or.inl hq)
    · by_cases him : i = m
      · subst i
        exact Or.inl eq.symm
      · exact Or.inr (Or.inr ⟨i, by omega, eq⟩)

theorem Good.dot {S : Set (MvPolynomial V R)} {k} (h : Good S k)
    {ι : Type} (t : Finset ι) (u v : ι → MvPolynomial V R)
    (hu : ∀ i ∈ t, u i ∈ S) (hv : ∀ i ∈ t, v i ∈ S) :
    Good (insert (∑ i ∈ t, u i * v i) S) (k + 1 + 2 * t.card) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa using h.push (p := (0 : MvPolynomial V R)) (Or.inr (Or.inl ⟨0, by simp⟩))
  | @insert i t hi ih =>
    let z := ∑ j ∈ t, u j * v j
    have hz : Good (insert z S) (k + 1 + 2 * t.card) :=
      ih (fun j hj => hu j (by simp [hj])) (fun j hj => hv j (by simp [hj]))
    have hprod := hz.push (p := u i * v i) (Or.inr (Or.inr (Or.inr
      ⟨u i, Or.inr (hu i (by simp)), v i, Or.inr (hv i (by simp)), rfl⟩)))
    have hsum := hprod.push (p := u i * v i + z) (Or.inr (Or.inr (Or.inl
      ⟨u i * v i, Or.inl rfl, z, Or.inr (Or.inl rfl), rfl⟩)))
    have H : Good (insert (u i * v i + z) S) (k + 1 + 2 * t.card + 1 + 1) := by
      apply hsum.cut
      rintro q (eq | hq)
      · exact Or.inl eq
      · exact Or.inr (Or.inr (Or.inr hq))
    simpa [z, hi, Nat.mul_add, Nat.add_assoc] using H

theorem computes_coeff {W : Type}
    (φ : MvPolynomial W R →+* Polynomial (MvPolynomial V R))
    (hx : ∀ (w : W) (j : ℕ), Gate ∅ ((φ (X w)).coeff j))
    (hc : ∀ (a : R) (j : ℕ), Gate ∅ ((φ (C a)).coeff j))
    {f : MvPolynomial W R} {s : ℕ} (hf : Computes f s) (r : ℕ) :
    Computes ((φ f).coeff r) (s * ((r + 1) * (1 + 2 * (r + 1)))) := by
  classical
  obtain ⟨l, hl, out, hout, eout⟩ := hf
  let B (k : ℕ) : Set (MvPolynomial V R) :=
    {q | ∃ i < k, ∃ j ≤ r, (φ (l i)).coeff j = q}
  let d := 1 + 2 * (r + 1)
  let b := (r + 1) * d
  have all : ∀ k ≤ s, Good (B k) (k * b) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.zero_mul]
      apply (good_empty (R := R) (V := V)).cut
      rintro q ⟨i, hi, _⟩
      omega
    | succ k ih =>
      intro hk
      have h := ih (by omega)
      let p (j : ℕ) := (φ (l k)).coeff j
      have step (j : ℕ) (hj : j < r + 1) {T : Set (MvPolynomial V R)} {t : ℕ}
          (ht : B k ⊆ T) (hT : Good T t) : Good (insert (p j) T) (t + d) := by
        have one (g : Gate T (p j)) : Good (insert (p j) T) (t + d) :=
          (hT.push g).pad (by dsimp [d]; omega)
        have prev (i u : ℕ) (hi : i < k) (hu : u ≤ r) : (φ (l i)).coeff u ∈ T :=
          ht ⟨i, hi, u, hu, rfl⟩
        rcases hl k (by omega) with ⟨w, hw⟩ | ⟨a, ha⟩ |
          ⟨i, hi, i', hi', he⟩ | ⟨i, hi, i', hi', he⟩
        · apply one
          simpa only [p, hw] using (hx w j).mono (Set.empty_subset T)
        · apply one
          simpa only [p, ha] using (hc a j).mono (Set.empty_subset T)
        · apply one
          exact Or.inr (Or.inr (Or.inl ⟨_, prev i j hi (by omega),
            _, prev i' j hi' (by omega), by simp [p, he]⟩))
        · have hab (a : ℕ × ℕ) (ha : a ∈ Finset.antidiagonal j) : a.1 + a.2 = j := by
            simpa using ha
          have hd := hT.dot (Finset.antidiagonal j)
            (fun a => (φ (l i)).coeff a.1) (fun a => (φ (l i')).coeff a.2)
            (fun a ha => prev i a.1 hi (by have := hab a ha; omega))
            (fun a ha => prev i' a.2 hi' (by have := hab a ha; omega))
          dsimp only [p]
          rw [he, map_mul, Polynomial.coeff_mul]
          apply hd.pad
          have hcard : (Finset.antidiagonal j).card = j + 1 := by simp
          dsimp [d]
          omega
      have h' := h.batch p (r + 1) d step
      rw [Nat.succ_mul]
      apply h'.cut
      rintro q ⟨i, hi, j, hj, eq⟩
      by_cases hik : i = k
      · subst i
        exact Or.inr ⟨j, by omega, eq⟩
      · exact Or.inl ⟨i, by omega, j, hj, eq⟩
  apply (all s le_rfl).computes
  exact ⟨out, hout, r, le_rfl, by rw [eout]⟩

noncomputable def splitT (R V : Type) [CommSemiring R] :
    MvPolynomial (V ⊕ Unit) R →+* Polynomial (MvPolynomial V R) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (MvPolynomial.C : R →+* MvPolynomial V R))
    (Sum.elim (fun v => Polynomial.C (X v)) (fun _ => Polynomial.X))

theorem computes_diagonal_coeff {H : MvPolynomial (V ⊕ Unit) R} {s : ℕ}
    (hH : Computes H s) (r : ℕ) :
    Computes (((splitT R V) H).coeff r) (s * ((r + 1) * (1 + 2 * (r + 1)))) := by
  apply computes_coeff (splitT R V) ?_ ?_ hH r
  · rintro (v | u) j
    · by_cases hj : j = 0
      · subst j
        exact Or.inl ⟨v, by simp [splitT]⟩
      · exact Or.inr (Or.inl ⟨0, by simp [splitT, Polynomial.coeff_C, hj, Ne.symm hj]⟩)
    · by_cases hj : j = 1
      · subst j
        exact Or.inr (Or.inl ⟨1, by simp [splitT]⟩)
      · exact Or.inr (Or.inl ⟨0, by simp [splitT, Polynomial.coeff_X, hj, Ne.symm hj]⟩)
  · intro a j
    by_cases hj : j = 0
    · subst j
      exact Or.inr (Or.inl ⟨a, by simp [splitT]⟩)
    · exact Or.inr (Or.inl ⟨0, by simp [splitT, Polynomial.coeff_C, hj, Ne.symm hj]⟩)

end DiagonalCircuit



end Problem
