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

-- This block uses only l00–l08. For a build that also retains l09–l11,
-- the following compatibility alias belongs immediately before l09:
-- noncomputable abbrev coeff {V R : Type} [CommSemiring R]
--     (d : V →₀ ℕ) (p : MvPolynomial V R) : R := p.coeff d

namespace WitnessJet

section
variable {R V : Type} [CommSemiring R]
local notation "A" => MvPolynomial V R

private def seen (l : ℕ → A) (n : ℕ) : Set A :=
  {q | ∃ i < n, l i = q}

private def step (S : Set A) (q : A) : Prop :=
  (∃ v : V, q = X v) ∨ (∃ a : R, q = C a) ∨
  (∃ u ∈ S, ∃ v ∈ S, q = u + v) ∨ (∃ u ∈ S, ∃ v ∈ S, q = u * v)

private def covered (n : ℕ) (S : Set A) : Prop :=
  ∃ l : ℕ → A, (∀ i, step (seen l i) (l i)) ∧ S ⊆ seen l n

private theorem seen_mono (l : ℕ → A) {n m : ℕ} (h : n ≤ m) :
    seen l n ⊆ seen l m := by
  rintro q ⟨i, hi, he⟩
  exact ⟨i, hi.trans_le h, he⟩

private theorem step_mono {S T : Set A} (h : S ⊆ T) {q : A} :
    step S q → step T q := by
  rintro (hv | hc | ⟨u, hu, v, hv, he⟩ | ⟨u, hu, v, hv, he⟩)
  · exact Or.inl hv
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr (Or.inl ⟨u, h hu, v, h hv, he⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨u, h hu, v, h hv, he⟩))

private theorem weaken {n m : ℕ} {S T : Set A} (h : covered n S)
    (hn : n ≤ m) (hT : T ⊆ S) : covered m T := by
  obtain ⟨l, hl, hs⟩ := h
  exact ⟨l, hl, fun _ hx => seen_mono l hn (hs (hT hx))⟩

private theorem push {n : ℕ} {S : Set A} {p : A} (h : covered n S)
    (hp : step S p) : covered (n + 1) (insert p S) := by
  obtain ⟨l, hl, hs⟩ := h
  let L (i : ℕ) := if i < n then l i else if i = n then p else 0
  have old {t : ℕ} (ht : t ≤ n) : seen l t ⊆ seen L t := by
    rintro q ⟨i, hi, he⟩
    exact ⟨i, hi, by simpa [L, hi.trans_le ht] using he⟩
  have keep : S ⊆ seen L n := fun _ hx => old le_rfl (hs hx)
  refine ⟨L, ?_, ?_⟩
  · intro i
    rcases lt_trichotomy i n with hi | hi | hi
    · have he : L i = l i := by simp [L, hi]
      rw [he]
      exact step_mono (old hi.le) (hl i)
    · subst i
      have he : L n = p := by simp [L]
      rw [he]
      exact step_mono keep hp
    · exact Or.inr (Or.inl ⟨0, by simp [L, hi.not_gt, hi.ne']⟩)
  · rintro q (rfl | hq)
    · exact ⟨n, by omega, by simp [L]⟩
    · exact seen_mono L (Nat.le_succ n) (keep hq)

private theorem extract {n : ℕ} {S : Set A} {q : A} (h : covered n S)
    (hq : q ∈ S) : Computes q n := by
  obtain ⟨l, hl, hs⟩ := h
  refine ⟨l, ?_, hs hq⟩
  intro k _
  rcases hl k with hv | hc |
    ⟨u, ⟨i, hi, hu⟩, v, ⟨j, hj, hv⟩, he⟩ |
    ⟨u, ⟨i, hi, hu⟩, v, ⟨j, hj, hv⟩, he⟩
  · exact Or.inl hv
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simpa only [hu, hv] using he⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simpa only [hu, hv] using he⟩))

private theorem products {ι : Type} {n : ℕ} {S : Set A} (h : covered n S)
    (K : Finset ι) (u v : ι → A) (hK : ∀ i ∈ K, u i ∈ S ∧ v i ∈ S) :
    covered (n + 2 * K.card + 1) (insert (∑ i ∈ K, u i * v i) S) := by
  classical
  induction K using Finset.induction_on with
  | empty =>
    have hz : step S (0 : A) := Or.inr (Or.inl ⟨0, by simp⟩)
    simpa using push h hz
  | @insert i K hi ih =>
    let z := ∑ j ∈ K, u j * v j
    have pre : covered (n + 2 * K.card + 1) (insert z S) :=
      ih (fun j hj => hK j (Finset.mem_insert_of_mem hj))
    obtain ⟨hu, hv⟩ := hK i (Finset.mem_insert_self _ _)
    have mulGate : step (insert z S) (u i * v i) :=
      Or.inr (Or.inr (Or.inr ⟨u i, Or.inr hu, v i, Or.inr hv, rfl⟩))
    have addGate : step (insert (u i * v i) (insert z S)) (u i * v i + z) :=
      Or.inr (Or.inr (Or.inl
        ⟨u i * v i, Or.inl rfl, z, Or.inr (Or.inl rfl), rfl⟩))
    apply weaken (push (push pre mulGate) addGate)
    · simp [hi] <;> omega
    · rw [Finset.sum_insert hi]
      rintro q (he | hq)
      · exact Or.inl he
      · exact Or.inr (Or.inr (Or.inr hq))

private theorem fill {n w : ℕ} {S : Set A} (h : covered n S) (f : ℕ → A)
    (t : ℕ) (hf : ∀ i < t, ∀ (b : ℕ) (T : Set A), S ⊆ T → covered b T →
      covered (b + w) (insert (f i) T)) :
    covered (n + t * w) (S ∪ {q | ∃ i < t, q = f i}) := by
  induction t with
  | zero =>
    apply weaken h (by simp)
    rintro q (hq | ⟨i, hi, _⟩)
    · exact hq
    · omega
  | succ t ih =>
    let T : Set A := S ∪ {q | ∃ i < t, q = f i}
    have pre : covered (n + t * w) T := ih (fun i hi => hf i (by omega))
    have post := hf t (by omega) _ T (fun _ hx => Or.inl hx) pre
    apply weaken post
    · simp [Nat.succ_mul, Nat.add_assoc]
    · rintro q (hq | ⟨i, hi, rfl⟩)
      · exact Or.inr (Or.inl hq)
      · by_cases he : i = t
        · exact Or.inl (congrArg f he)
        · exact Or.inr (Or.inr ⟨i, by omega, rfl⟩)

noncomputable def diag {W : Type} :
    MvPolynomial (V ⊕ W) R →ₐ[R] Polynomial A :=
  aeval (Sum.elim (fun v : V => Polynomial.C (X v : A))
    (fun _ : W => Polynomial.X))

theorem diagonalCoeff {W : Type} {p : MvPolynomial (V ⊕ W) R} {s : ℕ}
    (hp : Computes p s) (d : ℕ) :
    Computes ((diag p).coeff d) (s * ((d + 1) * (2 * (d + 1) + 1))) := by
  classical
  obtain ⟨l, hl, k, hk, hout⟩ := hp
  let c (i j : ℕ) := (diag (l i)).coeff j
  let S (t : ℕ) : Set A := {q | ∃ i < t, ∃ j ≤ d, q = c i j}
  let w := 2 * (d + 1) + 1
  have sim (t : ℕ) : t ≤ s → covered (t * ((d + 1) * w)) (S t) := by
    induction t with
    | zero =>
      intro _
      refine ⟨fun _ => 0, fun _ => Or.inr (Or.inl ⟨0, by simp⟩), ?_⟩
      rintro q ⟨i, hi, _⟩
      omega
    | succ t ih =>
      intro hts
      have ht : t < s := by omega
      have bt := ih ht.le
      have cells (m : ℕ) (hm : m < d + 1) (b : ℕ) (T : Set A)
          (hS : S t ⊆ T) (H : covered b T) :
          covered (b + w) (insert (c t m) T) := by
        have wire {i j : ℕ} (hi : i < t) (hj : j ≤ d) : c i j ∈ T :=
          hS ⟨i, hi, j, hj, rfl⟩
        have single (hh : step T (c t m)) : covered (b + w) (insert (c t m) T) :=
          weaken (push H hh) (by dsimp [w]; omega) (fun _ hx => hx)
        rcases hl t ht with ⟨v, he⟩ | ⟨a, he⟩ |
          ⟨i, hi, j, hj, he⟩ | ⟨i, hi, j, hj, he⟩
        · apply single
          cases v with
          | inl v =>
            by_cases hz : m = 0
            · subst m
              exact Or.inl ⟨v, by simp [c, diag, he]⟩
            · exact Or.inr (Or.inl ⟨0, by simp [c, diag, he, Polynomial.coeff_C, hz]⟩)
          | inr v =>
            by_cases ho : m = 1
            · subst m
              exact Or.inr (Or.inl ⟨1, by simp [c, diag, he]⟩)
            · exact Or.inr (Or.inl ⟨0, by
                simp [c, diag, he, Polynomial.coeff_X, Ne.symm ho]⟩)
        · apply single
          have ha : diag (C a : MvPolynomial (V ⊕ W) R) = Polynomial.C (C a : A) := by
            simp only [diag, aeval_C] <;> rfl
          by_cases hz : m = 0
          · subst m
            exact Or.inr (Or.inl ⟨a, by simp [c, he, ha]⟩)
          · exact Or.inr (Or.inl ⟨0, by simp [c, he, ha, Polynomial.coeff_C, hz]⟩)
        · exact single (Or.inr (Or.inr (Or.inl
            ⟨c i m, wire hi (by omega), c j m, wire hj (by omega),
              by simp [c, he]⟩)))
        · obtain ⟨K, heq, hc, hmem⟩ : ∃ K : Finset (ℕ × ℕ),
              c t m = (∑ x ∈ K, c i x.1 * c j x.2) ∧
              K.card = m + 1 ∧ ∀ x ∈ K, x.1 + x.2 = m := by
            simp only [c, he, map_mul, Polynomial.coeff_mul]
            refine ⟨_, rfl, ?_, ?_⟩
            · simp
            · intro x hx
              simpa using hx
          have hK (x : ℕ × ℕ) (hx : x ∈ K) : c i x.1 ∈ T ∧ c j x.2 ∈ T := by
            have := hmem x hx
            exact ⟨wire hi (by omega), wire hj (by omega)⟩
          have conv := products H K (fun x => c i x.1) (fun x => c j x.2) hK
          rw [heq]
          exact weaken conv (by dsimp only [w]; omega) (fun _ hx => hx)
      have post := fill bt (c t) (d + 1) cells
      apply weaken post
      · simp [Nat.succ_mul]
      · rintro q ⟨i, hi, j, hj, he⟩
        by_cases hit : i = t
        · subst i
          exact Or.inr ⟨j, by omega, he⟩
        · exact Or.inl ⟨i, by omega, j, hj, he⟩
  have hm : c k d ∈ S s := ⟨k, hk, d, le_rfl, rfl⟩
  simpa only [c, hout, w] using extract (sim s le_rfl) hm

end

theorem monomialMoment {V : Type} [Fintype V] {r : ℕ}
    (d : (V ⊕ Fin r) →₀ ℕ) (a : ZMod 2) (hd : ∀ i, d (.inr i) ≤ 1) :
    (∑ e : Fin r → Bool, plugBits e (monomial d a)) =
      (diag (monomial d a)).coeff r := by
  classical
  let z : MvPolynomial V (ZMod 2) := C a * ∏ v : V, X v ^ d (.inl v)
  have full {B : Type} [CommMonoid B] (f : V ⊕ Fin r → B) :
      d.prod (fun v k => f v ^ k) = ∏ v, f v ^ d v := by
    change (∏ v ∈ d.support, f v ^ d v) = _
    apply Finset.prod_subset (Finset.subset_univ _)
    intro v _ hv
    have hz : d v = 0 := by
      by_contra h
      exact hv (Finsupp.mem_support_iff.mpr h)
    simp [hz]
  have ht : plugBits (fun _ : Fin r => true) (monomial d a) = z := by
    rw [plugBits, aeval_monomial, full, Fintype.prod_sum_type]
    simp [z]
  let U (v : V) : Polynomial (MvPolynomial V (ZMod 2)) :=
    Polynomial.C (X v : MvPolynomial V (ZMod 2)) ^ d (.inl v)
  let Y (i : Fin r) : Polynomial (MvPolynomial V (ZMod 2)) :=
    Polynomial.X ^ d (.inr i)
  have powers (K : Finset (Fin r)) :
      (∏ i ∈ K, Y i) = Polynomial.X ^ (∑ i ∈ K, d (.inr i)) := by
    induction K using Finset.induction_on with
    | empty => simp
    | @insert i K hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, pow_add]
  have he : diag (monomial d a) =
      Polynomial.C z * Polynomial.X ^ (∑ i : Fin r, d (.inr i)) := by
    rw [diag, aeval_monomial, full, Fintype.prod_sum_type]
    change Polynomial.C (C a) * ((∏ v, U v) * (∏ i, Y i)) = _
    rw [powers]
    simp only [U, z, map_mul, map_prod, map_pow, mul_assoc]
  rw [sum_plugBits_monomial, ht, he, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hall : ∀ i, d (.inr i) ≠ 0
  · have hone (i : Fin r) : d (.inr i) = 1 := by
      have := hd i
      have := hall i
      omega
    simp [hone]
  · obtain ⟨i, hi⟩ : ∃ i, d (.inr i) = 0 := by simpa using hall
    have hlt : (∑ j : Fin r, d (.inr j)) < ∑ _j : Fin r, (1 : ℕ) :=
      Finset.sum_lt_sum (fun j _ => hd j) ⟨i, Finset.mem_univ i, by simp [hi]⟩
    have hne : (∑ j : Fin r, d (.inr j)) < r := by simpa using hlt
    simp [hall, hne.ne']

end WitnessJet

theorem computes_boolSum_multilinear_zmodTwo {V : Type} [Fintype V] {r s : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) (ZMod 2)) (hs : Computes p s)
    (hm : ∀ d ∈ p.support, ∀ i : Fin r, d (.inr i) ≤ 1) :
    Computes (∑ e : Fin r → Bool, plugBits e p)
      (s * ((r + 1) * (2 * (r + 1) + 1))) := by
  classical
  have sumcoeff {I : Type} (K : Finset I) (f : I → Polynomial (MvPolynomial V (ZMod 2))) :
      (∑ i ∈ K, f i).coeff r = ∑ i ∈ K, (f i).coeff r := by
    induction K using Finset.induction_on with
    | empty => simp
    | @insert i K hi ih => simp [hi, ih]
  have he : (∑ e : Fin r → Bool, plugBits e p) = (WitnessJet.diag p).coeff r := by
    calc
      _ = ∑ e : Fin r → Bool, ∑ d ∈ p.support, plugBits e (monomial d (p.coeff d)) := by
        apply Finset.sum_congr rfl
        intro e _
        rw [← map_sum]
        exact congrArg (plugBits e) p.as_sum
      _ = ∑ d ∈ p.support, ∑ e : Fin r → Bool, plugBits e (monomial d (p.coeff d)) :=
        Finset.sum_comm
      _ = ∑ d ∈ p.support, (WitnessJet.diag (monomial d (p.coeff d))).coeff r :=
        Finset.sum_congr rfl fun d hd => WitnessJet.monomialMoment d _ (hm d hd)
      _ = (WitnessJet.diag p).coeff r := by
        simpa only [map_sum, sumcoeff] using
          (congrArg (fun q : MvPolynomial (V ⊕ Fin r) (ZMod 2) =>
            (WitnessJet.diag q).coeff r) p.as_sum).symm
  rw [he]
  exact WitnessJet.diagonalCoeff hs r

namespace WitnessJet

private theorem sumDegreeBound {V I : Type} (K : Finset I)
    (q : I → MvPolynomial V (ZMod 2)) {D : ℕ}
    (h : ∀ i ∈ K, (q i).totalDegree ≤ D) : (∑ i ∈ K, q i).totalDegree ≤ D := by
  classical
  induction K using Finset.induction_on with
  | empty => simp
  | @insert i K hi ih =>
    rw [Finset.sum_insert hi]
    apply (MvPolynomial.totalDegree_add _ _).trans
    exact max_le (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem degree_boolSum {V : Type} {r : ℕ} (p : MvPolynomial (V ⊕ Fin r) (ZMod 2)) :
    (∑ e : Fin r → Bool, plugBits e p).totalDegree ≤ p.totalDegree := by
  classical
  apply sumDegreeBound
  intro e _
  let val : V ⊕ Fin r → MvPolynomial V (ZMod 2) :=
    Sum.elim X fun i => if e i then 1 else 0
  have hval (x : V ⊕ Fin r) : (val x).totalDegree ≤ 1 := by
    cases x with
    | inl v => simp [val]
    | inr i => cases h : e i <;> simp [val, h]
  have hpow (x : V ⊕ Fin r) (k : ℕ) : (val x ^ k).totalDegree ≤ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ih (hval x))
  have ep : plugBits e p = ∑ d ∈ p.support, plugBits e (monomial d (p.coeff d)) := by
    rw [← map_sum]
    exact congrArg (plugBits e) p.as_sum
  rw [ep]
  apply sumDegreeBound
  intro d hd
  have prodDeg (K : Finset (V ⊕ Fin r)) :
      (∏ x ∈ K, val x ^ d x).totalDegree ≤ ∑ x ∈ K, d x := by
    induction K using Finset.induction_on with
    | empty => simp
    | @insert x K hx ih =>
      rw [Finset.prod_insert hx, Finset.sum_insert hx]
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hpow x _) ih)
  apply le_trans _ (le_totalDegree hd)
  rw [plugBits, aeval_monomial]
  change ((C (p.coeff d)) * (∏ x ∈ d.support, val x ^ d x)).totalDegree ≤ _
  apply (MvPolynomial.totalDegree_mul _ _).trans
  simpa [Finsupp.sum] using prodDeg d.support

private theorem pad {V F : Type} [CommSemiring F] {p : MvPolynomial V F}
    {s t : ℕ} (h : Computes p s) (hst : s ≤ t) : Computes p t := by
  obtain ⟨l, hl, o, ho, hout⟩ := h
  let L (i : ℕ) := if i < s then l i else 0
  refine ⟨L, ?_, o, ho.trans_le hst, by simpa [L, ho] using hout⟩
  intro k _
  by_cases hk : k < s
  · rcases hl k hk with ⟨v, hv⟩ | ⟨a, ha⟩ |
      ⟨i, hi, j, hj, he⟩ | ⟨i, hi, j, hj, he⟩
    · exact Or.inl ⟨v, by simpa [L, hk] using hv⟩
    · exact Or.inr (Or.inl ⟨a, by simpa [L, hk] using ha⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by
        simpa [L, hk, hi.trans hk, hj.trans hk] using he⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by
        simpa [L, hk, hi.trans hk, hj.trans hk] using he⟩))
  · exact Or.inr (Or.inl ⟨0, by simp [L, hk]⟩)

private theorem cubicEnvelope (a : ℕ) : ∃ b : ℕ, ∀ n : ℕ,
    let B := n ^ a + a
    B * ((B + 1) * (2 * (B + 1) + 1)) ≤ n ^ b + b := by
  let G (u : ℕ) := (u + a) * ((u + a + 1) * (2 * (u + a + 1) + 1))
  let c := 3 * (a + 2) ^ 3
  have est (u : ℕ) (hu : 1 ≤ u) : G u ≤ c * u ^ 3 := by
    have h : u + a + 1 ≤ (a + 2) * u := by
      have hh := Nat.mul_le_mul_left (a + 1) hu
      nlinarith
    calc
      G u ≤ ((a + 2) * u) * (((a + 2) * u) * (3 * ((a + 2) * u))) :=
        Nat.mul_le_mul (by omega : u + a ≤ (a + 2) * u)
          (Nat.mul_le_mul h (by omega))
      _ = _ := by dsimp only [c]; ring
  refine ⟨a * 3 + c, ?_⟩
  intro n
  change G (n ^ a) ≤ n ^ (a * 3 + c) + (a * 3 + c)
  by_cases hn : n ≤ 1
  · have hp : n ^ a ≤ 1 := by simpa using Nat.pow_le_pow_left hn a
    have hsmall : G (n ^ a) ≤ G 1 := by
      dsimp only [G]
      exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
    have hc : G 1 ≤ c := by simpa using est 1 (by decide)
    exact (hsmall.trans hc).trans (by omega)
  · have hpos : 0 < n := by omega
    have grow (k : ℕ) : k ≤ n ^ k := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ]
        have h := Nat.mul_le_mul_left (n ^ k) (show 2 ≤ n by omega)
        have hp := pow_pos hpos k
        omega
    calc
      G (n ^ a) ≤ c * (n ^ a) ^ 3 := est _ (pow_pos hpos _)
      _ ≤ n ^ c * (n ^ a) ^ 3 := Nat.mul_le_mul_right _ (grow c)
      _ = (n ^ a) ^ 3 * n ^ c := Nat.mul_comm _ _
      _ = n ^ (a * 3) * n ^ c :=
        congrArg (fun u : ℕ => u * n ^ c) (pow_mul n a 3).symm
      _ = n ^ (a * 3 + c) := (pow_add n (a * 3) c).symm
      _ ≤ _ := by omega

theorem vp_iff_multilinearWitness (f : Family (ZMod 2)) :
    f ∈ VP (ZMod 2) ↔
      ∃ (r : ℕ → ℕ) (g : ∀ n, MvPolynomial (f.vars n ⊕ Fin (r n)) (ZMod 2)),
        ({ vars := fun n => f.vars n ⊕ Fin (r n), poly := g } : Family (ZMod 2)) ∈ VP (ZMod 2) ∧
        (∀ n, f.poly n = ∑ e : Fin (r n) → Bool, plugBits e (g n)) ∧
        ∀ n, ∀ d ∈ (g n).support, ∀ i : Fin (r n), d (.inr i) ≤ 1 := by
  classical
  constructor
  · intro hf
    obtain ⟨g, hg, he⟩ := (vp_iff_zero_witness f).mp hf
    exact ⟨fun _ => 0, g, hg, he, fun _ _ _ i => Fin.elim0 i⟩
  · rintro ⟨r, g, ⟨a, ha⟩, he, hm⟩
    obtain ⟨b, hb⟩ := cubicEnvelope a
    refine ⟨b, fun n => ?_⟩
    let B := n ^ a + a
    obtain ⟨hc, hd, hs⟩ := ha n
    change Fintype.card (f.vars n ⊕ Fin (r n)) ≤ B at hc
    simp only [Fintype.card_sum, Fintype.card_fin] at hc
    change (g n).totalDegree ≤ B at hd
    change Computes (g n) B at hs
    have hr : r n ≤ B := by omega
    have HB : B * ((B + 1) * (2 * (B + 1) + 1)) ≤ n ^ b + b := hb n
    have hfac : 1 ≤ (B + 1) * (2 * (B + 1) + 1) :=
      Nat.mul_le_mul (by omega : 1 ≤ B + 1) (by omega : 1 ≤ 2 * (B + 1) + 1)
    have hb' : B ≤ n ^ b + b := by
      apply le_trans _ HB
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left B hfac
    refine ⟨(show Fintype.card (f.vars n) ≤ B by omega).trans hb', ?_, ?_⟩
    · rw [he n]
      exact (degree_boolSum (g n)).trans (hd.trans hb')
    · rw [he n]
      apply pad (computes_boolSum_multilinear_zmodTwo (g n) hs (hm n))
      calc
        _ ≤ B * ((B + 1) * (2 * (B + 1) + 1)) :=
          Nat.mul_le_mul_left B (Nat.mul_le_mul (by omega) (by omega))
        _ ≤ _ := HB

theorem notP_of_multilinear_replacement
    (hrep : ∀ (f : Family (ZMod 2)) (r : ℕ → ℕ)
        (g : ∀ n, MvPolynomial (f.vars n ⊕ Fin (r n)) (ZMod 2)),
      ({ vars := fun n => f.vars n ⊕ Fin (r n), poly := g } : Family (ZMod 2)) ∈ VP (ZMod 2) →
      ∃ q : ∀ n, MvPolynomial (f.vars n ⊕ Fin (r n)) (ZMod 2),
        ({ vars := fun n => f.vars n ⊕ Fin (r n), poly := q } : Family (ZMod 2)) ∈ VP (ZMod 2) ∧
        (∀ n (e : Fin (r n) → Bool), plugBits e (q n) = plugBits e (g n)) ∧
        ∀ n, ∀ d ∈ (q n).support, ∀ i : Fin (r n), d (.inr i) ≤ 1) :
    ¬ P := by
  apply notP_iff_field_eq.mpr
  refine ⟨ZMod 2, inferInstance, Set.Subset.antisymm (vp_subset_vnp _) ?_⟩
  rintro f ⟨r, g, hg, he⟩
  obtain ⟨q, hq, hv, hm⟩ := hrep f r g hg
  refine (vp_iff_multilinearWitness f).mpr ⟨r, q, hq, ?_, hm⟩
  intro n
  exact (he n).trans (Finset.sum_congr rfl fun e _ => (hv n e).symm)

end WitnessJet



end Problem
