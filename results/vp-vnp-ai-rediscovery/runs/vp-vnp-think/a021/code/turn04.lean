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

namespace PathTransfer

variable {R V : Type} [CommSemiring R]

def pathWeight {Q : Type} (A : ℕ → Q → Q → MvPolynomial V R) :
    (n : ℕ) → Q → (Fin n → Q) → MvPolynomial V R
  | 0, _, _ => 1
  | n + 1, i, e => A n i (e 0) * pathWeight A n (e 0) (fun j => e j.succ)

private def splitPath (Q : Type) (n : ℕ) :
    (Fin (n + 1) → Q) ≃ Q × (Fin n → Q) where
  toFun e := (e 0, fun j => e j.succ)
  invFun z := Fin.cons z.1 z.2
  left_inv e := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp
  right_inv := by
    rintro ⟨q, e⟩
    apply Prod.ext
    · simp
    · funext j
      simp

private theorem sum_path_succ {Q : Type} [Fintype Q]
    (A : ℕ → Q → Q → MvPolynomial V R) (n : ℕ) (i : Q) :
    (∑ e : Fin (n + 1) → Q, pathWeight A (n + 1) i e) =
      ∑ j : Q, A n i j * ∑ e : Fin n → Q, pathWeight A n j e := by
  classical
  let G := fun z : Q × (Fin n → Q) => A n i z.1 * pathWeight A n z.1 z.2
  calc
    _ = ∑ z : Q × (Fin n → Q), G z := (splitPath Q n).sum_comp G
    _ = _ := by simp only [Fintype.sum_prod_type, G, Finset.mul_sum]

private def seen (l : ℕ → MvPolynomial V R) (k : ℕ) : Set (MvPolynomial V R) :=
  {p | ∃ i < k, l i = p}

private def Gate (S : Set (MvPolynomial V R)) (p : MvPolynomial V R) : Prop :=
  (∃ v : V, p = X v) ∨ (∃ c : R, p = C c) ∨
    (∃ a ∈ S, ∃ b ∈ S, p = a + b) ∨ (∃ a ∈ S, ∃ b ∈ S, p = a * b)

private theorem gateMono {S T : Set (MvPolynomial V R)} (h : S ⊆ T)
    {p : MvPolynomial V R} : Gate S p → Gate T p := by
  rintro (hx | hc | ⟨a, ha, b, hb, he⟩ | ⟨a, ha, b, hb, he⟩)
  · exact Or.inl hx
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr (Or.inl ⟨a, h ha, b, h hb, he⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a, h ha, b, h hb, he⟩))

private structure Tape (R V : Type) [CommSemiring R] where
  len : ℕ
  line : ℕ → MvPolynomial V R
  ok : ∀ k < len, Gate (seen line k) (line k)

private def Tape.vals (t : Tape R V) := seen t.line t.len

private theorem finish (t : Tape R V) {p : MvPolynomial V R} (h : p ∈ t.vals) :
    Computes p t.len := by
  refine ⟨t.line, ?_, h⟩
  intro k hk
  rcases t.ok k hk with hx | hc | ⟨a, ⟨i, hi, rfl⟩, b, ⟨j, hj, rfl⟩, he⟩ |
    ⟨a, ⟨i, hi, rfl⟩, b, ⟨j, hj, rfl⟩, he⟩
  · exact Or.inl hx
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, he⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, he⟩))

private theorem appendBlock (t : Tape R V) (l : ℕ → MvPolynomial V R) (m : ℕ)
    (hl : ∀ k < m, Gate (t.vals ∪ seen l k) (l k)) :
    ∃ u : Tape R V, u.len = t.len + m ∧ t.vals ⊆ u.vals ∧ seen l m ⊆ u.vals := by
  let f := fun i => if i < t.len then t.line i else l (i - t.len)
  have left (i : ℕ) (hi : i < t.len) : f i = t.line i := by simp [f, hi]
  have right (i : ℕ) : f (t.len + i) = l i := by
    simp [f, show ¬ t.len + i < t.len by omega]
  have old {k : ℕ} (hk : k ≤ t.len) : seen t.line k ⊆ seen f k := by
    rintro x ⟨i, hi, hx⟩
    exact ⟨i, hi, (left i (lt_of_lt_of_le hi hk)).trans hx⟩
  have both (k : ℕ) : t.vals ∪ seen l k ⊆ seen f (t.len + k) := by
    rintro x (⟨i, hi, hx⟩ | ⟨i, hi, hx⟩)
    · exact ⟨i, by omega, (left i hi).trans hx⟩
    · exact ⟨t.len + i, by omega, (right i).trans hx⟩
  let u : Tape R V :=
    { len := t.len + m
      line := f
      ok := by
        intro k hk
        by_cases h : k < t.len
        · rw [left k h]
          exact gateMono (old h.le) (t.ok k h)
        · have he : t.len + (k - t.len) = k := by omega
          have hh := gateMono (both (k - t.len)) (hl (k - t.len) (by omega))
          rw [← right (k - t.len), he] at hh
          exact hh }
  exact ⟨u, rfl, fun _ hx => both m (Or.inl hx), fun _ hx => both m (Or.inr hx)⟩

private def New (t : Tape R V) (cost : ℕ) (p : MvPolynomial V R) : Prop :=
  ∃ u : Tape R V, u.len = t.len + cost ∧ t.vals ⊆ u.vals ∧ p ∈ u.vals

private theorem snoc (t : Tape R V) {p : MvPolynomial V R} (h : Gate t.vals p) :
    New t 1 p := by
  have hs (k : ℕ) (_ : k < 1) : Gate (t.vals ∪ seen (fun _ => p) k) p :=
    gateMono (fun _ hx => Or.inl hx) h
  obtain ⟨u, hu, htu, hpu⟩ := appendBlock t (fun _ => p) 1 hs
  exact ⟨u, hu, htu, hpu ⟨0, by decide, rfl⟩⟩

private theorem loadRun (t : Tape R V) {p : MvPolynomial V R} {s : ℕ}
    (h : Computes p s) : New t s p := by
  obtain ⟨l, hl, o, ho, hout⟩ := h
  have hs (k : ℕ) (hk : k < s) : Gate (t.vals ∪ seen l k) (l k) := by
    rcases hl k hk with hx | hc | ⟨i, hi, j, hj, he⟩ | ⟨i, hi, j, hj, he⟩
    · exact Or.inl hx
    · exact Or.inr (Or.inl hc)
    · exact Or.inr (Or.inr (Or.inl
        ⟨l i, Or.inr ⟨i, hi, rfl⟩, l j, Or.inr ⟨j, hj, rfl⟩, he⟩))
    · exact Or.inr (Or.inr (Or.inr
        ⟨l i, Or.inr ⟨i, hi, rfl⟩, l j, Or.inr ⟨j, hj, rfl⟩, he⟩))
  obtain ⟨u, hu, htu, hlu⟩ := appendBlock t l s hs
  exact ⟨u, hu, htu, hlu ⟨o, ho, hout⟩⟩

private theorem plus (t : Tape R V) {a b : MvPolynomial V R}
    (ha : a ∈ t.vals) (hb : b ∈ t.vals) : New t 1 (a + b) :=
  snoc t (Or.inr (Or.inr (Or.inl ⟨a, ha, b, hb, rfl⟩)))

private theorem times (t : Tape R V) {a b : MvPolynomial V R}
    (ha : a ∈ t.vals) (hb : b ∈ t.vals) : New t 1 (a * b) :=
  snoc t (Or.inr (Or.inr (Or.inr ⟨a, ha, b, hb, rfl⟩)))

private theorem accumulate {I : Type} (t : Tape R V) (T : Finset I)
    (f : I → MvPolynomial V R) (c : ℕ)
    (put : ∀ i (v : Tape R V), t.vals ⊆ v.vals → New v c (f i)) :
    New t (1 + T.card * (c + 1)) (∑ i ∈ T, f i) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    have h : Gate t.vals (0 : MvPolynomial V R) := Or.inr (Or.inl ⟨0, by simp⟩)
    simpa using snoc t h
  | @insert a T ha ih =>
    obtain ⟨u, hu, htu, hsum⟩ := ih
    obtain ⟨v, hv, huv, hval⟩ := put a u htu
    obtain ⟨z, hz, hvz, htotal⟩ := plus v hval (huv hsum)
    refine ⟨z, ?_, fun _ hx => hvz (huv (htu hx)), ?_⟩
    · simp [hz, hv, hu, ha] <;> ring
    · simpa [ha] using htotal

private theorem tabulate {I : Type} (t : Tape R V) (T : Finset I)
    (f : I → MvPolynomial V R) (c : ℕ)
    (put : ∀ i (v : Tape R V), t.vals ⊆ v.vals → New v c (f i)) :
    ∃ u : Tape R V, u.len = t.len + T.card * c ∧ t.vals ⊆ u.vals ∧
      ∀ i ∈ T, f i ∈ u.vals := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨t, by simp, fun _ hx => hx, by simp⟩
  | @insert a T ha ih =>
    obtain ⟨v, hv, htv, hold⟩ := ih
    obtain ⟨u, hu, hvu, hnew⟩ := put a v htv
    refine ⟨u, ?_, fun _ hx => hvu (htv hx), ?_⟩
    · simp [hu, hv, ha] <;> ring
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hnew
      · exact hvu (hold j hj)

theorem computes_path_sum {Q : Type} [Fintype Q]
    (A : ℕ → Q → Q → MvPolynomial V R) (n s : ℕ)
    (hA : ∀ k < n, ∀ i j, Computes (A k i j) s) (i : Q) :
    Computes (∑ e : Fin n → Q, pathWeight A n i e)
      (1 + n * (Fintype.card Q * (1 + Fintype.card Q * (s + 2)))) := by
  classical
  have allStates (m : ℕ) (h : ∀ k < m, ∀ i j, Computes (A k i j) s) :
      ∃ t : Tape R V,
        t.len = 1 + m * (Fintype.card Q * (1 + Fintype.card Q * (s + 2))) ∧
        ∀ j : Q, (∑ e : Fin m → Q, pathWeight A m j e) ∈ t.vals := by
    induction m with
    | zero =>
      let b : Tape R V :=
        ⟨1, fun _ => 1, fun _ _ => Or.inr (Or.inl ⟨1, by simp⟩)⟩
      refine ⟨b, by simp [b], fun j => ⟨0, Nat.zero_lt_one, ?_⟩⟩
      simp [b, pathWeight]
    | succ m ih =>
      obtain ⟨t, ht, hold⟩ := ih (fun k hk => h k (by omega))
      let S := fun j : Q => ∑ e : Fin m → Q, pathWeight A m j e
      let row := fun a : Q => ∑ j : Q, A m a j * S j
      have put (a : Q) (v : Tape R V) (htv : t.vals ⊆ v.vals) :
          New v (1 + Fintype.card Q * (s + 2)) (row a) := by
        have entry (j : Q) (u : Tape R V) (hvu : v.vals ⊆ u.vals) :
            New u (s + 1) (A m a j * S j) := by
          obtain ⟨w, hw, huw, hcoef⟩ := loadRun u (h m (by omega) a j)
          obtain ⟨z, hz, hwz, hzval⟩ := times w hcoef (huw (hvu (htv (hold j))))
          exact ⟨z, by rw [hz, hw, Nat.add_assoc], fun _ hx => hwz (huw hx), hzval⟩
        simpa [row, Nat.add_assoc] using
          accumulate v Finset.univ (fun j => A m a j * S j) (s + 1) entry
      obtain ⟨u, hu, _, hout⟩ := tabulate t Finset.univ row _ put
      refine ⟨u, ?_, ?_⟩
      · simp [hu, ht, Nat.succ_mul, Nat.add_assoc]
      · intro j
        rw [sum_path_succ]
        exact hout j (Finset.mem_univ _)
  obtain ⟨t, ht, hout⟩ := allStates n hA
  simpa only [ht] using finish t (hout i)

end PathTransfer



end Problem
