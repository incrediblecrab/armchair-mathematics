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

namespace WireSchedule

open Multiset

inductive Run {α : Type} [Add α] [Mul α] :
    Multiset α → Multiset α → ℕ → ℕ → Prop where
  | refl (S) : Run S S 0 0
  | copy (p : α) (S) : Run (p ::ₘ S) (p ::ₘ p ::ₘ S) 1 0
  | plus (p q : α) (S) : Run (p ::ₘ q ::ₘ S) ((p + q) ::ₘ S) 0 1
  | times (p q : α) (S) : Run (p ::ₘ q ::ₘ S) ((p * q) ::ₘ S) 0 1
  | carry {S T k g} (h : Run S T k g) (p : α) :
      Run (p ::ₘ S) (p ::ₘ T) k g
  | seq {S T U k g k' g'} (h : Run S T k g) (h' : Run T U k' g') :
      Run S U (k + k') (g + g')

theorem Run.balance {α : Type} [Add α] [Mul α] {S T : Multiset α} {k g}
    (h : Run S T k g) : k + S.card = g + T.card := by
  induction h <;> (try simp_all only [Multiset.card_cons]) <;> omega

private def pack {I α : Type} (f : I → α) (s : Finset I) : Multiset α :=
  s.val.map f

private theorem fresh {I α : Type} [DecidableEq I] (f : I → α) (i : I)
    (s : Finset I) (hi : i ∉ s) :
    pack f (insert i s) = f i ::ₘ pack f s := by
  simp [pack, Finset.insert_val_of_notMem hi]

private theorem split_existing {I α : Type} [DecidableEq I] (f : I → α)
    (i : I) (s : Finset I) (hi : i ∈ s) :
    pack f s = f i ::ₘ pack f (s.erase i) := by
  simpa only [Finset.insert_erase hi] using
    fresh f i (s.erase i) (Finset.notMem_erase i s)

private theorem expose {I α : Type} [DecidableEq I] [Add α] [Mul α]
    (f : I → α) (i : I) (s : Finset I) :
    ∃ k, Run (pack f (insert i s)) (f i ::ₘ pack f s) k 0 := by
  by_cases hi : i ∈ s
  · rw [Finset.insert_eq_of_mem hi, split_existing f i s hi]
    exact ⟨1, .copy _ _⟩
  · rw [fresh f i s hi]
    exact ⟨0, .refl _⟩

variable {V F : Type} [CommSemiring F]
private abbrev Poly (V F : Type) [CommSemiring F] := MvPolynomial V F

def IsLeaf (p : MvPolynomial V F) : Prop :=
  (∃ v : V, p = X v) ∨ ∃ a : F, p = C a

private def Legal (l : ℕ → Poly V F) (s : ℕ) : Prop :=
  ∀ i < s, (∃ v : V, l i = X v) ∨ (∃ a : F, l i = C a) ∨
    (∃ u < i, ∃ v < i, l i = l u + l v) ∨
    (∃ u < i, ∃ v < i, l i = l u * l v)

private def Trimmed (l : ℕ → Poly V F) (s : ℕ) (T : Finset ℕ) : Prop :=
  ∃ (L : Finset (Poly V F)) (k g : ℕ), (∀ p ∈ L, IsLeaf p) ∧
    Run (pack id L) (pack l T) k g ∧ g + L.card ≤ s

private theorem trim (l : ℕ → Poly V F) :
    ∀ s, Legal l s → ∀ T : Finset ℕ, (∀ j ∈ T, j < s) → Trimmed l s T := by
  classical
  intro s
  induction s with
  | zero =>
    intro _ T ht
    have hT : T = ∅ := by
      ext i
      constructor
      · intro hi
        exact ((Nat.not_lt_zero i) (ht i hi)).elim
      · simp
    subst T
    exact ⟨∅, 0, 0, by simp, by
      simpa [pack] using (Run.refl (0 : Multiset (Poly V F))), by simp⟩
  | succ n ih =>
    intro hl T ht
    have hl' : Legal l n := fun i hi => hl i (by omega)
    by_cases hn : n ∈ T
    · let t := T.erase n
      have ht' : ∀ i ∈ t, i < n := by
        intro i hi
        obtain ⟨hne, him⟩ := Finset.mem_erase.mp hi
        have := ht i him
        omega
      have hout : pack l T = l n ::ₘ pack l t := split_existing l n T hn
      have leaf (hleaf : IsLeaf (l n)) : Trimmed l (n+1) T := by
        obtain ⟨L, k, g, hL, hrun, hbound⟩ := ih hl' t ht'
        obtain ⟨c, hc⟩ := expose id (l n) L
        refine ⟨insert (l n) L, c+k, g, ?_, ?_, ?_⟩
        · intro p hp
          rcases Finset.mem_insert.mp hp with rfl | hp
          · exact hleaf
          · exact hL _ hp
        · rw [hout]
          simpa using hc.seq (hrun.carry (l n))
        · have hh := Finset.card_insert_le (l n) L
          omega
      have binary (i j : ℕ) (hi : i < n) (hj : j < n)
          (op : ∀ S, Run (l i ::ₘ l j ::ₘ S) (l n ::ₘ S) 0 1) :
          Trimmed l (n+1) T := by
        have hreq : ∀ a ∈ insert i (insert j t), a < n := by
          intro a ha
          rcases Finset.mem_insert.mp ha with rfl | ha
          · exact hi
          rcases Finset.mem_insert.mp ha with rfl | ha
          · exact hj
          · exact ht' _ ha
        obtain ⟨L, k, g, hL, hrun, hbound⟩ := ih hl' _ hreq
        obtain ⟨ci, hci⟩ := expose l i (insert j t)
        obtain ⟨cj, hcj⟩ := expose l j t
        have hlast := ((hrun.seq hci).seq (hcj.carry (l i))).seq (op (pack l t))
        refine ⟨L, k+ci+cj, g+1, hL, ?_, by omega⟩
        rw [hout]
        simpa using hlast
      rcases hl n (Nat.lt_succ_self n) with hv | hc | ⟨i, hi, j, hj, he⟩ |
          ⟨i, hi, j, hj, he⟩
      · exact leaf (Or.inl hv)
      · exact leaf (Or.inr hc)
      · exact binary i j hi hj (fun S => by rw [he]; exact Run.plus _ _ S)
      · exact binary i j hi hj (fun S => by rw [he]; exact Run.times _ _ S)
    · have hsmall : ∀ i ∈ T, i < n := by
        intro i hi
        have hne : i ≠ n := fun h => hn (h ▸ hi)
        have := ht i hi
        omega
      obtain ⟨L, k, g, hL, hrun, hbound⟩ := ih hl' T hsmall
      exact ⟨L, k, g, hL, hrun, by omega⟩

theorem of_computes {p : MvPolynomial V F} {m : ℕ} (h : Computes p m) :
    ∃ (L : Finset (MvPolynomial V F)) (k g : ℕ), (∀ q ∈ L, IsLeaf q) ∧
      Run L.val {p} k g ∧ g + L.card ≤ m ∧
      k + L.card = g + 1 ∧ k + 2 * L.card ≤ m + 1 := by
  classical
  obtain ⟨l, hl, j, hj, he⟩ := h
  obtain ⟨L, k, g, hL, hrun, hbound⟩ :=
    trim l m hl {j} (by simpa using hj)
  have hh : Run L.val {p} k g := by simpa [pack, he] using hrun
  have hb : k + L.card = g + 1 := by simpa using hh.balance
  exact ⟨L, k, g, hL, hh, hbound, hb, by omega⟩

private def All {α : Type} (Q : α → Prop) (S : Multiset α) : Prop :=
  ∀ x ∈ S, Q x

private theorem all_cons {α : Type} (Q : α → Prop) (x : α) (S : Multiset α) :
    All Q (x ::ₘ S) ↔ Q x ∧ All Q S := by
  simp [All]

private theorem preserve {α : Type} [Add α] [Mul α] {S T : Multiset α} {k g}
    (h : Run S T k g) (Q : α → Prop)
    (ha : ∀ x y, Q x → Q y → Q (x+y)) (hm : ∀ x y, Q x → Q y → Q (x*y)) :
    All Q S → All Q T := by
  induction h with
  | refl => exact id
  | copy => simp only [all_cons]; tauto
  | plus => simp only [all_cons]; exact fun ⟨hp,hq,hs⟩ => ⟨ha _ _ hp hq,hs⟩
  | times => simp only [all_cons]; exact fun ⟨hp,hq,hs⟩ => ⟨hm _ _ hp hq,hs⟩
  | carry _ _ ih => simp only [all_cons]; exact fun ⟨hp,hs⟩ => ⟨hp,ih hs⟩
  | seq _ _ ih ih' => exact ih' ∘ ih

private theorem preserved {α : Type} [Add α] [Mul α] {L : Finset α} {x : α} {k g}
    (h : Run L.val {x} k g) (Q : α → Prop)
    (ha : ∀ u v, Q u → Q v → Q (u+v)) (hm : ∀ u v, Q u → Q v → Q (u*v))
    (hl : ∀ u ∈ L, Q u) : Q x :=
  (preserve h Q ha hm hl) x (by simp)

variable {r : ℕ}
private abbrev BitPoly (V : Type) (r : ℕ) := MvPolynomial (V ⊕ Fin r) (ZMod 2)

private theorem missing_bit {L : Finset (BitPoly V r)} {p : BitPoly V r} {k g}
    (h : Run L.val {p} k g) (hl : ∀ q ∈ L, IsLeaf q)
    (i : Fin r) (hi : X (.inr i) ∉ L) :
    (∑ e : Fin r → Bool, plugBits e p) = 0 := by
  classical
  let flip (e : Fin r → Bool) := Function.update e i (!e i)
  apply Finset.sum_ninvolution flip
  · intro e
    have he : plugBits (flip e) p = plugBits e p := by
      apply preserved h (fun q => plugBits (flip e) q = plugBits e q)
      · intro u v hu hv
        simpa only [map_add, hu, hv]
      · intro u v hu hv
        simpa only [map_mul, hu, hv]
      · intro q hq
        rcases hl q hq with ⟨v,rfl⟩ | ⟨c,rfl⟩
        · cases v with
          | inl v => simp [plugBits]
          | inr j =>
            by_cases hji : j = i
            · subst j
              exact (hi hq).elim
            · simp [plugBits, flip, Function.update_of_ne hji]
        · simp [plugBits]
    rw [he, CharTwo.add_self_eq_zero]
  · intro e _ hh
    have he := congrFun hh i
    cases hb : e i <;> simp [flip, hb] at he
  · simp
  · intro e
    funext j
    by_cases hji : j = i
    · subst j
      simp [flip]
    · simp [flip, Function.update_of_ne hji]

private theorem missing_visible {L : Finset (BitPoly V r)} {p : BitPoly V r} {k g}
    (h : Run L.val {p} k g) (hl : ∀ q ∈ L, IsLeaf q)
    (v : V) (hv : X (.inl v) ∉ L) :
    v ∉ (∑ e : Fin r → Bool, plugBits e p).vars := by
  classical
  have add {a b : MvPolynomial V (ZMod 2)} (ha : v ∉ a.vars) (hb : v ∉ b.vars) :
      v ∉ (a+b).vars := by
    intro hin
    have hs : (a+b).vars ⊆ a.vars ∪ b.vars := by
      first | exact vars_add_subset _ _ | exact vars_add _ _ | exact?
    simpa [ha,hb] using hs hin
  have mul {a b : MvPolynomial V (ZMod 2)} (ha : v ∉ a.vars) (hb : v ∉ b.vars) :
      v ∉ (a*b).vars := by
    intro hin
    have hs : (a*b).vars ⊆ a.vars ∪ b.vars := by
      first | exact vars_mul_subset _ _ | exact vars_mul _ _ | exact?
    simpa [ha,hb] using hs hin
  have bit (e : Fin r → Bool) : v ∉ (plugBits e p).vars := by
    apply preserved h (fun q => v ∉ (plugBits e q).vars)
    · intro a b ha hb
      simpa only [map_add] using add ha hb
    · intro a b ha hb
      simpa only [map_mul] using mul ha hb
    · intro q hq
      rcases hl q hq with ⟨w,rfl⟩ | ⟨c,rfl⟩
      · cases w with
        | inl j =>
          have hne : v ≠ j := by rintro rfl; exact hv hq
          simp [plugBits, hne]
        | inr i => cases he : e i <;> simp [plugBits, he]
      · simp [plugBits]
  have sub (t : Finset (Fin r → Bool)) : v ∉ (∑ e ∈ t, plugBits e p).vars := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert e t he ih =>
      rw [Finset.sum_insert he]
      exact add (bit e) ih
  exact sub Finset.univ

theorem bounded_copies {p : BitPoly V r} {m : ℕ} (hp : Computes p m)
    (hne : (∑ e : Fin r → Bool, plugBits e p) ≠ 0) :
    ∃ (L : Finset (BitPoly V r)) (k g : ℕ), (∀ q ∈ L, IsLeaf q) ∧
      Run L.val {p} k g ∧ g + L.card ≤ m ∧
      k + 2 * (r + (∑ e : Fin r → Bool, plugBits e p).vars.card) ≤ m+1 := by
  classical
  obtain ⟨L,k,g,hl,hr,hbudget,_,hk⟩ := of_computes hp
  let w := (∑ e : Fin r → Bool, plugBits e p).vars
  let inputs := w.disjSum (Finset.univ : Finset (Fin r))
  have hs : inputs.image (X : V ⊕ Fin r → BitPoly V r) ⊆ L := by
    rintro _ hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    by_contra hn
    cases j with
    | inl j =>
      apply missing_visible hr hl j hn
      simpa [inputs,w] using hj
    | inr i => exact hne (missing_bit hr hl i hn)
  have hinj : Function.Injective (X : V ⊕ Fin r → BitPoly V r) := by
    first | exact MvPolynomial.X_injective | exact MvPolynomial.X_injective _ | exact?
  have hc : w.card + r ≤ L.card := by
    simpa [inputs,Finset.card_image_of_injective _ hinj] using Finset.card_le_card hs
  refine ⟨L,k,g,hl,hr,hbudget,?_⟩
  change k + 2*(r+w.card) ≤ m+1
  omega

end WireSchedule



end Problem
