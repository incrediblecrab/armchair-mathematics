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

namespace Retained
noncomputable section

abbrev Bits (r : ℕ) := Finset (Fin r)

inductive Op (V F : Type) (r : ℕ)
  | var (v : V)
  | bit (k : Fin r)
  | lit (c : F)
  | add (i j : ℕ)
  | mul (i j : ℕ)
  | sq (i : ℕ)

variable {V F : Type} {r m : ℕ}

def Op.args : Op V F r → Finset ℕ
  | .var _ | .bit _ | .lit _ => ∅
  | .add i j | .mul i j => {i,j}
  | .sq i => {i}

def Op.scope (o : Op V F r) (S : ℕ → Bits r) : Bits r :=
  match o with
  | .var _ | .lit _ => ∅
  | .bit k => {k}
  | .add i j | .mul i j => S i ∪ S j
  | .sq i => S i

def Op.read [CommSemiring F] (o : Op V F r) (p : ℕ → MvPolynomial (V ⊕ Fin r) F) :
    MvPolynomial (V ⊕ Fin r) F :=
  match o with
  | .var v => X (.inl v)
  | .bit k => X (.inr k)
  | .lit c => C c
  | .add i j => p i + p j
  | .mul i j => p i * p j
  | .sq i => p i ^ 2

structure Plan (V F : Type) [CommSemiring F] (r m : ℕ) where
  op : ℕ → Op V F r
  pol : ℕ → MvPolynomial (V ⊕ Fin r) F
  S : ℕ → Bits r
  K : ℕ → Bits r
  before : ∀ i < m, ∀ j ∈ (op i).args, j < i
  read_ok : ∀ i < m, pol i = (op i).read pol
  scope_ok : ∀ i < m, S i = (op i).scope S
  fits : ∀ i < m, K i ⊆ S i
  pass : ∀ i < m, ∀ j ∈ (op i).args, K i ∩ S j ⊆ K j
  overlap : ∀ i < m, ∀ j k, op i = .mul j k →
    S j ∩ S k ⊆ K j ∧ S j ∩ S k ⊆ K k

theorem Op.scope_congr (o : Op V F r) (S T : ℕ → Bits r)
    (h : ∀ j ∈ o.args, S j = T j) : o.scope S = o.scope T := by
  cases o with
  | var _ | bit _ | lit _ => rfl
  | sq i => exact h i (by simp [args])
  | add i j | mul i j =>
    exact congrArg₂ (· ∪ ·) (h i (by simp [args])) (h j (by simp [args]))

theorem exists_scopes (op : ℕ → Op V F r)
    (hb : ∀ i < m, ∀ j ∈ (op i).args, j < i) :
    ∃ S : ℕ → Bits r, ∀ i < m, S i = (op i).scope S := by
  have build (n : ℕ) (hn : n ≤ m) :
      ∃ S : ℕ → Bits r, ∀ i < n, S i = (op i).scope S := by
    induction n with
    | zero => exact ⟨fun _ => ∅, by simp⟩
    | succ n ih =>
      have hnm : n < m := hn
      obtain ⟨S,hs⟩ := ih hnm.le
      let T := Function.update S n ((op n).scope S)
      have same (j : ℕ) (hj : j < n) : T j = S j := by simp [T,hj.ne]
      refine ⟨T, ?_⟩
      intro i hi
      have hc : (op i).scope S = (op i).scope T :=
        (op i).scope_congr S T fun j hj =>
          (same j ((hb i (hi.trans_le hn) j hj).trans_le (Nat.le_of_lt_succ hi))).symm
      by_cases he : i = n
      · subst i
        calc
          T n = (op n).scope S := by simp [T]
          _ = _ := hc
      · have hin : i < n := by omega
        exact (same i hin).trans ((hs i hin).trans hc)
  exact build m le_rfl

inductive Forced (op : ℕ → Op V F r) (S : ℕ → Bits r) (m : ℕ) : ℕ → Fin r → Prop
  | seedL {q i j t} : q < m → op q = .mul i j → t ∈ S i → t ∈ S j → Forced op S m i t
  | seedR {q i j t} : q < m → op q = .mul i j → t ∈ S i → t ∈ S j → Forced op S m j t
  | down {q i t} : q < m → i ∈ (op q).args → Forced op S m q t → t ∈ S i →
      Forced op S m i t

def leastK (op : ℕ → Op V F r) (S : ℕ → Bits r) (m i : ℕ) : Bits r := by
  classical
  exact Finset.univ.filter fun t => Forced op S m i t

@[simp] theorem mem_leastK {op : ℕ → Op V F r} {S : ℕ → Bits r} {i : ℕ} {t : Fin r} :
    t ∈ leastK op S m i ↔ Forced op S m i t := by
  classical
  simp [leastK]

theorem Forced.in_scope {op : ℕ → Op V F r} {S : ℕ → Bits r} {i : ℕ} {t : Fin r}
    (h : Forced op S m i t) : t ∈ S i := by
  cases h with
  | seedL _ _ ht _ => exact ht
  | seedR _ _ _ ht => exact ht
  | down _ _ _ ht => exact ht

theorem leastK_minimal (op : ℕ → Op V F r) (S K : ℕ → Bits r)
    (pass : ∀ q < m, ∀ i ∈ (op q).args, K q ∩ S i ⊆ K i)
    (overlap : ∀ q < m, ∀ i j, op q = .mul i j → S i ∩ S j ⊆ K i ∧ S i ∩ S j ⊆ K j) :
    ∀ i, leastK op S m i ⊆ K i := by
  have go {i t} (h : Forced op S m i t) : t ∈ K i := by
    induction h with
    | seedL hq he hl hr => exact (overlap _ hq _ _ he).1 (Finset.mem_inter.mpr ⟨hl,hr⟩)
    | seedR hq he hl hr => exact (overlap _ hq _ _ he).2 (Finset.mem_inter.mpr ⟨hl,hr⟩)
    | down hq hj _ ht ih => exact pass _ hq _ hj (Finset.mem_inter.mpr ⟨ih,ht⟩)
  exact fun _ _ ht => go (mem_leastK.mp ht)

theorem Plan.exists_least_of_computes [CommSemiring F] {p : MvPolynomial (V ⊕ Fin r) F}
    (hp : Computes p m) :
    ∃ (d : Plan V F r m) (out : ℕ), out < m ∧ d.pol out = p ∧
      (∀ i < m, ∀ j, d.op i ≠ .mul j j) ∧ (∀ i, d.K i = leastK d.op d.S m i) := by
  classical
  obtain ⟨l,hl,out,hout,heq⟩ := hp
  have labels (i : ℕ) : ∃ o : Op V F r, i < m →
      (∀ j ∈ o.args, j < i) ∧ l i = o.read l ∧ ∀ j, o ≠ .mul j j := by
    by_cases hi : i < m
    · rcases hl i hi with ⟨v,hv⟩ | ⟨c,hc⟩ | ⟨j,hj,k,hk,ha⟩ | ⟨j,hj,k,hk,hm⟩
      · cases v with
        | inl v => exact ⟨.var v, fun _ => ⟨by simp [Op.args],hv,by simp⟩⟩
        | inr k => exact ⟨.bit k, fun _ => ⟨by simp [Op.args],hv,by simp⟩⟩
      · exact ⟨.lit c, fun _ => ⟨by simp [Op.args],hc,by simp⟩⟩
      · exact ⟨.add j k, fun _ => ⟨by simp [Op.args,hj,hk],ha,by simp⟩⟩
      · by_cases h : j = k
        · subst k
          exact ⟨.sq j, fun _ => ⟨by simp [Op.args,hj],by simpa [Op.read,pow_two] using hm,by simp⟩⟩
        · refine ⟨.mul j k, fun _ => ⟨by simp [Op.args,hj,hk],hm,?_⟩⟩
          intro t he
          cases he
          exact h rfl
    · exact ⟨.lit 0, fun h => (hi h).elim⟩
  choose op hop using labels
  have hb : ∀ i < m, ∀ j ∈ (op i).args, j < i := fun i hi => (hop i hi).1
  obtain ⟨S,hs⟩ := exists_scopes op hb
  let d : Plan V F r m := {
    op := op
    pol := l
    S := S
    K := leastK op S m
    before := hb
    read_ok := fun i hi => (hop i hi).2.1
    scope_ok := hs
    fits := fun _ _ _ ht => (mem_leastK.mp ht).in_scope
    pass := by
      intro q hq i hi t ht
      obtain ⟨hqbit,hit⟩ := Finset.mem_inter.mp ht
      exact mem_leastK.mpr (.down hq hi (mem_leastK.mp hqbit) hit)
    overlap := by
      intro q hq i j he
      constructor
      · intro t ht
        obtain ⟨hl,hr⟩ := Finset.mem_inter.mp ht
        exact mem_leastK.mpr (.seedL hq he hl hr)
      · intro t ht
        obtain ⟨hl,hr⟩ := Finset.mem_inter.mp ht
        exact mem_leastK.mpr (.seedR hq he hl hr)
  }
  exact ⟨d,out,hout,heq,fun i hi => (hop i hi).2.2,fun _ => rfl⟩

end
end Retained



end Problem
