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

noncomputable section

def rsSeen {A : Type} (l : ℕ → A) (s : ℕ) (p : A) : Prop :=
  ∃ k < s, l k = p

def rsLegal {K V : Type} [CommSemiring K] (S : MvPolynomial V K → Prop)
    (p : MvPolynomial V K) : Prop :=
  (∃ v : V, p = X v) ∨ (∃ c : K, p = C c) ∨
  (∃ a b, S a ∧ S b ∧ p = a+b) ∨ (∃ a b, S a ∧ S b ∧ p = a*b)

theorem rsLegal_mono {K V : Type} [CommSemiring K]
    {S T : MvPolynomial V K → Prop} (h : ∀ p, S p → T p)
    {p} (hp : rsLegal S p) : rsLegal T p := by
  rcases hp with hx | hc | ⟨a,b,ha,hb,he⟩ | ⟨a,b,ha,hb,he⟩
  · exact Or.inl hx
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr (Or.inl ⟨a,b,h a ha,h b hb,he⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a,b,h a ha,h b hb,he⟩))

structure RSTape (K V : Type) [CommSemiring K] where
  len : ℕ
  cell : ℕ → MvPolynomial V K
  valid : ∀ k, rsLegal (rsSeen cell k) (cell k)

namespace RSTape
variable {K V : Type} [CommSemiring K]

def empty : RSTape K V where
  len := 0
  cell _ := C 0
  valid _ := Or.inr (Or.inl ⟨0,rfl⟩)

def Has (t : RSTape K V) := rsSeen t.cell t.len

def snoc (t : RSTape K V) (p : MvPolynomial V K) (hp : rsLegal t.Has p) :
    RSTape K V where
  len := t.len+1
  cell j := if j < t.len then t.cell j else p
  valid k := by
    by_cases hk : k < t.len
    · rw [if_pos hk]
      apply rsLegal_mono ?_ (t.valid k)
      rintro q ⟨i,hi,he⟩
      exact ⟨i,hi,by simpa only [if_pos (hi.trans hk)] using he⟩
    · rw [if_neg hk]
      apply rsLegal_mono ?_ hp
      rintro q ⟨i,hi,he⟩
      exact ⟨i,lt_of_lt_of_le hi (Nat.le_of_not_gt hk),
        by simpa only [if_pos hi] using he⟩

theorem snoc_old (t : RSTape K V) {p q} (hp : rsLegal t.Has p) (hq : t.Has q) :
    (t.snoc p hp).Has q := by
  obtain ⟨i,hi,he⟩ := hq
  exact ⟨i,Nat.lt_succ_of_lt hi,by simpa [snoc,hi] using he⟩

theorem snoc_new (t : RSTape K V) {p} (hp : rsLegal t.Has p) :
    (t.snoc p hp).Has p := by
  exact ⟨t.len,Nat.lt_succ_self _,by simp [snoc]⟩

theorem computes (t : RSTape K V) {p s} (hp : t.Has p) (hs : t.len ≤ s) :
    Computes p s := by
  obtain ⟨o,ho,he⟩ := hp
  refine ⟨t.cell,?_,o,lt_of_lt_of_le ho hs,he⟩
  intro k _
  rcases t.valid k with hx | hc |
    ⟨a,b,⟨i,hi,hai⟩,⟨j,hj,hbj⟩,hab⟩ | ⟨a,b,⟨i,hi,hai⟩,⟨j,hj,hbj⟩,hab⟩
  · exact Or.inl hx
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr (Or.inl ⟨i,hi,j,hj,by simpa [hai,hbj] using hab⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i,hi,j,hj,by simpa [hai,hbj] using hab⟩))

def Keeps (t T : RSTape K V) := ∀ p, t.Has p → T.Has p

def Builds (t : RSTape K V) (c : ℕ) (P : RSTape K V → Prop) :=
  ∃ T, t.Keeps T ∧ T.len ≤ t.len+c ∧ P T

theorem atom (t : RSTape K V) {p} (hp : rsLegal t.Has p) :
    t.Builds 1 (fun T => T.Has p) :=
  ⟨t.snoc _ hp, fun _ => t.snoc_old hp, le_rfl, t.snoc_new hp⟩

theorem widen {t : RSTape K V} {c d P} (h : t.Builds c P) (hcd : c ≤ d) :
    t.Builds d P := by
  obtain ⟨T,k,l,p⟩ := h
  exact ⟨T,k,by omega,p⟩

theorem legal_mul {t : RSTape K V} {p q} (hp : t.Has p) (hq : t.Has q) :
    rsLegal t.Has (p*q) := Or.inr (Or.inr (Or.inr ⟨_,_,hp,hq,rfl⟩))

theorem legal_add {t : RSTape K V} {p q} (hp : t.Has p) (hq : t.Has q) :
    rsLegal t.Has (p+q) := Or.inr (Or.inr (Or.inl ⟨_,_,hp,hq,rfl⟩))

theorem allCells {J : Type} (t : RSTape K V) (s : Finset J)
    (f : J → MvPolynomial V K) (c : ℕ)
    (mk : ∀ i ∈ s, ∀ U, t.Keeps U → U.Builds c (fun T => T.Has (f i))) :
    t.Builds (s.card*c) (fun T => ∀ i ∈ s, T.Has (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨t, fun _ h => h, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨A,ka,la,ha⟩ := ih (fun j hj => mk j (Finset.mem_insert_of_mem hj))
    obtain ⟨B,kb,lb,hb⟩ := mk i (Finset.mem_insert_self ..) A ka
    refine ⟨B,fun _ h => kb _ (ka _ h),?_,?_⟩
    · rw [Finset.card_insert_of_notMem hi, Nat.add_mul, one_mul]
      omega
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hb
      · exact kb _ (ha _ hj)

theorem sumCells {J : Type} (t : RSTape K V) (s : Finset J)
    (f : J → MvPolynomial V K) (c : ℕ)
    (mk : ∀ i ∈ s, ∀ U, t.Keeps U → U.Builds c (fun T => T.Has (f i))) :
    t.Builds (1+s.card*(c+1)) (fun T => T.Has (∑ i ∈ s, f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using t.atom (p := (0 : MvPolynomial V K)) (Or.inr (Or.inl ⟨0, by simp⟩))
  | @insert i s hi ih =>
    obtain ⟨A,ka,la,ha⟩ := ih (fun j hj => mk j (Finset.mem_insert_of_mem hj))
    obtain ⟨B,kb,lb,hb⟩ := mk i (Finset.mem_insert_self ..) A ka
    obtain ⟨D,kd,ld,hd⟩ := B.atom (legal_add hb (kb _ ha))
    refine ⟨D,fun _ h => kd _ (kb _ (ka _ h)),?_,?_⟩
    · rw [Finset.card_insert_of_notMem hi, Nat.add_mul, one_mul]
      omega
    · simpa only [Finset.sum_insert hi] using hd

theorem productTerm (t : RSTape K V) (k : K) {p q}
    (hp : t.Has p) (hq : t.Has q) :
    t.Builds 3 (fun T => T.Has (C k*(p*q))) := by
  obtain ⟨A,ka,la,ha⟩ := t.atom (p := C k) (Or.inr (Or.inl ⟨_,rfl⟩))
  obtain ⟨B,kb,lb,hb⟩ := A.atom (legal_mul (ka _ hp) (ka _ hq))
  obtain ⟨D,kd,ld,hd⟩ := B.atom (legal_mul (kb _ ha) hb)
  exact ⟨D,fun _ h => kd _ (kb _ (ka _ h)),by omega,hd⟩

theorem scaledVar (t : RSTape K V) (k : K) (v : V) :
    t.Builds 3 (fun T => T.Has (C k * X v)) := by
  obtain ⟨A,ka,la,ha⟩ := t.atom (p := C k) (Or.inr (Or.inl ⟨_,rfl⟩))
  obtain ⟨B,kb,lb,hb⟩ := A.atom (p := X v) (Or.inl ⟨_,rfl⟩)
  obtain ⟨D,kd,ld,hd⟩ := B.atom (legal_mul (kb _ ha) hb)
  exact ⟨D,fun _ h => kd _ (kb _ (ka _ h)),by omega,hd⟩

end RSTape

def rsCost (d : ℕ) := d*(3+d*((1+d*(3+1))+1))

theorem rsSimulate {K L V I : Type} [CommSemiring K] [CommSemiring L] [Fintype I]
    (x : I → MvPolynomial V L → MvPolynomial V K)
    (z : I → L → K) (m : I → I → I → K)
    (hx : ∀ i v, x i (X v) = C (z i 1) * X v)
    (hc : ∀ i a, x i (C a) = C (z i a))
    (ha : ∀ i p q, x i (p+q) = x i p + x i q)
    (hm : ∀ i p q, x i (p*q) = ∑ j, ∑ k, C (m i j k) * (x j p * x k q))
    {p s} (hp : Computes p s) :
    ∃ T : RSTape K V, T.len ≤ s*rsCost (Fintype.card I) ∧ ∀ i, T.Has (x i p) := by
  classical
  let d := Fintype.card I
  let c := 3+d*((1+d*(3+1))+1)
  obtain ⟨l,hl,o,ho,hout⟩ := hp
  have go (n : ℕ) (hn : n ≤ s) : ∃ T : RSTape K V,
      T.len ≤ n*(d*c) ∧ ∀ k < n, ∀ i, T.Has (x i (l k)) := by
    induction n with
    | zero => exact ⟨.empty,by simp [RSTape.empty],by simp⟩
    | succ n ih =>
      obtain ⟨A,la,old⟩ := ih (by omega)
      have next : A.Builds (d*c) (fun T => ∀ i ∈ (Finset.univ : Finset I),
          T.Has (x i (l n))) := by
        apply A.allCells Finset.univ (fun i => x i (l n)) c
        intro i _ U keep
        rcases hl n (by omega) with ⟨v,hv⟩ | ⟨a,he⟩ | ⟨j,hj,k,hk,he⟩ | ⟨j,hj,k,hk,he⟩
        · rw [hv,hx]
          exact RSTape.widen (U.scaledVar _ _) (by dsimp [c]; omega)
        · rw [he,hc]
          exact RSTape.widen (U.atom (Or.inr (Or.inl ⟨_,rfl⟩))) (by dsimp [c]; omega)
        · rw [he,ha]
          exact RSTape.widen (U.atom (RSTape.legal_add (keep _ (old j hj i))
            (keep _ (old k hk i)))) (by dsimp [c]; omega)
        · rw [he,hm]
          apply RSTape.widen (c := 1+d*((1+d*(3+1))+1))
          · apply U.sumCells Finset.univ _ (1+d*(3+1))
            intro a _ W kw
            apply W.sumCells Finset.univ _ 3
            intro b _ D kd
            exact D.productTerm _ (kd _ (kw _ (keep _ (old j hj a))))
              (kd _ (kw _ (keep _ (old k hk b))))
          · dsimp [c]; omega
      obtain ⟨B,kb,lb,hb⟩ := next
      refine ⟨B,?_,?_⟩
      · rw [Nat.succ_mul]; omega
      · intro k hk i
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | rfl
        · exact kb _ (old _ h i)
        · exact hb i (Finset.mem_univ _)
  obtain ⟨T,ltT,hT⟩ := go s le_rfl
  exact ⟨T,ltT,fun i => hout ▸ hT o ho i⟩

end



end Problem
