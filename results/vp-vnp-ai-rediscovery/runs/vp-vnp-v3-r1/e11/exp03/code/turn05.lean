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

variable {K L V I : Type} [Field K] [Field L] [Algebra K L] [Fintype I]

def rsCoord (u : L →ₗ[K] K) (p : MvPolynomial V L) : MvPolynomial V K :=
  ∑ m ∈ p.support, monomial m (u (p.coeff m))

theorem rsCoord_coeff (u : L →ₗ[K] K) (p : MvPolynomial V L) (m : V →₀ ℕ) :
    (rsCoord u p).coeff m = u (p.coeff m) := by
  classical
  by_cases hm : m ∈ p.support
  · simp [rsCoord, MvPolynomial.coeff_monomial, hm]
  · have hz : p.coeff m = 0 := by simpa [MvPolynomial.mem_support_iff] using hm
    simp [rsCoord, MvPolynomial.coeff_monomial, hm, hz]

theorem rsCoord_add (u : L →ₗ[K] K) (p q : MvPolynomial V L) :
    rsCoord u (p+q) = rsCoord u p + rsCoord u q := by
  ext m
  simp [rsCoord_coeff]

theorem rsCoord_sum {J : Type} (u : L →ₗ[K] K) (t : Finset J)
    (p : J → MvPolynomial V L) :
    rsCoord u (∑ j ∈ t, p j) = ∑ j ∈ t, rsCoord u (p j) := by
  ext m
  simp [rsCoord_coeff]

abbrev rsLift (L : Type) [Field L] [Algebra K L] (p : MvPolynomial V K) :
    MvPolynomial V L := MvPolynomial.map (algebraMap K L) p

theorem rsCoord_scaledLift (u : L →ₗ[K] K) (a : L) (p : MvPolynomial V K) :
    rsCoord u (C a * rsLift L p) = C (u a) * p := by
  ext m
  simp only [rsCoord_coeff, MvPolynomial.coeff_C_mul, rsLift, MvPolynomial.coeff_map]
  rw [mul_comm a, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

theorem rsCoord_X (u : L →ₗ[K] K) (v : V) :
    rsCoord u (X v) = C (u 1) * X v := by
  simpa [rsLift] using rsCoord_scaledLift u 1 (X v : MvPolynomial V K)

theorem rsCoord_C (u : L →ₗ[K] K) (a : L) :
    rsCoord u (C a : MvPolynomial V L) = C (u a) := by
  simpa [rsLift] using rsCoord_scaledLift u a (1 : MvPolynomial V K)

def rsMix (w : I → L) (v : I → MvPolynomial V K) :
    MvPolynomial V L := ∑ i, C (w i) * rsLift L (v i)

theorem rsMix_coords (b : Module.Basis I K L) (p : MvPolynomial V L) :
    rsMix b (fun i => rsCoord (b.coord i) p) = p := by
  ext m
  simp only [rsMix, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
    rsLift, MvPolynomial.coeff_map, rsCoord_coeff]
  simpa only [Module.Basis.coord_apply, Algebra.smul_def, mul_comm] using b.sum_repr (p.coeff m)

theorem rsCoord_mix (b : Module.Basis I K L) (i : I) (v : I → MvPolynomial V K) :
    rsCoord (b.coord i) (rsMix b v) = v i := by
  classical
  simp [rsMix, rsCoord_sum, rsCoord_scaledLift, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply, apply_ite]

set_option maxHeartbeats 1600000 in
theorem rsCoord_mul (b : Module.Basis I K L) (u : L →ₗ[K] K) (p q : MvPolynomial V L) :
    rsCoord u (p*q) = ∑ i, ∑ j,
      C (u (b i * b j)) * (rsCoord (b.coord i) p * rsCoord (b.coord j) q) := by
  let v := fun i => rsCoord (b.coord i) p
  let w := fun i => rsCoord (b.coord i) q
  have term (i j : I) :
      (C (b i) * rsLift L (v i)) * (C (b j) * rsLift L (w j)) =
        C (b i * b j) * rsLift L (v i * w j) := by
    simp only [rsLift, map_mul]
    ring
  calc
    _ = rsCoord u (rsMix b v * rsMix b w) := by
      rw [show rsMix b v = p from rsMix_coords b p,
          show rsMix b w = q from rsMix_coords b q]
    _ = _ := by
      simp only [rsMix, Finset.sum_mul, Finset.mul_sum, rsCoord_sum, term, rsCoord_scaledLift]
      exact Finset.sum_comm

def rsBits {R : Type} [CommSemiring R] {r : ℕ} (e : Fin r → Bool) :
    MvPolynomial (V ⊕ Fin r) R →ₐ[R] MvPolynomial V R :=
  aeval (Sum.elim X fun i => if e i then 1 else 0)

theorem rsBits_lift {r : ℕ} (e : Fin r → Bool) (p : MvPolynomial (V ⊕ Fin r) K) :
    rsBits e (rsLift L p) = rsLift L (rsBits e p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [rsBits, rsLift]
  | add p q hp hq => simp only [rsLift, map_add, hp, hq]
  | mul_X p v hp =>
    cases v with
    | inl v => simpa [rsBits, rsLift] using congrArg (· * X v) hp
    | inr j => cases hj : e j <;> simp_all [rsBits, rsLift]

theorem rsBits_scaled {r : ℕ} (e : Fin r → Bool) (a : L)
    (p : MvPolynomial (V ⊕ Fin r) K) :
    rsBits e (C a * rsLift L p) = C a * rsLift L (rsBits e p) := by
  simp only [map_mul, rsBits_lift]
  simp [rsBits]

theorem rsBits_mix (b : Module.Basis I K L) {r : ℕ} (e : Fin r → Bool)
    (v : I → MvPolynomial (V ⊕ Fin r) K) :
    rsBits e (rsMix b v) = rsMix b (fun i => rsBits e (v i)) := by
  simp only [rsMix, map_sum, rsBits_scaled]

theorem rsCoord_boolean_sum (b : Module.Basis I K L) (i : I) {r : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) L) :
    rsCoord (b.coord i) (∑ e : Fin r → Bool, rsBits e p) =
      ∑ e : Fin r → Bool, rsBits e (rsCoord (b.coord i) p) := by
  rw [rsCoord_sum]
  apply Finset.sum_congr rfl
  intro e _
  conv_lhs => rw [← rsMix_coords b p, rsBits_mix, rsCoord_mix]

theorem rsCoord_degree (u : L →ₗ[K] K) (p : MvPolynomial V L) :
    (rsCoord u p).totalDegree ≤ p.totalDegree := by
  apply Finset.sup_le
  intro m hm
  apply MvPolynomial.le_totalDegree
  rw [MvPolynomial.mem_support_iff] at hm ⊢
  intro h
  exact hm (by simp [rsCoord_coeff, h])

theorem rsMix_degree (w : I → L) (p : I → MvPolynomial V K) (D : ℕ)
    (h : ∀ i, (p i).totalDegree ≤ D) : (rsMix w p).totalDegree ≤ D := by
  apply Finset.sup_le
  intro m hm
  by_contra hle
  have hz (i : I) : (p i).coeff m = 0 := by
    by_contra hn
    exact hle ((MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hn)).trans (h i))
  exact MvPolynomial.mem_support_iff.mp hm (by
    simp [rsMix, MvPolynomial.coeff_C_mul, rsLift, MvPolynomial.coeff_map, hz])

theorem rsPad {R W : Type} [CommSemiring R] {p : MvPolynomial W R} {s t : ℕ}
    (h : Computes p s) (hst : s ≤ t) : Computes p t := by
  obtain ⟨l,hl,k,hk,he⟩ := h
  refine ⟨fun j => if j<s then l j else C 0, ?_, k, lt_of_lt_of_le hk hst, by simp [hk,he]⟩
  intro j _
  by_cases hj : j<s
  · simp only [if_pos hj]
    rcases hl j hj with hx | hc | ⟨a,ha,b,hb,hv⟩ | ⟨a,ha,b,hb,hv⟩
    · exact Or.inl hx
    · exact Or.inr (Or.inl hc)
    · exact Or.inr (Or.inr (Or.inl ⟨a,ha,b,hb,by simpa [ha.trans hj,hb.trans hj] using hv⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨a,ha,b,hb,by simpa [ha.trans hj,hb.trans hj] using hv⟩))
  · exact Or.inr (Or.inl ⟨0,if_neg hj⟩)

theorem rsAbsorb (a c : ℕ) :
    ∃ b : ℕ, ∀ n : ℕ, c*(n^a+a)+c ≤ n^b+b := by
  let b := a+c*(a+2)+c
  refine ⟨b, fun n => ?_⟩
  by_cases hn : n ≤ 1
  · have h1 : n^a ≤ 1 := by simpa using Nat.pow_le_pow_left hn a
    have H := Nat.mul_le_mul_left c (Nat.add_le_add_right h1 a)
    dsimp [b]
    rw [Nat.mul_add c 1 a, Nat.mul_one] at H
    rw [Nat.mul_add c a 2]
    omega
  · have h2 : 2 ≤ n := by omega
    have hpow : c ≤ n^c := (Nat.le_of_lt (Nat.lt_two_pow_self)).trans (Nat.pow_le_pow_left h2 c)
    have hba : a+c ≤ b := by dsimp [b]; omega
    have hm : c*n^a ≤ n^b := calc
      _ ≤ n^c*n^a := Nat.mul_le_mul_right _ hpow
      _ = n^(a+c) := by rw [pow_add, mul_comm]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) hba
    have hc : c*a+c ≤ b := by
      dsimp [b]
      rw [Nat.mul_add c a 2]
      omega
    calc
      _ = c*n^a+(c*a+c) := by ring
      _ ≤ _ := Nat.add_le_add hm hc

theorem rsCommon (a : I → ℕ) :
    ∃ A : ℕ, ∀ i n, n^(a i)+a i ≤ n^A+A := by
  classical
  let S := ∑ i, a i
  refine ⟨S+1, fun i n => ?_⟩
  have hi : a i ≤ S := Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)
  by_cases hn : n = 0
  · have hz : n^(a i) ≤ 1 := by
      apply le_trans (Nat.pow_le_pow_left (show n ≤ 1 by omega) (a i))
      simp
    omega
  · have hp := Nat.pow_le_pow_right (show 0 < n by omega) (show a i ≤ S+1 by omega)
    omega

def rsFam (W : ℕ → Type) [∀ n, Fintype (W n)] {R : Type} [CommSemiring R]
    (p : ∀ n, MvPolynomial (W n) R) : Family R := { vars := W, poly := p }

def rsSimOK (b : Module.Basis I K L) (c : ℕ) : Prop :=
  ∀ {W : Type} (p : MvPolynomial W L) (s : ℕ), Computes p s →
    ∀ i, Computes (rsCoord (b.coord i) p) (s*c)

def rsMixOK (K L : Type) [Field K] [Field L] [Algebra K L] : Prop :=
  ∀ {J W : Type} [Fintype J] (w : J → L) (p : J → MvPolynomial W K) (s : ℕ),
    (∀ i, Computes (p i) s) → Computes (rsMix w p) (1+Fintype.card J*(s+3))

theorem rsCoord_tape (b : Module.Basis I K L) {p : MvPolynomial V L} {s : ℕ}
    (hp : Computes p s) :
    ∃ T : RSTape K V, T.len ≤ s*rsCost (Fintype.card I) ∧
      ∀ i, T.Has (rsCoord (b.coord i) p) :=
  rsSimulate (fun i (q : MvPolynomial V L) => rsCoord (b.coord i) q)
    (fun i a => b.coord i a) (fun i j k => b.coord i (b j * b k))
    (fun i => rsCoord_X (b.coord i)) (fun i => rsCoord_C (b.coord i))
    (fun i => rsCoord_add (b.coord i)) (fun i => rsCoord_mul b (b.coord i)) hp

theorem rsSim_ok (b : Module.Basis I K L) : rsSimOK b (rsCost (Fintype.card I)) := by
  intro W p s hp i
  obtain ⟨T,hT,h⟩ := rsCoord_tape b hp
  exact T.computes (h i) hT

theorem RSTape.liftCircuit (t : RSTape L V) {p : MvPolynomial V K} {s : ℕ}
    (hp : Computes p s) : t.Builds s (fun T => T.Has (rsLift L p)) := by
  obtain ⟨l,hl,o,ho,he⟩ := hp
  have go (n : ℕ) (hn : n ≤ s) :
      t.Builds n (fun T => ∀ j < n, T.Has (rsLift L (l j))) := by
    induction n with
    | zero => exact ⟨t,fun _ h => h,by simp,by simp⟩
    | succ n ih =>
      obtain ⟨A,ka,la,ha⟩ := ih (by omega)
      have legal : rsLegal A.Has (rsLift L (l n)) := by
        rcases hl n (by omega) with ⟨v,hv⟩ | ⟨a,hc⟩ | ⟨i,hi,j,hj,hv⟩ | ⟨i,hi,j,hj,hv⟩
        · exact Or.inl ⟨v,by simp [hv,rsLift]⟩
        · exact Or.inr (Or.inl ⟨algebraMap K L a,by simp [hc,rsLift]⟩)
        · simpa only [hv,rsLift,map_add] using RSTape.legal_add (ha i hi) (ha j hj)
        · simpa only [hv,rsLift,map_mul] using RSTape.legal_mul (ha i hi) (ha j hj)
      obtain ⟨B,kb,lb,hb⟩ := A.atom legal
      refine ⟨B,fun _ h => kb _ (ka _ h),by omega,?_⟩
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
      · exact kb _ (ha _ h)
      · exact hb
  obtain ⟨T,kt,lt,ht⟩ := go s le_rfl
  exact ⟨T,kt,lt,he ▸ ht o ho⟩

theorem rsMix_ok : rsMixOK K L := by
  intro J W inst w p s hs
  classical
  let t : RSTape L W := .empty
  have B : t.Builds (1+Fintype.card J*((s+2)+1)) (fun T => T.Has (rsMix w p)) := by
    apply t.sumCells Finset.univ (fun i => C (w i) * rsLift L (p i)) (s+2)
    intro i _ U _
    obtain ⟨A,ka,la,ha⟩ := U.liftCircuit (hs i)
    obtain ⟨D,kd,ld,hd⟩ := A.atom (p := C (w i)) (Or.inr (Or.inl ⟨_,rfl⟩))
    obtain ⟨E,ke,le,he⟩ := D.atom (RSTape.legal_mul hd (kd _ ha))
    exact ⟨E,fun q h => ke _ (kd _ (ka q h)),by omega,he⟩
  obtain ⟨T,_,ht,hp⟩ := B
  apply T.computes hp
  simpa [t,RSTape.empty,Nat.add_assoc] using ht

variable {W : ℕ → Type} [∀ n, Fintype (W n)]

theorem rsCoord_vp (b : Module.Basis I K L) {c : ℕ} (H : rsSimOK b c)
    (p : ∀ n, MvPolynomial (W n) L) (hp : rsFam W p ∈ VP L) (i : I) :
    rsFam W (fun n => rsCoord (b.coord i) (p n)) ∈ VP K := by
  obtain ⟨a,ha⟩ := hp
  obtain ⟨B,hB⟩ := rsAbsorb a (c+1)
  refine ⟨B,fun n => ?_⟩
  obtain ⟨hv,hd,hs⟩ := ha n
  have h := hB n
  rw [Nat.add_mul, one_mul] at h
  refine ⟨hv.trans (by omega), (rsCoord_degree _ _).trans (hd.trans (by omega)), ?_⟩
  apply rsPad (H _ _ hs i)
  rw [Nat.mul_comm]
  omega

theorem rsMix_vp [Nonempty I] (H : rsMixOK K L) (w : I → L)
    (p : I → ∀ n, MvPolynomial (W n) K) (hp : ∀ i, rsFam W (p i) ∈ VP K) :
    rsFam W (fun n => rsMix w (fun i => p i n)) ∈ VP L := by
  classical
  choose a ha using hp
  obtain ⟨A,hA⟩ := rsCommon a
  let d := Fintype.card I
  obtain ⟨B,hB⟩ := rsAbsorb A (3*d+1)
  refine ⟨B,fun n => ?_⟩
  let S := n^A+A
  have hh : (3*d+1)*S+(3*d+1) ≤ n^B+B := hB n
  have hS : S ≤ n^B+B := by rw [Nat.add_mul,one_mul] at hh; omega
  have hcost : 1+d*(S+3) ≤ n^B+B := by
    have hds := Nat.mul_le_mul_right S (show d ≤ 3*d+1 by omega)
    rw [Nat.mul_add]
    omega
  let i := Classical.choice (inferInstance : Nonempty I)
  refine ⟨((ha i n).1.trans (hA i n)).trans hS, ?_, ?_⟩
  · exact (rsMix_degree _ _ S (fun j => (ha j n).2.1.trans (hA j n))).trans hS
  · exact rsPad (H w _ S (fun j => rsPad (ha j n).2.2 (hA j n))) hcost

theorem rsScaled_vp (H : rsMixOK K L) (a : L) (p : ∀ n, MvPolynomial (W n) K)
    (hp : rsFam W p ∈ VP K) : rsFam W (fun n => C a * rsLift L (p n)) ∈ VP L := by
  simpa only [rsMix, Fintype.sum_unique] using
    rsMix_vp H (fun _ : Unit => a) (fun _ : Unit => p) (fun _ => hp)

theorem rsCoord_vnp (b : Module.Basis I K L) {c : ℕ} (H : rsSimOK b c)
    (p : ∀ n, MvPolynomial (W n) L) (hp : rsFam W p ∈ VNP L) (i : I) :
    rsFam W (fun n => rsCoord (b.coord i) (p n)) ∈ VNP K := by
  obtain ⟨r,g,hg,he⟩ := hp
  refine ⟨r,fun n => rsCoord (b.coord i) (g n), rsCoord_vp b H g hg i,fun n => ?_⟩
  change rsCoord (b.coord i) (p n) = _
  rw [show p n = ∑ e, rsBits e (g n) from he n]
  exact rsCoord_boolean_sum b i (g n)

theorem rsScaled_vnp (H : rsMixOK K L) (a : L) (p : ∀ n, MvPolynomial (W n) K)
    (hp : rsFam W p ∈ VNP K) : rsFam W (fun n => C a * rsLift L (p n)) ∈ VNP L := by
  obtain ⟨r,g,hg,he⟩ := hp
  refine ⟨r,fun n => C a * rsLift L (g n), rsScaled_vp H a g hg,fun n => ?_⟩
  change C a * rsLift L (p n) = ∑ e, rsBits e (C a * rsLift L (g n))
  rw [show p n = ∑ e, rsBits e (g n) from he n]
  let f : MvPolynomial (W n) K →+* MvPolynomial (W n) L := MvPolynomial.map (algebraMap K L)
  calc
    _ = C a * (∑ e : Fin (r n) → Bool, f (rsBits e (g n))) :=
      congrArg (fun z : MvPolynomial (W n) L => C a * z)
        (_root_.map_sum f (fun e : Fin (r n) → Bool => rsBits e (g n)) Finset.univ)
    _ = _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ => (rsBits_scaled (V := W n) e a (g n)).symm

theorem rsTransfer [Nonempty I] (b : Module.Basis I K L) {c : ℕ}
    (S : rsSimOK b c) (M : rsMixOK K L) : VP L = VNP L ↔ VP K = VNP K := by
  classical
  constructor
  · intro h
    apply Set.Subset.antisymm (vp_subset_vnp K)
    intro f hf
    let i := Classical.choice (inferInstance : Nonempty I)
    have hl := rsScaled_vnp M (b i) f.poly hf
    rw [← h] at hl
    have hk := rsCoord_vp b S _ hl i
    simpa only [rsCoord_scaledLift, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same, map_one, one_mul, rsFam] using hk
  · intro h
    apply Set.Subset.antisymm (vp_subset_vnp L)
    intro f hf
    have H (i : I) := rsCoord_vnp b S f.poly hf i
    simp only [← h] at H
    have hm := rsMix_vp M (fun i => b i) (fun i n => rsCoord (b.coord i) (f.poly n)) H
    simpa only [rsMix_coords, rsFam] using hm

theorem collapse_iff_of_finite_basis [Nonempty I] (b : Module.Basis I K L) :
    VP L = VNP L ↔ VP K = VNP K :=
  rsTransfer b (rsSim_ok b) rsMix_ok

theorem collapse_iff_of_finite_extension (K L : Type) [Field K] [Field L]
    [Algebra K L] [Module.Finite K L] : VP L = VNP L ↔ VP K = VNP K := by
  letI : NeZero (Module.finrank K L) := ⟨Nat.ne_of_gt Module.finrank_pos⟩
  apply collapse_iff_of_finite_basis (I := Fin (Module.finrank K L))
  first
  | exact Module.finBasis K L
  | exact Module.Free.finBasis K L
  | exact (Module.Free.chooseBasis K L).reindex
      (Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis (Module.Free.chooseBasis K L)).symm)

end



end Problem
