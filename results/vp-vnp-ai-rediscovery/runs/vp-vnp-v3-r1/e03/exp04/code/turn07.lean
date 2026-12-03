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

section Bank
variable {R V : Type} [CommSemiring R]

inductive Ready (S : Set (MvPolynomial V R)) : MvPolynomial V R → Prop
  | var (v : V) : Ready S (X v)
  | con (a : R) : Ready S (C a)
  | plus {p q} : p ∈ S → q ∈ S → Ready S (p + q)
  | times {p q} : p ∈ S → q ∈ S → Ready S (p * q)

theorem Ready.enlarge {S T : Set (MvPolynomial V R)} (h : S ⊆ T)
    {p} (hp : Ready S p) : Ready T p := by
  cases hp with
  | var v => exact .var v
  | con a => exact .con a
  | plus hp hq => exact .plus (h hp) (h hq)
  | times hp hq => exact .times (h hp) (h hq)

structure GateBank (V R : Type) [CommSemiring R] where
  size : ℕ
  line : ℕ → MvPolynomial V R
  legal : ∀ k < size, Ready {p | ∃ j < k, line j = p} (line k)

namespace GateBank

def seen (b : GateBank V R) : Set (MvPolynomial V R) :=
  {p | ∃ j < b.size, b.line j = p}

def empty : GateBank V R := ⟨0, fun _ => 0, by simp⟩

def push (b : GateBank V R) (p : MvPolynomial V R) (h : Ready b.seen p) : GateBank V R where
  size := b.size + 1
  line := fun j => if j < b.size then b.line j else p
  legal := by
    intro k hk
    by_cases hlt : k < b.size
    · rw [if_pos hlt]
      apply (b.legal k hlt).enlarge
      rintro q ⟨j, hj, he⟩
      exact ⟨j, hj, by simpa [hj.trans hlt] using he⟩
    · have heq : k = b.size := by omega
      subst k
      simp only [lt_irrefl, if_false]
      apply h.enlarge
      rintro q ⟨j, hj, he⟩
      exact ⟨j, hj, by simpa [hj] using he⟩

def Grow (b : GateBank V R) (fuel : ℕ) (Q : GateBank V R → Prop) : Prop :=
  ∃ c : GateBank V R, c.size ≤ b.size + fuel ∧ b.seen ⊆ c.seen ∧ Q c

theorem grow_one (b : GateBank V R) {p : MvPolynomial V R} (h : Ready b.seen p) :
    b.Grow 1 (fun c => p ∈ c.seen) := by
  refine ⟨b.push p h, le_rfl, ?_, b.size, Nat.lt_succ_self _, ?_⟩
  · rintro q ⟨j, hj, he⟩
    exact ⟨j, Nat.lt_succ_of_lt hj, by simpa [push, hj] using he⟩
  · simp [push]

theorem computes_seen (b : GateBank V R) {p : MvPolynomial V R} {s : ℕ}
    (hs : b.size ≤ s) (hp : p ∈ b.seen) : Computes p s := by
  obtain ⟨i, hi, he⟩ := hp
  let l := fun j => if j < b.size then b.line j else C (0 : R)
  refine ⟨l, ?_, i, hi.trans_le hs, by simpa [l, hi] using he⟩
  intro k hk
  by_cases h : k < b.size
  · simp only [l, if_pos h]
    have hready := b.legal k h
    generalize hval : b.line k = q at hready ⊢
    cases hready with
    | var v => exact Or.inl ⟨v, rfl⟩
    | con c => exact Or.inr (Or.inl ⟨c, rfl⟩)
    | plus ha hb =>
      obtain ⟨i, hi, rfl⟩ := ha
      obtain ⟨j, hj, rfl⟩ := hb
      exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simp [hi.trans h, hj.trans h]⟩))
    | times ha hb =>
      obtain ⟨i, hi, rfl⟩ := ha
      obtain ⟨j, hj, rfl⟩ := hb
      exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simp [hi.trans h, hj.trans h]⟩))
  · exact Or.inr (Or.inl ⟨0, by simp [l, h]⟩)

end GateBank
end Bank

def quadScalar (F : Type) {E : Type} [Field F] [Field E] [Algebra F E]
    (w : E) (t : F × F) : E := algebraMap F E t.1 + w * algebraMap F E t.2

section Quad
variable {F E V : Type} [Field F] [Field E] [Algebra F E]

def quadVal (w : E) (a b : MvPolynomial V F) : MvPolynomial V E :=
  map (algebraMap F E) a + C w * map (algebraMap F E) b

def QuadHas (w : E) (c : GateBank V F) (p : MvPolynomial V E) : Prop :=
  ∃ a ∈ c.seen, ∃ b ∈ c.seen, quadVal w a b = p

theorem QuadHas.mono {w : E} {c t : GateBank V F} {p : MvPolynomial V E}
    (hp : QuadHas w c p) (h : c.seen ⊆ t.seen) : QuadHas w t p := by
  obtain ⟨a,ha,b,hb,he⟩ := hp
  exact ⟨a,h ha,b,h hb,he⟩

theorem quadVal_mul (w : E) (hw : w*w = w+1) (a b c d : MvPolynomial V F) :
    quadVal w a b * quadVal w c d = quadVal w (a*c+b*d) (a*d+b*c+b*d) := by
  let φ := map (algebraMap F E) (σ := V)
  have hc : (C w : MvPolynomial V E) * C w = C w + 1 := by
    rw [← map_mul, hw, map_add, map_one]
  calc
    _ = φ a * φ c + (C w * C w) * (φ b * φ d) + C w * (φ a * φ d + φ b * φ c) := by
      change (φ a + C w * φ b) * (φ c + C w * φ d) = _
      ring
    _ = _ := by rw [hc]; simp only [φ,quadVal,map_add,map_mul]; ring

theorem quad_step (w : E) (hw : w*w = w+1) (sur : Function.Surjective (quadScalar F w))
    (c : GateBank V F) (S : Set (MvPolynomial V E)) (hs : ∀ p ∈ S, QuadHas w c p)
    (p : MvPolynomial V E) (hp : Ready S p) :
    c.Grow 7 (fun t => QuadHas w t p) := by
  cases hp with
  | var v =>
    obtain ⟨t,ht,hct,hx⟩ := c.grow_one (.var v)
    obtain ⟨u,hu,htu,hz⟩ := t.grow_one (.con 0)
    refine ⟨u,by omega,hct.trans htu,_,htu hx,_,hz,?_⟩
    simp [quadVal]
  | con z =>
    obtain ⟨⟨a,b⟩,he⟩ := sur z
    obtain ⟨t,ht,hct,ha⟩ := c.grow_one (.con a)
    obtain ⟨u,hu,htu,hb⟩ := t.grow_one (.con b)
    refine ⟨u,by omega,hct.trans htu,_,htu ha,_,hb,?_⟩
    calc
      _ = C (quadScalar F w (a,b)) := by simp [quadVal,quadScalar]
      _ = _ := congrArg C he
  | plus hp hq =>
    obtain ⟨a,ha,b,hb,ep⟩ := hs _ hp
    obtain ⟨u,hu,v,hv,eq'⟩ := hs _ hq
    obtain ⟨t,ht,hct,hau⟩ := c.grow_one (.plus ha hu)
    obtain ⟨z,hz,htz,hbv⟩ := t.grow_one (.plus (hct hb) (hct hv))
    refine ⟨z,by omega,hct.trans htz,_,htz hau,_,hbv,?_⟩
    rw [← ep, ← eq']
    simp only [quadVal,map_add]
    ring
  | times hp hq =>
    obtain ⟨a,ha,b,hb,ep⟩ := hs _ hp
    obtain ⟨u,hu,v,hv,eq'⟩ := hs _ hq
    obtain ⟨t1,s1,h01,hau⟩ := c.grow_one (.times ha hu)
    obtain ⟨t2,s2,h12,hbv⟩ := t1.grow_one (.times (h01 hb) (h01 hv))
    obtain ⟨t3,s3,h23,hfirst⟩ := t2.grow_one (.plus (h12 hau) hbv)
    have h03 := h01.trans (h12.trans h23)
    obtain ⟨t4,s4,h34,hav⟩ := t3.grow_one (.times (h03 ha) (h03 hv))
    obtain ⟨t5,s5,h45,hbu⟩ := t4.grow_one (.times (h34 (h03 hb)) (h34 (h03 hu)))
    obtain ⟨t6,s6,h56,hmid⟩ := t5.grow_one (.plus (h45 hav) hbu)
    have h36 := h34.trans (h45.trans h56)
    obtain ⟨t7,s7,h67,hsecond⟩ := t6.grow_one (.plus hmid (h36 (h23 hbv)))
    have h37 := h36.trans h67
    refine ⟨t7,by omega,h03.trans h37,_,h37 hfirst,_,hsecond,?_⟩
    rw [← ep, ← eq']
    exact (quadVal_mul w hw a b u v).symm

theorem quad_simulation (w : E) (hw : w*w = w+1) (sur : Function.Surjective (quadScalar F w))
    {p : MvPolynomial V E} {s : ℕ} (hp : Computes p s) :
    ∃ c : GateBank V F, c.size ≤ 7*s ∧ QuadHas w c p := by
  obtain ⟨l,hl,o,ho,rfl⟩ := hp
  have hr (k : ℕ) (hk : k < s) : Ready {p | ∃ j < k, l j = p} (l k) := by
    rcases hl k hk with ⟨v,h⟩ | ⟨a,h⟩ | ⟨i,hi,j,hj,h⟩ | ⟨i,hi,j,hj,h⟩
    · rw [h]; exact .var _
    · rw [h]; exact .con _
    · rw [h]; exact .plus ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩
    · rw [h]; exact .times ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩
  have aux (k : ℕ) : k ≤ s → ∃ c : GateBank V F, c.size ≤ 7*k ∧
      ∀ j < k, QuadHas w c (l j) := by
    induction k with
    | zero => exact fun _ => ⟨GateBank.empty,by simp [GateBank.empty],by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨c,hc,hall⟩ := ih (by omega)
      obtain ⟨t,ht,hct,hnew⟩ := quad_step w hw sur c _
        (by rintro _ ⟨j,hj,rfl⟩; exact hall j hj) _ (hr k hk)
      refine ⟨t,by rw [Nat.mul_succ]; omega,?_⟩
      intro j hj
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
      · exact (hall j h).mono hct
      · exact hnew
  obtain ⟨c,hc,hall⟩ := aux s le_rfl
  exact ⟨c,hc,hall o ho⟩

theorem quad_descend (w : E) (hw : w*w = w+1) (bij : Function.Bijective (quadScalar F w))
    {p : MvPolynomial V F} {s : ℕ} (hp : Computes (map (algebraMap F E) p) s) :
    Computes p (7*s) := by
  obtain ⟨c,hc,a,ha,b,hb,he⟩ := quad_simulation w hw bij.2 hp
  have hh : a = p := by
    apply MvPolynomial.ext
    intro m
    have h : quadScalar F w (a.coeff m, b.coeff m) = quadScalar F w (p.coeff m, 0) := by
      simpa [quadVal,quadScalar,coeff_C_mul,coeff_map] using
        congrArg (fun q : MvPolynomial V E => q.coeff m) he
    exact congrArg Prod.fst (bij.1 h)
  exact hh ▸ c.computes_seen hc ha

end Quad

theorem fourElement_basis (E : Type) [Field E] [Fintype E] [Algebra (ZMod 2) E]
    (hc : Fintype.card E = 4) :
    ∃ w : E, w*w = w+1 ∧ Function.Bijective (quadScalar (ZMod 2) w) := by
  classical
  let φ := algebraMap (ZMod 2) E
  have hns : ¬ Function.Surjective φ := by
    intro h
    have hh := Fintype.card_le_of_surjective φ h
    simp [hc,ZMod.card] at hh
  obtain ⟨w,hw⟩ := Classical.not_forall.mp hns
  have hw0 : w ≠ 0 := fun h => hw ⟨0,by simpa [φ] using h.symm⟩
  have hw1 : w ≠ 1 := fun h => hw ⟨1,by simpa [φ] using h.symm⟩
  have inj : Function.Injective (quadScalar (ZMod 2) w) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ hab
    change φ a + w * φ b = φ c + w * φ d at hab
    by_cases h : d=b
    · subst d
      exact Prod.ext (φ.injective (add_right_cancel hab)) rfl
    · exfalso
      apply hw
      refine ⟨(a-c)/(d-b),?_⟩
      have hne : φ (d-b) ≠ 0 :=
        fun z => h (sub_eq_zero.mp (φ.injective (z.trans (map_zero φ).symm)))
      rw [map_div₀, div_eq_iff hne, map_sub, map_sub]
      linear_combination hab
  refine ⟨w,?_,inj,?_⟩
  · have h4 : w^4 = w := by simpa only [hc] using FiniteField.pow_card w
    have hprod : w*(w-1)*(w^2+w+1) = 0 := by linear_combination h4
    have hq := (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero hw0 (sub_ne_zero.mpr hw1))
    have h2 : (2 : E) = 0 := by
      simpa using congrArg φ (show (2 : ZMod 2) = 0 by decide)
    linear_combination hq - (w+1)*h2
  · have hu : Finset.univ.image (quadScalar (ZMod 2) w) = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_image_of_injective _ inj]
      simp [hc,ZMod.card]
    intro z
    have hz : z ∈ Finset.univ.image (quadScalar (ZMod 2) w) := by rw [hu]; exact Finset.mem_univ z
    obtain ⟨x,_,hx⟩ := Finset.mem_image.mp hz
    exact ⟨x,hx⟩

theorem fourElement_simulation (E : Type) [Field E] [Fintype E] [Algebra (ZMod 2) E]
    (hc : Fintype.card E = 4) :
    ∃ w : E, Function.Bijective (quadScalar (ZMod 2) w) ∧
      ∀ (V : Type) (p : MvPolynomial V E) (s : ℕ), Computes p s →
        ∃ c : GateBank V (ZMod 2), c.size ≤ 7*s ∧ QuadHas w c p := by
  obtain ⟨w,hw,hb⟩ := fourElement_basis E hc
  exact ⟨w,hb,fun _ _ _ hp => quad_simulation w hw hb.2 hp⟩

theorem computes_F4_descend (E : Type) [Field E] [Fintype E] [Algebra (ZMod 2) E]
    (hc : Fintype.card E = 4) {V : Type} {p : MvPolynomial V (ZMod 2)} {s : ℕ}
    (hp : Computes (map (algebraMap (ZMod 2) E) p) s) : Computes p (7*s) := by
  obtain ⟨w,hw,hb⟩ := fourElement_basis E hc
  exact quad_descend w hw hb hp

end



end Problem
