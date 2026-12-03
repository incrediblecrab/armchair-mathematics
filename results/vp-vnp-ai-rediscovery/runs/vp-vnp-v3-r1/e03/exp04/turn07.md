```lean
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
```
