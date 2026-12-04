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

namespace ML
noncomputable section

variable {F V : Type} [Field F] {r k : ℕ}

def bit (w : Fin r → Bool) : MvPolynomial (V ⊕ Fin r) F →ₐ[F] MvPolynomial V F :=
  aeval (Sum.elim X fun i => if w i then 1 else 0)

def factor (b : Bool) (i : Fin r) : MvPolynomial (V ⊕ Fin r) F :=
  if b then X (.inr i) else 1 - X (.inr i)

def table (f : (Fin r → Bool) → MvPolynomial V F) : MvPolynomial (V ⊕ Fin r) F :=
  ∑ e, rename Sum.inl (f e) * ∏ i, factor (e i) i

@[simp] theorem bit_lift (w : Fin r → Bool) (p : MvPolynomial V F) :
    bit w (rename Sum.inl p) = p := by
  induction p using MvPolynomial.induction_on <;> simp_all [bit]

def coord (S : Finset (Fin r)) (i : Fin r) : MvPolynomial (V ⊕ Fin r) F :=
  if i ∈ S then X (.inr i) else 1

def term (c : MvPolynomial V F) (S : Finset (Fin r)) : MvPolynomial (V ⊕ Fin r) F :=
  rename Sum.inl c * ∏ i, coord S i

def Multi (p : MvPolynomial (V ⊕ Fin r) F) : Prop :=
  ∃ c : Finset (Fin r) → MvPolynomial V F, p = ∑ S, term (c S) S

theorem interpolate_term (c : MvPolynomial V F) (S : Finset (Fin r)) :
    table (fun e => bit e (term c S)) = term c S := by
  classical
  let K (i : Fin r) (b : Bool) : MvPolynomial (V ⊕ Fin r) F :=
    (if i ∈ S then (if b then 1 else 0) else 1) * factor b i
  have hK (e : Fin r → Bool) (i : Fin r) :
      rename (Sum.inl : V → V ⊕ Fin r) (bit e (coord S i)) * factor (e i) i = K i (e i) := by
    by_cases hi : i ∈ S <;> cases he : e i <;> simp [bit, coord, K, hi, he]
  have hk (i : Fin r) : ∑ b : Bool, K i b = coord S i := by
    rw [show (Finset.univ : Finset Bool) = {false,true} by decide]
    by_cases hi : i ∈ S <;> simp [K, coord, factor, hi]
  have distribute : (∏ i, ∑ b : Bool, K i b) = ∑ e : Fin r → Bool, ∏ i, K i (e i) := by
    first | exact Fintype.prod_sum K | exact?
  calc
    table (fun e => bit e (term c S)) =
        ∑ e : Fin r → Bool, rename Sum.inl c * ∏ i, K i (e i) := by
      unfold table term
      apply Finset.sum_congr rfl
      intro e _
      simp only [map_mul, bit_lift, map_prod, mul_assoc, ← Finset.prod_mul_distrib, hK]
    _ = term c S := by rw [← Finset.mul_sum, ← distribute]; simp only [hk, term]

theorem table_sum {I : Type} (u : Finset I) (f : I → (Fin r → Bool) → MvPolynomial V F) :
    table (fun e => ∑ i ∈ u, f i e) = ∑ i ∈ u, table (f i) := by
  classical
  simp only [table, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem recover {p : MvPolynomial (V ⊕ Fin r) F} (h : Multi p) :
    table (fun e => bit e p) = p := by
  obtain ⟨c, rfl⟩ := h
  simp only [map_sum]
  rw [table_sum (f := fun S e => bit e (term (c S) S))]
  simp only [interpolate_term]

theorem bit_cost (w : Fin r → Bool) {p : MvPolynomial (V ⊕ Fin r) F} {s : ℕ}
    (h : Computes p s) : Computes (bit w p) s := by
  obtain ⟨l, hl, k, hk, hout⟩ := h
  refine ⟨fun i => bit w (l i), ?_, k, hk, congrArg (bit w) hout⟩
  intro i hi
  rcases hl i hi with ⟨v,hv⟩ | ⟨c,hc⟩ | ⟨a,ha,b,hb,he⟩ | ⟨a,ha,b,hb,he⟩
  · cases v with
    | inl v => exact Or.inl ⟨v, by simp [hv, bit]⟩
    | inr j =>
      cases hw : w j with
      | false => exact Or.inr (Or.inl ⟨0, by simp [hv, bit, hw]⟩)
      | true => exact Or.inr (Or.inl ⟨1, by simp [hv, bit, hw]⟩)
  · exact Or.inr (Or.inl ⟨c, by simp [hc, bit]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨a,ha,b,hb,by simp [he]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a,ha,b,hb,by simp [he]⟩))

private def Good (l : ℕ → MvPolynomial V F) (i : ℕ) (p : MvPolynomial V F) : Prop :=
  (∃ v, p = X v) ∨ (∃ c, p = C c) ∨
    (∃ a < i, ∃ b < i, p = l a + l b) ∨ (∃ a < i, ∃ b < i, p = l a * l b)

private theorem move {l m : ℕ → MvPolynomial V F} {i j p}
    (h : Good l i p) (hcopy : ∀ a < i, ∃ b < j, m b = l a) : Good m j p := by
  rcases h with hv | hc | ⟨a, ha, b, hb, he⟩ | ⟨a, ha, b, hb, he⟩
  · exact Or.inl hv
  · exact Or.inr (Or.inl hc)
  · obtain ⟨a', ha', ea⟩ := hcopy a ha
    obtain ⟨b', hb', eb⟩ := hcopy b hb
    exact Or.inr (Or.inr (Or.inl ⟨a', ha', b', hb', by simpa [ea, eb] using he⟩))
  · obtain ⟨a', ha', ea⟩ := hcopy a ha
    obtain ⟨b', hb', eb⟩ := hcopy b hb
    exact Or.inr (Or.inr (Or.inr ⟨a', ha', b', hb', by simpa [ea, eb] using he⟩))

theorem join {p q : MvPolynomial V F} {s t : ℕ} (hp : Computes p s) (hq : Computes q t)
    (z : MvPolynomial V F) (hz : z = p+q ∨ z = p*q) : Computes z (s+t+1) := by
  obtain ⟨l, hl, a, ha, ea⟩ := hp
  obtain ⟨m, hm, b, hb, eb⟩ := hq
  let L := fun i => if i < s then l i else if i < s+t then m (i-s) else z
  have left (i) (hi : i < s) : L i = l i := by simp [L, hi]
  have right (i) (hi : i < t) : L (s+i) = m i := by
    simp [L, show ¬ s+i < s by omega, show s+i < s+t by omega]
  have last : L (s+t) = z := by simp [L, show ¬ s+t < s by omega]
  refine ⟨L, ?_, s+t, by omega, last⟩
  intro i hi
  change Good L i (L i)
  by_cases h : i < s
  · rw [left i h]
    exact move (hl i h) fun j hj => ⟨j, hj, left j (hj.trans h)⟩
  by_cases k : i < s+t
  · have eqn : s+(i-s) = i := by omega
    rw [← eqn, right _ (by omega)]
    apply move (hm (i-s) (by omega))
    intro j hj
    exact ⟨s+j, by omega, right j (by omega)⟩
  · have eqn : i = s+t := by omega
    subst i
    rw [last]
    rcases hz with h | h
    · exact Or.inr (Or.inr (Or.inl ⟨a, by omega, s+b, by omega, by rw [left a ha, right b hb, ea, eb, h]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨a, by omega, s+b, by omega, by rw [left a ha, right b hb, ea, eb, h]⟩))

theorem sum_cost {I : Type} (u : Finset I) (p : I → MvPolynomial V F) (s : ℕ)
    (h : ∀ i ∈ u, Computes (p i) s) : Computes (∑ i ∈ u, p i) (u.card*(s+1)+1) := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    have hz : Computes (C (0:F) : MvPolynomial V F) 1 :=
      ⟨_, fun _ _ => Or.inr (Or.inl ⟨0,rfl⟩), 0, by decide, rfl⟩
    simpa using hz
  | @insert i u hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul]
    have hm := join (h i (by simp)) (ih fun j hj => h j (by simp [hj])) _ (Or.inl rfl)
    convert hm using 1 <;> omega

theorem conditioned_of_decode
    (dec : ∀ {s : ℕ} (f : (Fin r → Bool) → MvPolynomial V F),
      Computes (table f) s → Computes (∑ e, f e) (s*((r+1)*(2*(r+1)+1))+2))
    {p : MvPolynomial ((V ⊕ Fin r) ⊕ Fin k) F} {s : ℕ}
    (hp : Computes p s) (hm : ∀ b : Fin k → Bool, Multi (bit b p)) :
    Computes (∑ b : Fin k → Bool, ∑ e : Fin r → Bool, bit e (bit b p))
      (2^k * (s*((r+1)*(2*(r+1)+1))+3)+1) := by
  classical
  have branch (b : Fin k → Bool) :
      Computes (∑ e : Fin r → Bool, bit e (bit b p)) (s*((r+1)*(2*(r+1)+1))+2) := by
    apply dec
    rw [recover (hm b)]
    exact bit_cost b hp
  simpa using sum_cost Finset.univ _ _ (fun b _ => branch b)

end
end ML



end Problem
