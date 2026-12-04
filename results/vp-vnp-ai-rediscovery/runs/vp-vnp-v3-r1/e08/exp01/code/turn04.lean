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

private def wfStep {R V : Type} [CommSemiring R]
    (l : ℕ → MvPolynomial V R) (k : ℕ) : Prop :=
  (∃ v : V, l k = X v) ∨ (∃ a : R, l k = C a) ∨
    (∃ i < k, ∃ j < k, l k = l i + l j) ∨ (∃ i < k, ∃ j < k, l k = l i * l j)

private theorem wfStep_copy {R V : Type} [CommSemiring R]
    {l u : ℕ → MvPolynomial V R} {idx : ℕ → ℕ} {s k : ℕ}
    (hidx : StrictMono idx) (hu : ∀ i < s, u (idx i) = l i)
    (hk : k < s) (h : wfStep l k) : wfStep u (idx k) := by
  unfold wfStep at *
  rw [hu k hk]
  rcases h with hx | hc | ⟨i, hi, j, hj, he⟩ | ⟨i, hi, j, hj, he⟩
  · exact Or.inl hx
  · exact Or.inr (.inl hc)
  · exact Or.inr (.inr (.inl ⟨idx i, hidx hi, idx j, hidx hj, by
      rwa [hu i (hi.trans hk), hu j (hj.trans hk)]⟩))
  · exact Or.inr (.inr (.inr ⟨idx i, hidx hi, idx j, hidx hj, by
      rwa [hu i (hi.trans hk), hu j (hj.trans hk)]⟩))

theorem wf_computes_mono {R V : Type} [CommSemiring R]
    {p : MvPolynomial V R} {s t : ℕ} (hst : s ≤ t) (hp : Computes p s) :
    Computes p t := by
  obtain ⟨l, hl, k, hk, hout⟩ := hp
  let u : ℕ → MvPolynomial V R := fun i => if i < s then l i else C 0
  have hu (i : ℕ) (hi : i < s) : u i = l i := by simp [u, hi]
  refine ⟨u, ?_, k, hk.trans_le hst, (hu k hk).trans hout⟩
  intro i _
  by_cases hi : i < s
  · exact wfStep_copy (idx := id) strictMono_id hu hi (hl i hi)
  · exact Or.inr (.inl ⟨0, by simp [u, hi]⟩)

theorem wf_computes_add {R V : Type} [CommSemiring R]
    {p q : MvPolynomial V R} {s t : ℕ} (hp : Computes p s) (hq : Computes q t) :
    Computes (p + q) (s + t + 1) := by
  obtain ⟨l, hl, a, ha, houta⟩ := hp
  obtain ⟨v, hv, b, hb, houtb⟩ := hq
  let u : ℕ → MvPolynomial V R := fun i =>
    if i < s then l i else if i < s + t then v (i - s) else p + q
  have hL (i : ℕ) (hi : i < s) : u i = l i := by simp [u, hi]
  have hR (i : ℕ) (hi : i < t) : u (s + i) = v i := by
    have hn : ¬s + i < s := by omega
    have hy : s + i < s + t := by omega
    simp [u, hn, hy]
  have hlast : u (s + t) = p + q := by
    have hn : ¬s + t < s := by omega
    simp [u, hn]
  refine ⟨u, ?_, s + t, by omega, hlast⟩
  intro k hk
  change wfStep u k
  by_cases hks : k < s
  · exact wfStep_copy (idx := id) strictMono_id hL hks (hl k hks)
  · by_cases hkt : k < s + t
    · have hsub : k - s < t := by omega
      have hshift : StrictMono (fun i : ℕ => s + i) :=
        fun _ _ hij => Nat.add_lt_add_left hij s
      have h := wfStep_copy hshift hR hsub (hv (k - s) hsub)
      exact (show s + (k - s) = k by omega) ▸ h
    · have heq : k = s + t := by omega
      subst k
      exact Or.inr (.inr (.inl ⟨a, by omega, s + b, by omega, by
        rw [hlast, hL a ha, hR b hb, houta, houtb]⟩))

theorem wf_computes_plug {R V : Type} [CommSemiring R] {r m : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) R) (e : Fin r → Bool) (hp : Computes p m) :
    Computes (aeval (Sum.elim (X : V → MvPolynomial V R)
      (fun i => if e i then 1 else 0)) p) m := by
  let φ : MvPolynomial (V ⊕ Fin r) R →ₐ[R] MvPolynomial V R :=
    aeval (Sum.elim X fun i => if e i then 1 else 0)
  change Computes (φ p) m
  obtain ⟨l, hl, k, hk, hout⟩ := hp
  refine ⟨fun i => φ (l i), ?_, k, hk, congrArg (fun z => φ z) hout⟩
  intro t ht
  rcases hl t ht with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨i, hi, j, hj, he⟩ | ⟨i, hi, j, hj, he⟩
  · cases v with
    | inl v => exact Or.inl ⟨v, by simp [hv, φ]⟩
    | inr i =>
      refine Or.inr (.inl ⟨if e i then (1 : R) else 0, ?_⟩)
      cases h : e i <;> simp [hv, φ, h]
  · exact Or.inr (.inl ⟨c, by simp [hc, φ]⟩)
  · exact Or.inr (.inr (.inl ⟨i, hi, j, hj, by simp [he]⟩))
  · exact Or.inr (.inr (.inr ⟨i, hi, j, hj, by simp [he]⟩))

theorem wf_computes_sum {R V I : Type} [CommSemiring R]
    (p : I → MvPolynomial V R) (S : Finset I) {m : ℕ}
    (hp : ∀ i ∈ S, Computes (p i) m) (hne : S.Nonempty) :
    Computes (∑ i ∈ S, p i) (S.card * (m + 1)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at hne
  | @insert a S ha ih =>
    have hpa : Computes (p a) m := hp a (by simp)
    by_cases hS : S.Nonempty
    · have hs := ih (fun i hi => hp i (by simp [hi])) hS
      have hb : m + S.card * (m + 1) + 1 = (insert a S).card * (m + 1) := by
        simp [ha, Nat.succ_mul]; omega
      rw [Finset.sum_insert ha, ← hb]
      exact wf_computes_add hpa hs
    · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      subst S
      simpa using wf_computes_mono (Nat.le_succ m) hpa

noncomputable def wfBitSum {R V : Type} [CommSemiring R] {r : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) R) : MvPolynomial V R :=
  ∑ e : Fin r → Bool, aeval (Sum.elim X fun i => if e i then 1 else 0) p

theorem wf_computes_bits {R V : Type} [CommSemiring R] {r m : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) R) (hp : Computes p m) :
    Computes (wfBitSum p) (2 ^ r * (m + 1)) := by
  classical
  let v (e : Fin r → Bool) : MvPolynomial V R :=
    aeval (Sum.elim X fun i => if e i then 1 else 0) p
  have h := wf_computes_sum v Finset.univ (m := m)
    (fun e _ => wf_computes_plug p e hp) Finset.univ_nonempty
  simpa [v, wfBitSum, Fintype.card_fun] using h

structure WFVerifier (F : Type) [Field F] (m : ℕ) where
  v : ℕ
  r : ℕ
  p : MvPolynomial (Fin v ⊕ Fin r) F
  vars_le : v + r ≤ m
  deg_le : p.totalDegree ≤ m
  comp : Computes p m

def WFGood (F : Type) [Field F] (m s : ℕ) : Prop :=
  ∀ c : WFVerifier F m, Computes (wfBitSum c.p) s

theorem wf_good_some (F : Type) [Field F] (m : ℕ) : ∃ s, WFGood F m s := by
  refine ⟨2 ^ m * (m + 1), fun c => ?_⟩
  have hv := c.vars_le
  have hr : c.r ≤ m := by omega
  apply wf_computes_mono _ (wf_computes_bits c.p c.comp)
  gcongr

noncomputable def W (F : Type) [Field F] (m : ℕ) : ℕ := by
  classical
  exact Nat.find (wf_good_some F m)

theorem wf_W_le_iff (F : Type) [Field F] (m s : ℕ) :
    W F m ≤ s ↔ WFGood F m s := by
  classical
  constructor
  · intro hs c
    have h : WFGood F m (W F m) := Nat.find_spec (wf_good_some F m)
    exact wf_computes_mono hs (h c)
  · exact Nat.find_min' (wf_good_some F m)

theorem wf_W_empty (F : Type) [Field F] (m : ℕ) (he : ¬ Nonempty (WFVerifier F m)) :
    W F m = 0 := by
  have h := (wf_W_le_iff F m 0).2 (fun c => (he ⟨c⟩).elim)
  omega

theorem wf_W_zero (F : Type) [Field F] : W F 0 = 0 := by
  apply wf_W_empty
  rintro ⟨d⟩
  obtain ⟨_, _, k, hk, _⟩ := d.comp
  exact Nat.not_lt_zero k hk

theorem wf_W_attained (F : Type) [Field F] (m : ℕ) (hn : Nonempty (WFVerifier F m)) :
    ∃ c : WFVerifier F m, ∀ s, Computes (wfBitSum c.p) s → W F m ≤ s := by
  classical
  by_cases hz : W F m = 0
  · exact ⟨Classical.choice hn, fun s _ => hz ▸ Nat.zero_le s⟩
  have hfail : ¬ WFGood F m (W F m - 1) := by
    intro h
    have := (wf_W_le_iff F m _).2 h
    omega
  unfold WFGood at hfail
  obtain ⟨c, hc⟩ := Classical.not_forall.mp hfail
  refine ⟨c, fun s hs => ?_⟩
  by_contra h
  exact hc (wf_computes_mono (by omega) hs)

private noncomputable def wfDummy (F : Type) [Field F] (n : ℕ) :
    WFVerifier F (n + 1) where
  v := 0
  r := 0
  p := 0
  vars_le := by omega
  deg_le := by simp
  comp := by
    exact ⟨fun _ => 0, fun _ _ => Or.inr (.inl ⟨0, by simp⟩), 0, by omega, rfl⟩

theorem wf_profile_of_collapse (F : Type) [Field F] (hcoll : VNP F ⊆ VP F) :
    ∃ a : ℕ, ∀ m, W F m ≤ m ^ a + a := by
  classical
  have ha (n : ℕ) := wf_W_attained F (n + 1) ⟨wfDummy F n⟩
  choose c hc using ha
  let f : Family F :=
    { vars := fun n => Fin (c n).v, poly := fun n => wfBitSum (c n).p }
  have hf : f ∈ VNP F := by
    refine ⟨fun n => (c n).r, fun n => (c n).p, ?_, fun _ => rfl⟩
    refine ⟨1, fun n => ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · change Fintype.card (Fin (c n).v ⊕ Fin (c n).r) ≤ n ^ 1 + 1
      simpa only [Fintype.card_sum, Fintype.card_fin, pow_one] using (c n).vars_le
    · simpa only [pow_one] using (c n).deg_le
    · simpa only [pow_one] using (c n).comp
  obtain ⟨a, hh⟩ := hcoll hf
  refine ⟨a, fun m => ?_⟩
  cases m with
  | zero =>
    rw [wf_W_zero]
    exact Nat.zero_le _
  | succ n =>
    calc
      W F (n + 1) ≤ n ^ a + a := hc n _ (hh n).2.2
      _ ≤ (n + 1) ^ a + a := by gcongr; omega

private theorem wf_deg_prod {R V I : Type} [CommSemiring R]
    (s : Finset I) (q : I → MvPolynomial V R) :
    (∏ i ∈ s, q i).totalDegree ≤ ∑ i ∈ s, (q i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

theorem wf_degree_subst {F V U : Type} [Field F]
    (f : V → MvPolynomial U F) (hf : ∀ i, (f i).totalDegree ≤ 1)
    (p : MvPolynomial V F) : (aeval f p).totalDegree ≤ p.totalDegree := by
  classical
  have hmon (d : V →₀ ℕ) (c : F) :
      (aeval f (monomial d c)).totalDegree ≤ d.sum (fun _ n => n) := by
    rw [aeval_monomial]
    calc
      _ ≤ ((algebraMap F (MvPolynomial U F)) c).totalDegree +
          (d.prod fun i n => f i ^ n).totalDegree := MvPolynomial.totalDegree_mul _ _
      _ = (∏ i ∈ d.support, f i ^ d i).totalDegree := by
        change (C c : MvPolynomial U F).totalDegree + _ = _
        simp [Finsupp.prod]
      _ ≤ ∑ i ∈ d.support, (f i ^ d i).totalDegree := wf_deg_prod _ _
      _ ≤ ∑ i ∈ d.support, d i := by
        apply Finset.sum_le_sum
        intro i _
        exact (MvPolynomial.totalDegree_pow _ _).trans
          (by simpa using Nat.mul_le_mul_left (d i) (hf i))
      _ = _ := rfl
  have he : aeval f p = ∑ d ∈ p.support, aeval f (monomial d (p.coeff d)) := by
    rw [← map_sum]
    exact congrArg (fun z => aeval f z) p.as_sum
  rw [he]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
  intro d hd
  exact (hmon d _).trans (MvPolynomial.le_totalDegree hd)

theorem wf_degree_bits {F V : Type} [Field F] {r : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) F) : (wfBitSum p).totalDegree ≤ p.totalDegree := by
  classical
  unfold wfBitSum
  apply (MvPolynomial.totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro e _
  apply wf_degree_subst
  rintro (v | i)
  · simp
  · cases h : e i <;> simp [h]

theorem wfBitSum_rename {F V U : Type} [Field F] {r : ℕ}
    (h : V → U) (p : MvPolynomial (V ⊕ Fin r) F) :
    wfBitSum (rename (Sum.map h (id : Fin r → Fin r)) p) = rename h (wfBitSum p) := by
  classical
  unfold wfBitSum
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro e _
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp]
    cases i with
    | inl v => simp
    | inr j => cases he : e j <;> simp [he]

theorem wf_budget_dom (b k : ℕ) : ∃ a : ℕ, ∀ n : ℕ,
    n ^ b + b ≤ n ^ a + a ∧ (n ^ b + b) ^ k + k ≤ n ^ a + a := by
  let a := (b + 1) * k + (b + 1) + k + (b + 1) ^ k
  have hba : b + 1 ≤ a := by dsimp [a]; omega
  have hka : k ≤ a := by dsimp [a]; omega
  have hbig : (b + 1) ^ k + k ≤ a := by dsimp [a]; omega
  have hprod : (b + 1) * k ≤ a := by dsimp [a]; omega
  refine ⟨a, fun n => ?_⟩
  by_cases hn : n ≤ 1
  · have hn' := Nat.pow_le_pow_left hn b
    rw [one_pow] at hn'
    have hsmall : n ^ b + b ≤ b + 1 := by omega
    have hsmall' := Nat.pow_le_pow_left hsmall k
    omega
  · have hpos : 0 < n := by omega
    have h2 : 2 ≤ n := by omega
    have hbn : b ≤ n ^ b :=
      (Nat.le_of_lt (Nat.lt_two_pow_self (n := b))).trans (Nat.pow_le_pow_left h2 b)
    have hBn : n ^ b + b ≤ n ^ (b + 1) := calc
      _ ≤ n ^ b * 2 := by omega
      _ ≤ n ^ b * n := Nat.mul_le_mul_left _ h2
      _ = _ := (pow_succ n b).symm
    constructor
    · exact Nat.add_le_add (Nat.pow_le_pow_right hpos (by omega : b ≤ a)) (by omega)
    · apply Nat.add_le_add _ hka
      calc
        _ ≤ (n ^ (b + 1)) ^ k := Nat.pow_le_pow_left hBn k
        _ = n ^ ((b + 1) * k) := (pow_mul _ _ _).symm
        _ ≤ n ^ a := Nat.pow_le_pow_right hpos hprod

theorem wf_collapse_of_profile (F : Type) [Field F] (k : ℕ)
    (hw : ∀ m, W F m ≤ m ^ k + k) : VNP F ⊆ VP F := by
  classical
  rintro f ⟨r, g, ⟨b, hb⟩, he⟩
  obtain ⟨a, ha⟩ := wf_budget_dom b k
  refine ⟨a, fun n => ?_⟩
  obtain ⟨hv, hd, hc⟩ := hb n
  change Fintype.card (f.vars n ⊕ Fin (r n)) ≤ n ^ b + b at hv
  rw [Fintype.card_sum, Fintype.card_fin] at hv
  let m := n ^ b + b
  let iso := Fintype.equivFin (f.vars n)
  let c : WFVerifier F m :=
    { v := Fintype.card (f.vars n)
      r := r n
      p := rename (Sum.map (⇑iso) id) (g n)
      vars_le := hv
      deg_le := (MvPolynomial.totalDegree_rename_le _ _).trans hd
      comp := computes_rename _ hc }
  have ho : f.poly n = wfBitSum (g n) := he n
  rw [ho]
  refine ⟨(Nat.le_add_right _ _).trans (hv.trans (ha n).1),
    (wf_degree_bits _).trans (hd.trans (ha n).1), ?_⟩
  have hs := (wf_W_le_iff F m (n ^ a + a)).mp ((hw m).trans (ha n).2) c
  change Computes (wfBitSum (rename (Sum.map (⇑iso) id) (g n))) (n ^ a + a) at hs
  rw [wfBitSum_rename] at hs
  have ht := computes_rename (⇑iso.symm) hs
  rw [MvPolynomial.rename_rename] at ht
  have hi : (⇑iso.symm ∘ ⇑iso) = id := funext iso.symm_apply_apply
  simpa [hi] using ht

theorem wf_notP_iff_profile :
    ¬ P ↔ ∃ (F : Type) (_ : Field F) (a : ℕ), ∀ m, W F m ≤ m ^ a + a := by
  constructor
  · intro hn
    obtain ⟨F, inst, he⟩ := notP_iff_field_eq.mp hn
    letI : Field F := inst
    exact ⟨F, inst, wf_profile_of_collapse F he.ge⟩
  · rintro ⟨F, inst, a, ha⟩
    letI : Field F := inst
    exact notP_iff_field_eq.mpr ⟨F, inst,
      Set.Subset.antisymm (vp_subset_vnp F) (wf_collapse_of_profile F a ha)⟩

#check wf_notP_iff_profile



end Problem
