import Mathlib

namespace Problem

noncomputable def averageDegree {V : Type} [Fintype V] (G : SimpleGraph V) : ℝ := by
  classical
  exact 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)

def P : Prop :=
  ∀ r : ℕ, ∃ c : ℝ, 0 < c ∧
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      G.CliqueFree r → 2 ≤ averageDegree G →
        c * (Fintype.card V : ℝ) * Real.log (averageDegree G) / averageDegree G ≤
          (G.indepNum : ℝ)


-- from e01/library/l00
namespace Problem

theorem overlay_choose_product (a b k l : ℕ) :
    a.choose k * b.choose l ≤ (a + b).choose (k + l) := by
  rw [Nat.add_choose_eq]
  exact Finset.single_le_sum
    (f := fun ij : ℕ × ℕ => a.choose ij.1 * b.choose ij.2)
    (fun _ _ => Nat.zero_le _)
    (show (k, l) ∈ Finset.HasAntidiagonal.antidiagonal (k + l) by simp)

end Problem

-- from e01/library/l01
namespace Problem

theorem wheel6_choose_tiles (m : ℕ) :
    (Nat.choose 120 39)^m ≤ (120*m).choose (39*m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [pow_succ, Nat.mul_succ]
    exact (Nat.mul_le_mul_right _ ih).trans (overlay_choose_product _ _ _ _)

end Problem

-- from e01/library/l02
namespace Problem

set_option maxRecDepth 16384 in
theorem wheel6_exponential_certificate (m : ℕ) (hm : m ≠ 0) :
    3^m * (3025 : ℕ)^(40*m) <
      2^m * 24^(78*m) * (120*m).choose (39*m) := by
  have ht : 3 * (3025 : ℕ)^40 < 2 * 24^78 * Nat.choose 120 39 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide : 39 ≤ 120)]
    decide
  calc
    _ = (3 * (3025 : ℕ)^40)^m := by simp only [mul_pow, pow_mul]
    _ < (2 * 24^78 * Nat.choose 120 39)^m :=
      (Nat.pow_lt_pow_iff_left hm).mpr ht
    _ = 2^m * 24^(78*m) * (Nat.choose 120 39)^m := by
      simp only [mul_pow, pow_mul]
    _ ≤ _ := Nat.mul_le_mul_left _ (wheel6_choose_tiles m)

end Problem

-- from e01/library/l03
namespace Problem

theorem overlay_coeff_bound (p : Polynomial ℕ) (s t : ℕ) :
    p.coeff s * t^s ≤ p.eval t := by
  by_cases hs : s ∈ p.support
  · rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    exact Finset.single_le_sum (f := fun j => p.coeff j * t^j)
      (fun _ _ => Nat.zero_le _) hs
  · have hz : p.coeff s = 0 := by
      simpa only [Polynomial.mem_support_iff, not_not] using hs
    simp [hz]

end Problem

-- from e01/library/l04
namespace Problem

noncomputable def wheel6Q : Polynomial ℕ :=
  1 + Polynomial.C 6 * Polynomial.X + Polynomial.C 5 * Polynomial.X^2

theorem wheel6_first_moment_numerator (m : ℕ) (hm : m ≠ 0) :
    3^m * ((wheel6Q^(20*m)).coeff (39*m))^2 <
      2^m * (120*m).choose (39*m) := by
  have hv : wheel6Q.eval 24 = 3025 := by norm_num [wheel6Q]
  have hc := overlay_coeff_bound (wheel6Q^(20*m)) (39*m) 24
  rw [Polynomial.eval_pow, hv] at hc
  have hs := pow_le_pow_left' hc 2
  rw [mul_pow, ← pow_mul, ← pow_mul,
    show 39*m*2 = 78*m by omega, show 20*m*2 = 40*m by omega] at hs
  have h := (Nat.mul_le_mul_left (3^m) hs).trans_lt
    (wheel6_exponential_certificate m hm)
  by_contra! hbad
  have hrev := Nat.mul_le_mul_right (24^(78*m)) hbad
  exact (not_lt_of_ge hrev)
    (by simpa only [mul_assoc, mul_comm, mul_left_comm] using h)

end Problem

-- from e01/library/l05
namespace Problem

theorem wheel6_first_moment_rate (m : ℕ) (hm : m ≠ 0) :
    (((wheel6Q^(20*m)).coeff (39*m) : ℚ)^2) /
      ((120*m).choose (39*m) : ℚ) < (2/3 : ℚ)^m := by
  have hn : 0 < (120*m).choose (39*m) := Nat.choose_pos (by omega)
  have hden : (0 : ℚ) < ((120*m).choose (39*m) : ℚ) := by exact_mod_cast hn
  have h3 : 0 < (3 : ℚ)^m := by positivity
  rw [div_pow, div_lt_div_iff₀ hden h3, mul_comm _ ((3 : ℚ)^m)]
  exact_mod_cast wheel6_first_moment_numerator m hm

end Problem

-- from e02/library/l00
theorem thinning_equalized_edge {L : Type*} [DecidableEq L]
    (U V : Finset L) (k : ℕ) (hU : U.card ≤ k) (hV : V.card ≤ k) {q : ℝ}
    (hq : 0 < q) :
    q^(U ∪ V).card * q^(k-U.card) * q^(k-V.card) =
      (q^k)^2 / q^(U ∩ V).card := by
  rw [eq_div_iff (pow_pos hq _).ne', ← pow_add, ← pow_add, ← pow_add, ← pow_mul]
  congr 1
  have := Finset.card_union_add_card_inter U V
  omega

-- from e03/library/l00
private theorem thinning_peel {V : Type*} [DecidableEq V]
    (F : Finset (Finset V)) (L : ℕ) (W : Finset V) :
    ∃ U ⊆ W, (∀ v ∈ U, L < (F.filter (fun C => C ⊆ U ∧ v ∈ C)).card) ∧
      (F.filter (fun C => C ⊆ W ∧ ¬ C ⊆ U)).card ≤ L * (W.card - U.card) := by
  classical
  by_cases h : ∀ v ∈ W, L < (F.filter (fun C => C ⊆ W ∧ v ∈ C)).card
  · exact ⟨W, fun _ hx => hx, h, by simp⟩
  push_neg at h
  obtain ⟨v, hv, hcost⟩ := h
  obtain ⟨U, hUR, hgood, hpaid⟩ := thinning_peel F L (W.erase v)
  refine ⟨U, fun _ hx => (Finset.mem_erase.mp (hUR hx)).2, hgood, ?_⟩
  have hsub : (F.filter (fun C => C ⊆ W ∧ ¬ C ⊆ U)) ⊆
      (F.filter (fun C => C ⊆ W.erase v ∧ ¬ C ⊆ U)) ∪
      (F.filter (fun C => C ⊆ W ∧ v ∈ C)) := by
    intro C hC
    obtain ⟨hCF, hCW, hCU⟩ := Finset.mem_filter.mp hC
    by_cases hvc : v ∈ C
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hCF, hCW, hvc⟩))
    · apply Finset.mem_union.mpr
      refine Or.inl (Finset.mem_filter.mpr ⟨hCF, ?_, hCU⟩)
      intro x hx
      exact Finset.mem_erase.mpr ⟨fun e => hvc (e ▸ hx), hCW hx⟩
  have hpos : 0 < W.card := Finset.card_pos.mpr ⟨v, hv⟩
  have hu := Finset.card_le_card hUR
  have he := Finset.card_erase_of_mem hv
  have hd : W.card - U.card = ((W.erase v).card - U.card) + 1 := by omega
  calc
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add hpaid hcost
    _ = _ := by rw [hd, Nat.mul_succ]
termination_by W.card
decreasing_by
  change (W.erase v).card < W.card
  have hpos : 0 < W.card := Finset.card_pos.mpr ⟨v, hv⟩
  have he := Finset.card_erase_of_mem hv
  omega

theorem thinning_large_core {V : Type*} [DecidableEq V]
    (F : Finset (Finset V)) (W : Finset V) (L m : ℕ)
    (hn : ∀ C ∈ F, C.Nonempty)
    (hsmall : ∀ A ⊆ W, (F.filter (fun C => C ⊆ A)).card ≤ L * A.card →
      A.card ≤ m) :
    ∃ U ⊆ W, (W \ U).card ≤ m ∧
      ∀ v ∈ U, L < (F.filter (fun C => C ⊆ U ∧ v ∈ C)).card := by
  classical
  obtain ⟨U, hUW, hrich, hlost⟩ := thinning_peel F L W
  refine ⟨U, hUW, hsmall (W \ U) (fun _ hx => (Finset.mem_sdiff.mp hx).1) ?_, hrich⟩
  rw [Finset.card_sdiff_of_subset hUW]
  apply le_trans (Finset.card_le_card ?_) hlost
  intro C hC
  obtain ⟨hCF, hsub⟩ := Finset.mem_filter.mp hC
  obtain ⟨v, hv⟩ := hn C hCF
  exact Finset.mem_filter.mpr ⟨hCF, fun _ hx => (Finset.mem_sdiff.mp (hsub hx)).1,
    fun h => (Finset.mem_sdiff.mp (hsub hv)).2 (h hv)⟩

-- from e05/library/l00
namespace Problem.IncidenceAxes

abbrev Layer (A F : Type*) := A × F × F

variable {A F : Type*} [Field F]

def Step (f : A → F) (i : F) (x y : Layer A F) : Prop :=
  y.2.1 - x.2.1 = i * (f y.1 - f x.1) ∧
  y.2.2 - x.2.2 = i^2 * (f y.1 - f x.1)

private theorem first_ne (f : A → F) (hf : Function.Injective f) {i : F}
    {x y : Layer A F} (h : Step f i x y) (hne : x ≠ y) :
    f y.1 - f x.1 ≠ 0 := by
  intro hzero
  have ha : y.1 = x.1 := hf (sub_eq_zero.mp hzero)
  have hb : y.2.1 = x.2.1 := sub_eq_zero.mp (by simpa only [hzero, mul_zero] using h.1)
  have hc : y.2.2 = x.2.2 := sub_eq_zero.mp (by simpa only [hzero, mul_zero] using h.2)
  exact hne (Prod.ext ha.symm (Prod.ext hb.symm hc.symm))

variable {f : A → F}

theorem triangle_axes (hf : Function.Injective f) {i j k : F} {x y z : Layer A F}
    (h : Step f i x y) (u : Step f j x z) (v : Step f k y z) (hne : x ≠ y) :
    i = j ∨ i = k := by
  have he : (i-j) * (i-k) * (f y.1 - f x.1) = 0 := by
    linear_combination -h.2 + (j+k)*h.1 + u.2 - (j+k)*u.1 - v.2 + (j+k)*v.1
  have he' := (mul_eq_zero.mp he).resolve_right (first_ne f hf h hne)
  exact (mul_eq_zero.mp he').imp sub_eq_zero.mp sub_eq_zero.mp

end Problem.IncidenceAxes

-- from e06/library/l00
namespace Problem.BernoulliDeletion

variable {V : Type*} [DecidableEq V]

noncomputable def sample : List V → (Finset V → ℝ) → Finset V → ℝ → ℝ
  | [], f, S, _ => f S
  | v :: L, f, S, p => p * sample L f S p + (1 - p) * sample L f (S.erase v) p

noncomputable def deletionSum : List V → (Finset V → ℝ) → Finset V → ℝ
  | [], _, _ => 0
  | v :: L, f, S => f S - f (S.erase v) + deletionSum L f S

private theorem sample_diff_add (L : List V) (f g : Finset V → ℝ) (v : V)
    (S : Finset V) (p : ℝ) :
    sample L (fun T => f T - f (T.erase v) + g T) S p =
      sample L f S p - sample L f (S.erase v) p + sample L g S p := by
  induction L generalizing S with
  | nil => rfl
  | cons u L ih =>
    have hc : (S.erase u).erase v = (S.erase v).erase u := by
      ext w
      simp only [Finset.mem_erase] <;> tauto
    simp only [sample, ih, hc] <;> ring

private theorem sample_hasDeriv (L : List V) (f : Finset V → ℝ) (S : Finset V) (p : ℝ) :
    ∃ a : ℝ, HasDerivAt (sample L f S) a p ∧ p * a = sample L (deletionSum L f) S p := by
  induction L generalizing S with
  | nil => exact ⟨0, hasDerivAt_const p (f S), by simp [sample, deletionSum]⟩
  | cons v L ih =>
    obtain ⟨a, ha, ea⟩ := ih S
    obtain ⟨b, hb, eb⟩ := ih (S.erase v)
    have hv : (S.erase v).erase v = S.erase v := by
      ext w
      simp only [Finset.mem_erase] <;> tauto
    refine ⟨_, ((hasDerivAt_id p).mul ha).add
      (((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)).mul hb), ?_⟩
    change _ = p * sample L (fun T => f T - f (T.erase v) + deletionSum L f T) S p +
      (1 - p) * sample L (fun T => f T - f (T.erase v) + deletionSum L f T) (S.erase v) p
    rw [sample_diff_add L f (deletionSum L f) v S p,
      sample_diff_add L f (deletionSum L f) v (S.erase v) p, hv, ← ea, ← eb]
    try dsimp only [id, Pi.sub_apply]
    ring

theorem sample_derivative_identity (L : List V) (f : Finset V → ℝ) (S : Finset V) (p : ℝ) :
    p * deriv (sample L f S) p = sample L (deletionSum L f) S p := by
  obtain ⟨a, ha, he⟩ := sample_hasDeriv L f S p
  exact (congrArg (fun z : ℝ => p * z) ha.deriv).trans he

end Problem.BernoulliDeletion

namespace RootDeletion
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def through (p : ℕ) (s : Finset V) : ℕ :=
  ((G.cliqueFinset p).filter (fun K => s ⊆ K)).card

theorem extensions {p : ℕ} {s : Finset V} (hs : G.IsNClique p s) :
    (univ.filter (fun v => ∀ x ∈ s, G.Adj v x)).card = through G (p+1) s := by
  unfold through
  apply Finset.card_bij (fun v _ => insert v s)
  · intro v hv
    exact mem_filter.mpr ⟨SimpleGraph.mem_cliqueFinset_iff.mpr
      (hs.insert (mem_filter.mp hv).2), subset_insert _ _⟩
  · intro v hv w hw he
    have hvn : v ∉ s := fun h => G.ne_of_adj ((mem_filter.mp hv).2 v h) rfl
    have hmem : v ∈ insert w s := he ▸ mem_insert_self _ _
    exact (mem_insert.mp hmem).resolve_right hvn
  · intro K hK
    obtain ⟨hcl, hsub⟩ := mem_filter.mp hK
    have hK' := SimpleGraph.mem_cliqueFinset_iff.mp hcl
    have hdiff : (K \ s).card = 1 := by
      rw [card_sdiff_of_subset hsub, hK'.card_eq, hs.card_eq]; omega
    obtain ⟨v,hv⟩ := card_eq_one.mp hdiff
    have hvs : v ∈ K \ s := hv ▸ mem_singleton_self _
    obtain ⟨hvK,hvn⟩ := mem_sdiff.mp hvs
    refine ⟨v, mem_filter.mpr ⟨mem_univ _, fun x hx =>
      hK'.isClique hvK (hsub hx) (fun h => hvn (h ▸ hx))⟩, ?_⟩
    simpa [hv] using sdiff_union_of_subset hsub

theorem sum_filter_swap {α β : Type*} (s : Finset α) (t : Finset β)
    (R : α → β → Prop) [DecidableRel R] :
    ∑ a ∈ s, (t.filter (R a)).card =
      ∑ b ∈ t, (s.filter (fun a => R a b)).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

theorem through_edge_vertex (x : V) : through G 2 {x} = G.degree x := by
  have hs : G.IsNClique 1 {x} := by rw [G.isNClique_iff]; simp
  rw [← extensions G hs, ← G.card_neighborFinset_eq_degree]
  congr 1
  ext v
  simp [G.adj_comm v x]

theorem through_same {p : ℕ} {s : Finset V} (hs : G.IsNClique p s) :
    through G p s = 1 := by
  apply card_eq_one.mpr
  refine ⟨s, ?_⟩
  ext K
  simp only [mem_filter, SimpleGraph.mem_cliqueFinset_iff, mem_singleton]
  constructor
  · rintro ⟨h,hh⟩
    exact (eq_of_subset_of_card_le hh (by rw [h.card_eq, hs.card_eq])).symm
  · rintro rfl
    exact ⟨hs, Subset.rfl⟩

def hit (v : V) (K : Finset V) : Prop := v ∈ K ∨ ∃ x ∈ K, G.Adj v x

instance (v : V) (K : Finset V) : Decidable (hit G v K) := by
  unfold hit
  infer_instance

def loss (p : ℕ) (v : V) : ℕ := ((G.cliqueFinset p).filter (hit G v)).card

theorem hit_iff {p : ℕ} {K : Finset V} (hK : G.IsNClique p K) (hp : 2 ≤ p) (v : V) :
    hit G v K ↔ 0 < (K.filter (G.Adj v)).card := by
  rw [Finset.card_pos]
  constructor
  · rintro (hv | ⟨x, hx, ha⟩)
    · have hpos : 0 < (K.erase v).card := by
        rw [card_erase_of_mem hv, hK.card_eq]; omega
      obtain ⟨x,hx⟩ := Finset.card_pos.mp hpos
      obtain ⟨hne,hx'⟩ := mem_erase.mp hx
      exact ⟨x,mem_filter.mpr ⟨hx', hK.isClique hv hx' hne.symm⟩⟩
    · exact ⟨x, mem_filter.mpr ⟨hx,ha⟩⟩
  · rintro ⟨x,hx⟩
    exact Or.inr ⟨x, (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩

theorem at_most_two {K : Finset V} (hK : G.IsNClique 3 K)
    (hfree : G.CliqueFree 4) (v : V) : (K.filter (G.Adj v)).card ≤ 2 := by
  by_contra! h
  have heq : K.filter (G.Adj v) = K :=
    eq_of_subset_of_card_le (filter_subset _ _) (by rw [hK.card_eq]; omega)
  have hext := hK.insert (a := v) (fun x hx =>
    (mem_filter.mp (heq.symm ▸ hx : x ∈ K.filter (G.Adj v))).2)
  exact hfree _ hext

theorem local_balance {p : ℕ} {K : Finset V} (hK : G.IsNClique p K)
    (hp : 2 ≤ p) (v : V) (hcap : (K.filter (G.Adj v)).card ≤ 2) :
    (if hit G v K then 1 else 0) +
      ((K.powersetCard 2).filter (fun e => ∀ x ∈ e, G.Adj v x)).card =
      (K.filter (G.Adj v)).card := by
  have heq : (K.powersetCard 2).filter (fun e => ∀ x ∈ e, G.Adj v x) =
      (K.filter (G.Adj v)).powersetCard 2 := by
    ext e
    simp only [mem_filter, mem_powersetCard, Finset.subset_iff, mem_filter]
    constructor
    · rintro ⟨⟨hs,hc⟩,ha⟩
      exact ⟨fun x hx => ⟨hs hx,ha x hx⟩,hc⟩
    · rintro ⟨hs,hc⟩
      exact ⟨⟨fun x hx => (hs hx).1,hc⟩,fun x hx => (hs hx).2⟩
  simp only [heq, card_powersetCard, hit_iff G hK hp v]
  generalize (K.filter (G.Adj v)).card = m at *
  interval_cases m <;> decide

theorem subface {p q : ℕ} {K e : Finset V} (hK : G.IsNClique p K)
    (he : e ∈ K.powersetCard q) : G.IsNClique q e := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp he
  exact (G.isNClique_iff).mpr ⟨fun x hx y hy => hK.isClique (hs hx) (hs hy), hc⟩

theorem clique_balance {p : ℕ} {K : Finset V} (hK : G.IsNClique p K)
    (hp : 2 ≤ p) (hcap : ∀ v, (K.filter (G.Adj v)).card ≤ 2) :
    (univ.filter (fun v => hit G v K)).card +
      ∑ e ∈ K.powersetCard 2, through G 3 e = ∑ x ∈ K, G.degree x := by
  have h := Finset.sum_congr (s₁ := (univ : Finset V)) rfl
    (fun v _ => local_balance G hK hp v (hcap v))
  rw [Finset.sum_add_distrib, ← Finset.card_filter] at h
  rw [sum_filter_swap univ (K.powersetCard 2) (fun v e => ∀ x ∈ e, G.Adj v x),
    sum_filter_swap univ K G.Adj] at h
  convert h using 2
  · exact sum_congr rfl fun e he => (extensions G (subface G hK he)).symm
  · rw [← G.card_neighborFinset_eq_degree]
    congr 1
    ext v
    simp [G.adj_comm]

theorem weighted_swap {α β : Type*} (s : Finset α) (t : Finset β)
    (R : α → β → Prop) [DecidableRel R] (f : β → ℕ) :
    ∑ a ∈ s, ∑ b ∈ t.filter (R a), f b =
      ∑ b ∈ t, (s.filter (fun a => R a b)).card * f b := by
  simp only [Finset.sum_filter, Finset.card_filter, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  exact Finset.sum_comm

theorem face_filter {p : ℕ} {K : Finset V} (hK : G.IsNClique p K) (q : ℕ) :
    (G.cliqueFinset q).filter (fun e => e ⊆ K) = K.powersetCard q := by
  ext e
  constructor
  · intro h
    obtain ⟨hc, hs⟩ := mem_filter.mp h
    exact mem_powersetCard.mpr ⟨hs, (SimpleGraph.mem_cliqueFinset_iff.mp hc).card_eq⟩
  · intro h
    exact mem_filter.mpr ⟨SimpleGraph.mem_cliqueFinset_iff.mpr (subface G hK h),
      (mem_powersetCard.mp h).1⟩

theorem face_weighted (p q : ℕ) (f : Finset V → ℕ) :
    ∑ K ∈ G.cliqueFinset p, ∑ e ∈ K.powersetCard q, f e =
      ∑ e ∈ G.cliqueFinset q, through G p e * f e := by
  have h := weighted_swap (G.cliqueFinset p) (G.cliqueFinset q)
    (fun (K e : Finset V) => e ⊆ K) f
  change _ = ∑ e ∈ G.cliqueFinset q, through G p e * f e at h
  rw [← h]
  apply sum_congr rfl
  intro K hK
  rw [face_filter G (SimpleGraph.mem_cliqueFinset_iff.mp hK)]

theorem vertex_weighted (p : ℕ) (f : V → ℕ) :
    ∑ K ∈ G.cliqueFinset p, ∑ x ∈ K, f x = ∑ x, through G p {x} * f x := by
  have h := weighted_swap (G.cliqueFinset p) (univ : Finset V)
    (fun (K : Finset V) (x : V) => x ∈ K) f
  simpa [through] using h

theorem total_balance {p : ℕ} (hp : 2 ≤ p)
    (hc : ∀ K, G.IsNClique p K → ∀ v, (K.filter (G.Adj v)).card ≤ 2) :
    (∑ v, loss G p v) + ∑ e ∈ G.cliqueFinset 2, through G p e * through G 3 e =
      ∑ x, through G p {x} * G.degree x := by
  have h := sum_congr (s₁ := G.cliqueFinset p) rfl (fun K hK =>
    clique_balance G (SimpleGraph.mem_cliqueFinset_iff.mp hK) hp
      (hc K (SimpleGraph.mem_cliqueFinset_iff.mp hK)))
  rw [Finset.sum_add_distrib, face_weighted, vertex_weighted] at h
  simpa only [loss, sum_filter_swap univ (G.cliqueFinset p) (hit G)] using h

theorem triangle_deletion (hfree : G.CliqueFree 4) :
    (∑ v, loss G 3 v) + ∑ e ∈ G.cliqueFinset 2, (through G 3 e)^2 =
      ∑ x, through G 3 {x} * G.degree x := by
  simpa only [sq] using total_balance G (p := 3) (by decide)
    (fun _ hK => at_most_two G hK hfree)

theorem codegree_sum :
    ∑ e ∈ G.cliqueFinset 2, through G 3 e = 3 * (G.cliqueFinset 3).card := by
  unfold through
  rw [sum_filter_swap (G.cliqueFinset 2) (G.cliqueFinset 3)
    (fun (e K : Finset V) => e ⊆ K)]
  calc
    _ = ∑ K ∈ G.cliqueFinset 3, 3 := by
      apply sum_congr rfl
      intro K hK
      have h := SimpleGraph.mem_cliqueFinset_iff.mp hK
      rw [face_filter G h, card_powersetCard, h.card_eq]
      decide
    _ = _ := by simp [Nat.mul_comm]

theorem edge_deletion :
    (∑ v, loss G 2 v) + 3 * (G.cliqueFinset 3).card = ∑ x, (G.degree x)^2 := by
  have h := total_balance G (p := 2) le_rfl (fun K hK v =>
    (card_le_card (filter_subset (G.Adj v) K)).trans hK.card_eq.le)
  have he : (∑ e ∈ G.cliqueFinset 2, through G 2 e * through G 3 e) =
      ∑ e ∈ G.cliqueFinset 2, through G 3 e := by
    apply sum_congr rfl
    intro e he
    rw [through_same G (SimpleGraph.mem_cliqueFinset_iff.mp he), one_mul]
  simpa only [he, codegree_sum, through_edge_vertex, sq] using h

end RootDeletion



end Problem
