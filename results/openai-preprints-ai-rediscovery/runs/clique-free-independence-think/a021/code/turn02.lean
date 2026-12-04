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

-- library carried over from clique-free-independence-v3-r1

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

private theorem overlay_budget_transport {V : Type*} [Fintype V] [DecidableEq V]
    {s t : Finset V} (h : s.card = t.card) :
    ∃ e : Equiv.Perm V, s.map e.toEmbedding = t := by
  classical
  have hc : Fintype.card {x : V // x ∈ s} = Fintype.card {x : V // x ∈ t} := by
    simpa using h
  have hd : Fintype.card {x : V // x ∉ s} = Fintype.card {x : V // x ∉ t} := by
    simp only [Fintype.card_subtype_compl, hc]
  obtain ⟨a⟩ := Fintype.card_eq.mp hc
  obtain ⟨b⟩ := Fintype.card_eq.mp hd
  let e : Equiv.Perm V :=
    { toFun := fun x => if hx : x ∈ s then (a ⟨x, hx⟩).val else (b ⟨x, hx⟩).val
      invFun := fun y => if hy : y ∈ t then (a.symm ⟨y, hy⟩).val else (b.symm ⟨y, hy⟩).val
      left_inv := by
        intro x
        by_cases hx : x ∈ s
        · simp [hx, (a ⟨x, hx⟩).property]
        · simp [hx, (b ⟨x, hx⟩).property]
      right_inv := by
        intro y
        by_cases hy : y ∈ t
        · simp [hy, (a.symm ⟨y, hy⟩).property]
        · simp [hy, (b.symm ⟨y, hy⟩).property] }
  refine ⟨e, Finset.ext fun y => ?_⟩
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    change e x ∈ t
    simp [e, hx]
  · intro hy
    let x := a.symm ⟨y, hy⟩
    refine Finset.mem_map.mpr ⟨x.val, x.property, ?_⟩
    change e x.val = y
    simp [e, x, (a.symm ⟨y, hy⟩).property]

private theorem overlay_budget_mass {V : Type*} [Fintype V] [DecidableEq V]
    (s : Finset V) (B : Finset (Finset V)) (hB : ∀ t ∈ B, t.card = s.card) :
    (∑ g : Equiv.Perm V, if s.map g.toEmbedding ∈ B then (1 : ℝ) else 0) =
      (Fintype.card (Equiv.Perm V) : ℝ) * (B.card : ℝ) /
        ((Fintype.card V).choose s.card : ℝ) := by
  classical
  let m (t : Finset V) : ℝ :=
    ∑ g : Equiv.Perm V, if s.map g.toEmbedding = t then (1 : ℝ) else 0
  have uniform (t : Finset V) (ht : t.card = s.card) : m t = m s := by
    obtain ⟨f, hf⟩ := overlay_budget_transport ht
    let E : Equiv.Perm (Equiv.Perm V) :=
      { toFun := fun g => g.trans f
        invFun := fun g => g.trans f.symm
        left_inv := by intro g; ext x; simp
        right_inv := by intro g; ext x; simp }
    have he (g : Equiv.Perm V) :
        s.map g.toEmbedding = t ↔ s.map (g.trans f).toEmbedding = s := by
      calc
        s.map g.toEmbedding = t ↔
            (s.map g.toEmbedding).map f.toEmbedding = t.map f.toEmbedding := by
              first | simp | exact (Finset.map_injective f.toEmbedding).eq_iff.symm
        _ ↔ s.map (g.trans f).toEmbedding = s := by rw [hf, Finset.map_map] <;> rfl
    calc
      m t = ∑ g : Equiv.Perm V, if s.map (E g).toEmbedding = s then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro g _
        change (if s.map g.toEmbedding = t then (1 : ℝ) else 0) =
          (if s.map (g.trans f).toEmbedding = s then 1 else 0)
        by_cases h : s.map g.toEmbedding = t
        · rw [if_pos h, if_pos ((he g).mp h)]
        · rw [if_neg h, if_neg (fun h' => h ((he g).mpr h'))]
      _ = m s := by
        first
        | exact Equiv.sum_comp E
            (fun g : Equiv.Perm V => if s.map g.toEmbedding = s then (1 : ℝ) else 0)
        | exact Fintype.sum_equiv E _ _ (fun _ => rfl)
  have total (T : Finset (Finset V)) (hT : ∀ t ∈ T, t.card = s.card) :
      (∑ g : Equiv.Perm V, if s.map g.toEmbedding ∈ T then (1 : ℝ) else 0) =
        (T.card : ℝ) * m s := by
    calc
      _ = ∑ t ∈ T, m t := by
        dsimp only [m]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro g _
        simp
      _ = ∑ _t ∈ T, m s := Finset.sum_congr rfl (fun t ht => uniform t (hT t ht))
      _ = _ := by simp [nsmul_eq_mul]
  let X := (Finset.univ : Finset V).powersetCard s.card
  have hx (g : Equiv.Perm V) : s.map g.toEmbedding ∈ X :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp⟩
  have hall := total X (fun t ht => (Finset.mem_powersetCard.mp ht).2)
  simp only [hx, ite_true] at hall
  have hmass : (Fintype.card (Equiv.Perm V) : ℝ) =
      ((Fintype.card V).choose s.card : ℝ) * m s := by
    simpa [X, Finset.card_powersetCard, nsmul_eq_mul] using hall
  have hn : 0 < (Fintype.card V).choose s.card := Nat.choose_pos (Finset.card_le_univ s)
  have hd : ((Fintype.card V).choose s.card : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [total B hB, eq_div_iff hd, hmass]
  ring

theorem overlay_avoiding_restriction {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J]
    (k : J → ℕ) (A B : J → Finset (Finset V)) (hk : ∀ i, 0 < k i)
    (hA : ∀ i s, s ∈ A i → s.card = k i) (hB : ∀ i t, t ∈ B i → t.card = k i) :
    ∃ (g : Equiv.Perm V) (U : Finset V),
      (Fintype.card V : ℝ) - (U.card : ℝ) ≤
        ∑ i, (↑(A i).card : ℝ) * (↑(B i).card : ℝ) / ((Fintype.card V).choose (k i) : ℝ) ∧
      ∀ i s, s ∈ A i → s ⊆ U → s.map g.toEmbedding ∉ B i := by
  classical
  let hits (g : Equiv.Perm V) (i : J) : ℝ :=
    ((A i).filter (fun s => s.map g.toEmbedding ∈ B i)).card
  let cost (i : J) : ℝ :=
    (↑(A i).card : ℝ) * (↑(B i).card : ℝ) / ((Fintype.card V).choose (k i) : ℝ)
  have avg (i : J) :
      (∑ g : Equiv.Perm V, hits g i) = (Fintype.card (Equiv.Perm V) : ℝ) * cost i := by
    calc
      _ = ∑ g : Equiv.Perm V, ∑ s ∈ A i,
            if s.map g.toEmbedding ∈ B i then (1 : ℝ) else 0 := by
          apply Finset.sum_congr rfl
          intro g _
          rw [← Finset.sum_filter] <;> simp [hits]
      _ = ∑ s ∈ A i, ∑ g : Equiv.Perm V,
            if s.map g.toEmbedding ∈ B i then (1 : ℝ) else 0 := Finset.sum_comm
      _ = ∑ _s ∈ A i, (Fintype.card (Equiv.Perm V) : ℝ) * (↑(B i).card : ℝ) /
            ((Fintype.card V).choose (k i) : ℝ) := by
          apply Finset.sum_congr rfl
          intro s hs
          have ha := hA i s hs
          rw [overlay_budget_mass s (B i) (fun t ht => (hB i t ht).trans ha.symm), ha]
      _ = _ := by simp [cost, nsmul_eq_mul] <;> ring
  obtain ⟨g, hg⟩ : ∃ g : Equiv.Perm V, (∑ i, hits g i) ≤ ∑ i, cost i := by
    by_contra! h
    have hlt : (∑ _g : Equiv.Perm V, ∑ i, cost i) <
        ∑ g : Equiv.Perm V, ∑ i, hits g i :=
      Finset.sum_lt_sum_of_nonempty ⟨Equiv.refl V, Finset.mem_univ _⟩ (fun g _ => h g)
    have he : (∑ g : Equiv.Perm V, ∑ i, hits g i) =
        (Fintype.card (Equiv.Perm V) : ℝ) * ∑ i, cost i := by
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => avg i
    rw [he] at hlt
    simpa [nsmul_eq_mul] using hlt
  let bad (i : J) := (A i).filter (fun s => s.map g.toEmbedding ∈ B i)
  let F := (Finset.univ : Finset J).biUnion bad
  have hn (s : Finset V) (hs : s ∈ F) : s.Nonempty := by
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hs
    exact Finset.card_pos.mp ((hA i s (Finset.mem_filter.mp hi).1) ▸ hk i)
  let rep (s : {s // s ∈ F}) : V := (hn s.val s.property).choose
  let D := F.attach.image rep
  have hd : D.card ≤ ∑ i, (bad i).card := calc
    D.card ≤ F.attach.card := Finset.card_image_le
    _ = F.card := by simp
    _ ≤ _ := Finset.card_biUnion_le
  refine ⟨g, Finset.univ \ D, ?_, ?_⟩
  · have hsz : (Finset.univ \ D).card + D.card = Fintype.card V := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ]
      exact Nat.sub_add_cancel (Finset.card_le_univ _)
    have hsz' : ((Finset.univ \ D).card : ℝ) + (D.card : ℝ) = (Fintype.card V : ℝ) := by
      exact_mod_cast hsz
    calc
      _ = (D.card : ℝ) := by linarith only [hsz']
      _ ≤ ∑ i, hits g i := by
        change (D.card : ℝ) ≤ ∑ i, ((bad i).card : ℝ)
        exact_mod_cast hd
      _ ≤ _ := hg
  · intro i s ha hs hb
    have hsF : s ∈ F :=
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨ha, hb⟩⟩
    let t : {z // z ∈ F} := ⟨s, hsF⟩
    have hr : rep t ∈ s := (hn s hsF).choose_spec
    exact (Finset.mem_sdiff.mp (hs hr)).2
      (Finset.mem_image.mpr ⟨t, Finset.mem_attach _ _, rfl⟩)



end Problem
