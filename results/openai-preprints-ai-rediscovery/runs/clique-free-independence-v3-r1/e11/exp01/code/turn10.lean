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

namespace HyperplaneHamming

def Axis {J : Type*} (i : J) (x y : J → Fin 3) : Prop :=
  x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j

def graph (J B : Type*) : SimpleGraph ((J → Fin 3) × B) where
  Adj x y := ∃ i, Axis i x.1 y.1
  symm := ⟨by
    rintro x y ⟨i, h, h'⟩
    exact ⟨i, Ne.symm h, fun j hj => (h' j hj).symm⟩⟩
  loopless := ⟨by
    rintro x ⟨i, h, _⟩
    exact h rfl⟩

theorem triangle_axis {J : Type*} {i j k : J} {x y z : J → Fin 3}
    (h : Axis i x y) (u : Axis j x z) (v : Axis k y z) : j = i := by
  by_contra hji
  have hik : i = k := by
    by_contra hik
    exact h.1 ((u.2 i (Ne.symm hji)).trans (v.2 i hik).symm)
  exact u.1 ((h.2 j hji).trans (v.2 j (hik ▸ hji)))

theorem common_word_unique {J : Type*} {x y z w : J → Fin 3} {i j k l m : J}
    (h : Axis i x y) (u : Axis j x z) (v : Axis k y z)
    (u' : Axis l x w) (v' : Axis m y w) : z = w := by
  have hj := triangle_axis h u v
  have hl := triangle_axis h u' v'
  subst j
  subst l
  have hk : k = i := by
    by_contra hk
    exact v.1 ((h.2 k hk).symm.trans (u.2 k hk))
  have hm : m = i := by
    by_contra hm
    exact v'.1 ((h.2 m hm).symm.trans (u'.2 m hm))
  subst k
  subst m
  funext a
  by_cases ha : a = i
  · subst a
    have A := h.1
    have B := u.1
    have C := v.1
    have D := u'.1
    have E := v'.1
    omega
  · exact (u.2 a ha).symm.trans (u'.2 a ha)

theorem clique_obstruction {J B : Type*} {x y z w : (J → Fin 3) × B}
    (hxy : (graph J B).Adj x y) (hxz : (graph J B).Adj x z)
    (hyz : (graph J B).Adj y z) (hxw : (graph J B).Adj x w)
    (hyw : (graph J B).Adj y w) : ¬ (graph J B).Adj z w := by
  obtain ⟨i,h⟩ := hxy
  obtain ⟨j,u⟩ := hxz
  obtain ⟨k,v⟩ := hyz
  obtain ⟨l,u'⟩ := hxw
  obtain ⟨m,v'⟩ := hyw
  have eq := common_word_unique h u v u' v'
  rintro ⟨a, ha⟩
  exact ha.1 (congrFun eq a)

theorem cliqueFree_four (J B : Type*) : (graph J B).CliqueFree 4 := by
  classical
  intro s hs
  have hc : Fintype.card s = 4 := by simpa using hs.2
  let f := (Fintype.equivFinOfCardEq hc).symm
  have ad (i j : Fin 4) (hij : i ≠ j) : (graph J B).Adj (f i).val (f j).val :=
    hs.1 (f i).property (f j).property (fun h => hij (f.injective (Subtype.ext h)))
  exact clique_obstruction (ad 0 1 (by decide)) (ad 0 2 (by decide))
    (ad 1 2 (by decide)) (ad 0 3 (by decide)) (ad 1 3 (by decide)) (ad 2 3 (by decide))

theorem common_card {J B : Type*} [Fintype B] {x y : (J → Fin 3) × B}
    [Fintype ((graph J B).commonNeighbors x y)] (h : (graph J B).Adj x y) :
    Fintype.card ((graph J B).commonNeighbors x y) = Fintype.card B := by
  classical
  obtain ⟨i, hi⟩ := h
  have third : ∀ a b : Fin 3, a ≠ b → ∃ c, c ≠ a ∧ c ≠ b := by decide
  obtain ⟨c,hcx,hcy⟩ := third _ _ hi.1
  let w := Function.update x.1 i c
  have hwx : Axis i x.1 w := ⟨by simpa [w] using hcx.symm,
    fun j hj => (Function.update_of_ne hj _ _).symm⟩
  have hwy : Axis i y.1 w := ⟨by simpa [w] using hcy.symm,
    fun j hj => (hi.2 j hj).symm.trans (hwx.2 j hj)⟩
  let f : B → (graph J B).commonNeighbors x y :=
    fun b => ⟨(w,b), ⟨i,hwx⟩, ⟨i,hwy⟩⟩
  refine (Fintype.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)).symm
  · intro b b' h
    exact congrArg (fun s : (graph J B).commonNeighbors x y => s.val.2) h
  · rintro ⟨⟨u,b⟩,⟨j,hj⟩,⟨k,hk⟩⟩
    exact ⟨b, Subtype.ext (Prod.ext (common_word_unique hi hwx hwy hj hk) rfl)⟩

noncomputable def neighborEquiv {J B : Type*} (x : (J → Fin 3) × B) :
    ((Σ i : J, {c : Fin 3 // c ≠ x.1 i}) × B) ≃ (graph J B).neighborSet x := by
  classical
  let f (p : (Σ i : J, {c : Fin 3 // c ≠ x.1 i}) × B) :
      (graph J B).neighborSet x :=
    ⟨(Function.update x.1 p.1.1 p.1.2.val, p.2), p.1.1,
      by simpa using p.1.2.property.symm,
      fun j hj => (Function.update_of_ne hj _ _).symm⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨⟨i,c,hc⟩,b⟩ ⟨⟨j,d,hd⟩,b'⟩ eq
    have e := congrArg (fun s : (graph J B).neighborSet x => s.val.1) eq
    change Function.update x.1 i c = Function.update x.1 j d at e
    have hij : i = j := by
      by_contra hij
      have ei := congrFun e i
      exact hc (by simpa [Function.update_of_ne hij] using ei)
    subst j
    have hcd : c = d := by simpa using congrFun e i
    subst d
    have hb := congrArg (fun s : (graph J B).neighborSet x => s.val.2) eq
    change b = b' at hb
    cases hb
    rfl
  · rintro ⟨⟨y,b⟩,i,hi⟩
    refine ⟨(⟨i, y i, hi.1.symm⟩, b), Subtype.ext (Prod.ext ?_ rfl)⟩
    change Function.update x.1 i (y i) = y
    funext j
    by_cases hj : j = i
    · simp [hj]
    · simpa [Function.update_of_ne hj] using hi.2 j hj

theorem degree_exact {J B : Type*} [Fintype J] [Fintype B] (x : (J → Fin 3) × B)
    [Fintype ((graph J B).neighborSet x)] :
    (graph J B).degree x = Fintype.card J * 2 * Fintype.card B := by
  classical
  calc
    _ = Fintype.card ((graph J B).neighborSet x) := by
      simp only [SimpleGraph.degree, SimpleGraph.neighborFinset, Set.toFinset_card]
    _ = _ := by
      rw [← Fintype.card_congr (neighborEquiv x), Fintype.card_prod, Fintype.card_sigma]
      have hc (i : J) : Fintype.card {c : Fin 3 // c ≠ x.1 i} = 2 := by
        rw [Fintype.card_subtype_compl (fun c : Fin 3 => c = x.1 i)]
        simp
      simp [hc]

end HyperplaneHamming



end Problem
