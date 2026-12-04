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

namespace AffineExchange

abbrev Vertex (F : Type*) := (F × F) ⊕ (F × F × Bool)

variable {F : Type*} [Field F]

def incidence (u : F × F) (l : F × F × Bool) : Prop :=
  u.2 = l.1 * u.1 + l.2.1

def relation : Vertex F → Vertex F → Prop
  | .inl _, .inl _ => False
  | .inl u, .inr l => incidence u l
  | .inr l, .inl u => incidence u l
  | .inr k, .inr l => k.1 = l.1 ∧ k.2.2 ≠ l.2.2

def graph (F : Type*) [Field F] : SimpleGraph (Vertex F) where
  Adj := relation
  symm := by
    constructor
    intro x y h
    cases x <;> cases y <;> simp only [relation] at *
    all_goals first | assumption | exact ⟨h.1.symm, Ne.symm h.2⟩
  loopless := by
    constructor
    intro x
    cases x <;> simp [relation]

def lineThrough (u : F × F) (s : F) (a : Bool) : F × F × Bool :=
  (s, u.2 - s * u.1, a)

def addr (shift : F) : Vertex F → F × F
  | .inl u => u
  | .inr l => (l.1 + shift, l.1 * (l.1 + shift) + l.2.1)

theorem addr_collision {x y : Vertex F} (shift : F) (he : addr shift x = addr shift y) :
    x = y ∨ (graph F).Adj x y := by
  cases x with
  | inl u =>
    cases y with
    | inl v => exact Or.inl (congrArg Sum.inl he)
    | inr k => exact Or.inr (by change incidence u k; rw [show u = _ from he]; rfl)
  | inr l =>
    cases y with
    | inl u => exact Or.inr (by change incidence u l; rw [← show _ = u from he]; rfl)
    | inr k =>
      obtain ⟨s,t,a⟩ := l
      obtain ⟨j,w,b⟩ := k
      simp only [addr, Prod.mk.injEq, add_left_inj] at he
      obtain ⟨rfl, ht⟩ := he
      have htw : t = w := by simpa using ht
      subst w
      by_cases h : a = b
      · subst b; exact Or.inl rfl
      · exact Or.inr ⟨rfl, h⟩

variable [Fintype F] {I : Finset (Vertex F)}

theorem full_addr
    (hi : (graph F).IsIndepSet (I : Set (Vertex F)))
    (hsize : I.card = (Fintype.card F)^2) (shift : F) (u : F × F) :
    ∃ x ∈ I, addr shift x = u := by
  classical
  have hinj : Set.InjOn (addr shift) (I : Set (Vertex F)) := by
    intro x hx y hy he
    rcases addr_collision shift he with h | h
    · exact h
    · exact False.elim (hi hx hy ((graph F).ne_of_adj h) h)
  have hall : I.image (addr shift) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn hinj, hsize]
    simp [pow_two]
  exact Finset.mem_image.mp (hall ▸ Finset.mem_univ u)

theorem all_slopes_of_missing
    (hi : (graph F).IsIndepSet (I : Set (Vertex F)))
    (hsize : I.card = (Fintype.card F)^2) (u : F × F) (hu : Sum.inl u ∉ I) (s : F) :
    ∃ a : Bool, Sum.inr (lineThrough u s a) ∈ I := by
  obtain ⟨x, hx, he⟩ := full_addr hi hsize (u.1-s) u
  cases x with
  | inl v =>
    change v = u at he
    exact False.elim (hu (he ▸ hx))
  | inr l =>
    obtain ⟨j,w,a⟩ := l
    have he₁ : j + (u.1-s) = u.1 := congrArg Prod.fst he
    have he₂ : j*(j+(u.1-s)) + w = u.2 := congrArg Prod.snd he
    have hjs : j = s := by linear_combination he₁
    rw [he₁, hjs] at he₂
    have hw : w = u.2-s*u.1 := by linear_combination he₂
    rw [hjs, hw] at hx
    exact ⟨a, hx⟩

theorem point_forces_other_column
    (hi : (graph F).IsIndepSet (I : Set (Vertex F)))
    (hsize : I.card = (Fintype.card F)^2) {u v : F × F}
    (hne : u.1 ≠ v.1) (hu : Sum.inl u ∈ I) : Sum.inl v ∈ I := by
  by_contra hv
  let s := (u.2-v.2)/(u.1-v.1)
  obtain ⟨a, ha⟩ := all_slopes_of_missing hi hsize v hv s
  have hs : s*(u.1-v.1) = u.2-v.2 := div_mul_cancel₀ _ (sub_ne_zero.mpr hne)
  have hadj : (graph F).Adj (.inl u) (.inr (lineThrough v s a)) := by
    change u.2 = s*u.1 + (v.2-s*v.1)
    linear_combination -hs
  exact hi hu ha ((graph F).ne_of_adj hadj) hadj

theorem full_phase_purity
    (hi : (graph F).IsIndepSet (I : Set (Vertex F)))
    (hsize : I.card = (Fintype.card F)^2) :
    (∀ u : F × F, Sum.inl u ∈ I) ∨ (∀ u : F × F, Sum.inl u ∉ I) := by
  classical
  by_cases hex : ∃ u : F × F, Sum.inl u ∈ I
  · obtain ⟨u, hu⟩ := hex
    left
    intro v
    by_cases h : u.1 = v.1
    · let z : F × F := (u.1+1, u.2)
      have hn : u.1 ≠ z.1 := by
        change u.1 ≠ u.1+1
        intro he
        exact one_ne_zero (by linear_combination -he)
      have hz := point_forces_other_column hi hsize hn hu
      exact point_forces_other_column hi hsize (u := z) (v := v)
        (by rw [← h]; exact Ne.symm hn) hz
    · exact point_forces_other_column hi hsize h hu
  · exact Or.inr (fun u hu => hex ⟨u, hu⟩)

theorem full_line_phase
    (hi : (graph F).IsIndepSet (I : Set (Vertex F)))
    (hsize : I.card = (Fintype.card F)^2)
    (hp : ∀ u : F × F, Sum.inl u ∉ I) :
    ∃ sign : F → Bool, ∀ s t : F, ∀ a : Bool, Sum.inr (s,t,a) ∈ I ↔ a = sign s := by
  classical
  have ht : ∀ s t : F, ∃ a : Bool, Sum.inr (s,t,a) ∈ I := by
    intro s t
    simpa [lineThrough] using all_slopes_of_missing hi hsize (0,t) (hp _) s
  choose sign hsign using fun s => ht s 0
  have uniqueSign {s t : F} {a : Bool} (ha : Sum.inr (s,t,a) ∈ I) : a = sign s := by
    by_contra hn
    have hedge : (graph F).Adj (.inr (s,t,a)) (.inr (s,0,sign s)) := ⟨rfl, hn⟩
    exact hi ha (hsign s) ((graph F).ne_of_adj hedge) hedge
  refine ⟨sign, fun s t a => ⟨uniqueSign, ?_⟩⟩
  intro he
  obtain ⟨a', ha'⟩ := ht s t
  rwa [he, ← uniqueSign ha']

end AffineExchange



end Problem
