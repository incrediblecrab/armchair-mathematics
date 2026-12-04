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
variable {F : Type*} [Field F] [Fintype F]

def onLine (u l : F × F) : Prop := u.2 = l.1*u.1 + l.2

def through (u : F × F) (s : F) : F × F := (s, u.2-s*u.1)

theorem through_inj (u : F × F) : Function.Injective (through u) :=
  fun _ _ he => congrArg Prod.fst he

theorem on_through (u : F × F) (s : F) : onLine u (through u s) := by
  change u.2 = s*u.1 + (u.2-s*u.1)
  ring

theorem through_of_on {u l : F × F} (h : onLine u l) : through u l.1 = l := by
  apply Prod.ext
  · rfl
  · change u.2-l.1*u.1 = l.2
    change u.2 = l.1*u.1+l.2 at h
    linear_combination h

theorem unique_common_line {u v l k : F × F} (hne : v ≠ u)
    (hu : onLine u l) (hv : onLine v l) (hu' : onLine u k) (hv' : onLine v k) :
    l = k := by
  unfold onLine at *
  have hx : u.1 ≠ v.1 := by
    intro he
    exact hne (Prod.ext he.symm (by rw [hv, hu, he]))
  have he : (l.1-k.1)*(u.1-v.1) = 0 := by
    linear_combination -hu + hv + hu' - hv'
  have hs := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hx))
  exact Prod.ext hs (by rw [hs] at hu; linear_combination hu' - hu)

noncomputable def flag (u l : F × F) : ℝ := by
  classical
  exact if onLine u l then 1 else 0

noncomputable def incident (u : F × F) (L : Finset (F × F)) : Finset (F × F) := by
  classical
  exact L.filter (onLine u)

theorem mem_incident {u l : F × F} {L : Finset (F × F)} :
    l ∈ incident u L ↔ l ∈ L ∧ onLine u l := by
  classical
  simp only [incident, Finset.mem_filter]

theorem row_sum (u : F × F) (L : Finset (F × F)) :
    ∑ l ∈ L, flag u l = ((incident u L).card : ℝ) := by
  classical
  simpa only [flag, incident] using
    (Finset.sum_boole (R := ℝ) (onLine u) L)

theorem row_sum_univ (u : F × F) :
    ∑ l : F × F, flag u l = (Fintype.card F : ℝ) := by
  classical
  rw [row_sum]
  have he : incident u Finset.univ = Finset.univ.image (through u) := by
    ext l
    constructor
    · intro h
      exact Finset.mem_image.mpr
        ⟨l.1, Finset.mem_univ _, through_of_on (mem_incident.mp h).2⟩
    · intro h
      obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp h
      exact mem_incident.mpr ⟨Finset.mem_univ _, on_through u s⟩
  rw [he, Finset.card_image_of_injective _ (through_inj u), Finset.card_univ]

theorem pair_sum_le {u v : F × F} (hne : v ≠ u) (L : Finset (F × F)) :
    ∑ l ∈ L, flag u l * flag v l ≤ 1 := by
  classical
  let K := L.filter (fun l => onLine u l ∧ onLine v l)
  have he : ∑ l ∈ L, flag u l * flag v l = (K.card : ℝ) := by
    calc
      _ = ∑ l ∈ L, (if onLine u l ∧ onLine v l then (1:ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro l _
        by_cases a : onLine u l <;> by_cases b : onLine v l <;> simp [flag,a,b]
      _ = _ := Finset.sum_boole _ _
  rw [he]
  have hcard : K.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro l hl k hk
    have hl' := (Finset.mem_filter.mp hl).2
    have hk' := (Finset.mem_filter.mp hk).2
    exact unique_common_line hne hl'.1 hl'.2 hk'.1 hk'.2
  exact_mod_cast hcard

def marked (sign : F → Bool) (l : F × F) : Vertex F :=
  .inr (l.1, l.2, sign l.1)

noncomputable def linesOn (W : Finset (Vertex F)) (sign : F → Bool) : Finset (F × F) := by
  classical
  exact Finset.univ.filter (fun l => marked sign l ∈ W)

noncomputable def hitLines (T L : Finset (F × F)) : Finset (F × F) := by
  classical
  exact L.filter (fun l => ∃ u ∈ T, u.2 = l.1*u.1+l.2)

noncomputable def guarded (W : Finset (Vertex F)) (u : F × F) : Finset F := by
  classical
  exact Finset.univ.filter (fun s => ∀ a : Bool, Sum.inr (s, u.2-s*u.1, a) ∈ W)

theorem guarded_row_le {W : Finset (Vertex F)} {T : Finset (F × F)} {u : F × F}
    (hu : u ∈ T) (sign : F → Bool) :
    ((guarded W u).card : ℝ) ≤
      ∑ l ∈ hitLines T (linesOn W sign), flag u l := by
  classical
  rw [row_sum]
  have hsub : (guarded W u).image (through u) ⊆
      incident u (hitLines T (linesOn W sign)) := by
    intro l hl
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hl
    have hsg : ∀ a : Bool, Sum.inr (s, u.2-s*u.1, a) ∈ W :=
      (Finset.mem_filter.mp hs).2
    have ha := on_through u s
    apply mem_incident.mpr
    refine ⟨Finset.mem_filter.mpr ⟨?_, u, hu, ha⟩, ha⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsg (sign s)⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (through_inj u)] at hc
  exact_mod_cast hc

theorem flag_diag (u l : F × F) : flag u l * flag u l = flag u l := by
  classical
  by_cases h : onLine u l <;> simp [flag, h]

theorem columns_sq (T L : Finset (F × F)) :
    ∑ y ∈ L, (∑ x ∈ T, flag x y)^2 ≤
      (T.card : ℝ) * (T.card - 1 : ℝ) + ∑ y ∈ L, ∑ x ∈ T, flag x y := by
  classical
  calc
    _ = ∑ x ∈ T, ∑ z ∈ T, ∑ y ∈ L, flag x y * flag z y := by
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm (s := L) (t := T)]
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.sum_comm]
      simp only [mul_comm]
    _ ≤ ∑ x ∈ T, ((T.card - 1 : ℝ) + ∑ y ∈ L, flag x y) := by
      apply Finset.sum_le_sum
      intro x hx
      rw [← Finset.sum_erase_add T _ hx]
      simp only [flag_diag]
      apply add_le_add ?_ le_rfl
      calc
        _ ≤ ∑ _z ∈ T.erase x, (1 : ℝ) := Finset.sum_le_sum (fun z hz =>
          pair_sum_le (Finset.mem_erase.mp hz).1 L)
        _ = _ := by
          have ht : 1 ≤ T.card := Finset.card_pos.mpr ⟨x, hx⟩
          simp [Finset.card_erase_of_mem hx, Nat.cast_sub ht]
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_comm (s := T) (t := L)]
      simp [nsmul_eq_mul]; ring

theorem guard_expansion {W : Finset (Vertex F)} {b : ℝ} (hb : 264 ≤ b)
    (hguard : ∀ u : F × F, b/8 ≤ ((guarded W u).card : ℝ))
    {T : Finset (F × F)} (ht : T.Nonempty) (hsmall : (T.card : ℝ) < 4*b)
    (sign : F → Bool) :
    T.card < (hitLines T (linesOn W sign)).card := by
  classical
  let L := hitLines T (linesOn W sign)
  let d := b/8
  let c : F × F → ℝ := fun y => ∑ x ∈ T, flag x y
  change T.card < L.card
  have hd : 1 ≤ d := by dsimp [d]; linarith
  have hs : (T.card - 1 : ℝ) < d^2-d := by
    dsimp [d]
    nlinarith [mul_nonneg (show 0 ≤ b by linarith) (sub_nonneg.mpr hb)]
  have hm : (T.card : ℝ)*d ≤ ∑ y ∈ L, c y := by
    calc
      _ = ∑ _x ∈ T, d := by simp [nsmul_eq_mul]
      _ ≤ ∑ x ∈ T, ∑ y ∈ L, flag x y := Finset.sum_le_sum
        (fun x hx => (hguard x).trans (guarded_row_le (W := W) hx sign))
      _ = _ := Finset.sum_comm
  have hu : ∑ y ∈ L, (c y)^2 ≤
      (T.card : ℝ)*(T.card-1 : ℝ) + ∑ y ∈ L, c y := columns_sq T L
  have hv : 0 ≤ ∑ y ∈ L, (c y-d)^2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have he : ∑ y ∈ L, (c y-d)^2 =
      (∑ y ∈ L, (c y)^2) - 2*d*(∑ y ∈ L, c y) + (L.card : ℝ)*d^2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  rw [he] at hv
  by_contra! hbad
  have hcard : (L.card : ℝ) ≤ T.card := by exact_mod_cast hbad
  have htpos : (0 : ℝ) < T.card := by exact_mod_cast Finset.card_pos.mpr ht
  have h₁ := mul_le_mul_of_nonneg_left hm (show 0 ≤ 2*d-1 by linarith)
  have h₂ := mul_le_mul_of_nonneg_right hcard (sq_nonneg d)
  have h₃ := mul_lt_mul_of_pos_left hs htpos
  nlinarith

theorem unconditional_miss (T Z : Finset (F × F)) (ht : T.Nonempty)
    (havoid : ∀ u ∈ T, ∀ l ∈ Z, ¬ onLine u l) :
    (Z.card : ℝ)*T.card ≤ (Fintype.card F : ℝ)^2*((Fintype.card F : ℝ)-1) := by
  classical
  let L : Finset (F × F) := Finset.univ
  let b : ℝ := Fintype.card F
  let t : ℝ := T.card
  let c : F × F → ℝ := fun y => ∑ x ∈ T, flag x y
  have hsize : (L.card : ℝ) = b^2 := by simp [L, b, pow_two]
  have htpos : 0 < t := by
    change 0 < (T.card : ℝ)
    exact_mod_cast Finset.card_pos.mpr ht
  have hm : ∑ y ∈ L, c y = t*b := by
    change (∑ y : F × F, ∑ x ∈ T, flag x y) = (T.card : ℝ)*(Fintype.card F : ℝ)
    rw [Finset.sum_comm]
    simp [row_sum_univ, nsmul_eq_mul]
  have hu : ∑ y ∈ L, (c y)^2 ≤ t*(t-1)+t*b := by
    rw [← hm]
    exact columns_sq T L
  have he : ∑ y ∈ L, (b*c y-t)^2 =
      b^2*(∑ y ∈ L, (c y)^2) - 2*b*t*(∑ y ∈ L, c y) + (L.card : ℝ)*t^2 := by
    simp only [sub_sq, mul_pow, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum, ← mul_assoc]
    ring
  have hlow : (Z.card : ℝ)*t^2 ≤ ∑ y ∈ L, (b*c y-t)^2 := by
    calc
      _ = ∑ _y ∈ Z, t^2 := by simp [nsmul_eq_mul]
      _ = ∑ y ∈ Z, (b*c y-t)^2 := by
        apply Finset.sum_congr rfl
        intro y hy
        have hzero : c y = 0 := Finset.sum_eq_zero
          (fun x hx => by simp [flag, havoid x hx y hy])
        rw [hzero]
        ring
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Z)
        (fun _ _ _ => sq_nonneg _)
  rw [he, hm, hsize] at hlow
  change (Z.card : ℝ)*t ≤ b^2*(b-1)
  by_contra! hbad
  have h₁ := mul_lt_mul_of_pos_right hbad htpos
  have h₂ := mul_le_mul_of_nonneg_left hu (sq_nonneg b)
  nlinarith

end AffineExchange



end Problem
