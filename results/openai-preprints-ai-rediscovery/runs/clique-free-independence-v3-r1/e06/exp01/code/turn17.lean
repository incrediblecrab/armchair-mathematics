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

def marked (sign : F → Bool) (l : F × F) : Vertex F :=
  .inr (l.1, l.2, sign l.1)

theorem marked_inj (sign : F → Bool) : Function.Injective (marked sign) := by
  rintro ⟨s,t⟩ ⟨j,w⟩ he
  simp [marked] at he
  exact Prod.ext he.1 he.2.1

theorem uniform_sign {I : Finset (Vertex F)}
    (hi : (graph F).IsIndepSet (I : Set (Vertex F))) :
    ∃ sign : F → Bool, ∀ s t : F, ∀ a : Bool, Sum.inr (s,t,a) ∈ I → a = sign s := by
  classical
  let sign : F → Bool := fun s => decide (∃ t : F, Sum.inr (s,t,true) ∈ I)
  refine ⟨sign, ?_⟩
  intro s t a ha
  cases a with
  | true =>
    have h : ∃ t : F, Sum.inr (s,t,true) ∈ I := ⟨t,ha⟩
    simp [sign,h]
  | false =>
    have h : ¬∃ w : F, Sum.inr (s,w,true) ∈ I := by
      rintro ⟨w, hw⟩
      have hedge : (graph F).Adj (.inr (s,t,false)) (.inr (s,w,true)) :=
        ⟨rfl, by change false ≠ true; decide⟩
      exact hi ha hw ((graph F).ne_of_adj hedge) hedge
    simp [sign,h]

variable [Fintype F]

noncomputable def pointsOn (I : Finset (Vertex F)) : Finset (F × F) := by
  classical
  exact Finset.univ.filter (fun u => Sum.inl u ∈ I)

noncomputable def linesOn (I : Finset (Vertex F)) (sign : F → Bool) : Finset (F × F) := by
  classical
  exact Finset.univ.filter (fun l => marked sign l ∈ I)

theorem mem_pointsOn {I : Finset (Vertex F)} {u : F × F} :
    u ∈ pointsOn I ↔ Sum.inl u ∈ I := by classical simp [pointsOn]

theorem mem_linesOn {I : Finset (Vertex F)} {sign : F → Bool} {l : F × F} :
    l ∈ linesOn I sign ↔ marked sign l ∈ I := by classical simp [linesOn]

theorem pure_available {W : Finset (Vertex F)} (sign : F → Bool) :
    ∃ J ⊆ W, (graph F).IsIndepSet (J : Set (Vertex F)) ∧ J.card = (linesOn W sign).card := by
  classical
  refine ⟨(linesOn W sign).image (marked sign), ?_, ?_, Finset.card_image_of_injective _ (marked_inj sign)⟩
  · intro y hy
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hy
    exact mem_linesOn.mp hl
  · intro x hx y hy _ hxy
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hy
    change l.1 = k.1 ∧ sign l.1 ≠ sign k.1 at hxy
    exact hxy.2 (congrArg sign hxy.1)

theorem sampled_split {W I : Finset (Vertex F)} (hIW : I ⊆ W)
    (hi : (graph F).IsIndepSet (I : Set (Vertex F))) :
    ∃ sign : F → Bool, I.card = (pointsOn I).card + (linesOn I sign).card ∧
      linesOn I sign ⊆ linesOn W sign ∧
      ∀ u ∈ pointsOn I, ∀ l ∈ linesOn I sign, u.2 ≠ l.1*u.1+l.2 := by
  classical
  obtain ⟨sign,hsg⟩ := uniform_sign hi
  let P : F × F → Vertex F := Sum.inl
  have he : I = (pointsOn I).image P ∪ (linesOn I sign).image (marked sign) := by
    ext x
    constructor
    · intro hx
      cases x with
      | inl u =>
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u,mem_pointsOn.mpr hx,rfl⟩)
      | inr l =>
        obtain ⟨s,t,a⟩ := l
        obtain rfl := (hsg s t a hx).symm
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(s,t),mem_linesOn.mpr hx,rfl⟩)
    · intro hx
      rcases Finset.mem_union.mp hx with hp | hl
      · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
        exact mem_pointsOn.mp hu
      · obtain ⟨l,hl',rfl⟩ := Finset.mem_image.mp hl
        exact mem_linesOn.mp hl'
  have hd : Disjoint ((pointsOn I).image P) ((linesOn I sign).image (marked sign)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨l,_,he⟩ := Finset.mem_image.mp hy
    cases he
  refine ⟨sign, ?_, fun l hl => mem_linesOn.mpr (hIW (mem_linesOn.mp hl)), ?_⟩
  · calc
      I.card = _ := congrArg Finset.card he
      _ = _ := by rw [Finset.card_union_of_disjoint hd,
        Finset.card_image_of_injective _ (show Function.Injective P from Sum.inl_injective),
        Finset.card_image_of_injective _ (marked_inj sign)]
  · intro u hu l hl heq
    have hedge : (graph F).Adj (.inl u) (marked sign l) := heq
    exact hi (mem_pointsOn.mp hu) (mem_linesOn.mp hl) ((graph F).ne_of_adj hedge) hedge

noncomputable def hitLines (T L : Finset (F × F)) : Finset (F × F) := by
  classical
  exact L.filter (fun l => ∃ u ∈ T, u.2 = l.1*u.1+l.2)

theorem exchange_pure_phase_gap {b t z m a : ℝ} (hb : 0 < b) (hz : 0 ≤ z)
    (ht : 4*b ≤ t) (hmiss : z*t ≤ b^2*(b-1)) (hpoints : t ≤ a)
    (hgap : a + 4*b < m) (hm : b^2/2 ≤ m) : t + z < m := by
  by_cases h : t ≤ b^2/4
  · have hlt : z < b^2/4 := by
      by_contra! hbad
      have hh := mul_le_mul hbad ht (by linarith : 0 ≤ 4*b) hz
      nlinarith [sq_pos_of_pos hb]
    linarith
  · have hlt : z < 4*b := by
      by_contra! hbad
      have hh := mul_le_mul hbad (le_of_not_ge h) (by positivity : 0 ≤ b^2/4) hz
      nlinarith [sq_pos_of_pos hb]
    linarith

theorem sampled_purity_certificate {W I : Finset (Vertex F)} (hIW : I ⊆ W)
    (hi : (graph F).IsIndepSet (I : Set (Vertex F)))
    (hopt : ∀ J ⊆ W, (graph F).IsIndepSet (J : Set (Vertex F)) → J.card ≤ I.card)
    (b : ℝ) (hb : 0 < b) (σ : F → Bool)
    (hgap : ((pointsOn W).card : ℝ) + 4*b < (linesOn W σ).card)
    (hm : b^2/2 ≤ ((linesOn W σ).card : ℝ))
    (hsmall : ∀ T ⊆ pointsOn W, T.Nonempty → (T.card : ℝ) < 4*b →
      ∀ sign : F → Bool, T.card < (hitLines T (linesOn W sign)).card)
    (hmiss : ∀ T Z : Finset (F × F), T.Nonempty →
      (∀ u ∈ T, ∀ l ∈ Z, u.2 ≠ l.1*u.1+l.2) →
      (Z.card : ℝ) * T.card ≤ b^2*(b-1)) :
    pointsOn I = ∅ := by
  classical
  by_contra hn
  have hne := Finset.nonempty_iff_ne_empty.mpr hn
  obtain ⟨sign, hc, hsub, havoid⟩ := sampled_split hIW hi
  have hT : pointsOn I ⊆ pointsOn W := fun u hu => mem_pointsOn.mpr (hIW (mem_pointsOn.mp hu))
  have hdom (s : F → Bool) : (linesOn W s).card ≤ I.card := by
    obtain ⟨J,hJW,hJi,hJc⟩ := pure_available (W := W) s
    exact hJc ▸ hopt J hJW hJi
  by_cases hs : ((pointsOn I).card : ℝ) < 4*b
  · let H := hitLines (pointsOn I) (linesOn W sign)
    have hex : (pointsOn I).card < H.card := hsmall _ hT hne hs sign
    have hd : Disjoint H (linesOn I sign) := by
      apply Finset.disjoint_left.mpr
      intro l hl hl'
      obtain ⟨_,u,hu,he⟩ := Finset.mem_filter.mp hl
      exact havoid u hu l hl' he
    have hHU : H ∪ linesOn I sign ⊆ linesOn W sign :=
      Finset.union_subset (fun l hl => (Finset.mem_filter.mp hl).1) hsub
    have hcount := Finset.card_le_card hHU
    rw [Finset.card_union_of_disjoint hd] at hcount
    have := hdom sign
    omega
  · have hlt := exchange_pure_phase_gap hb (Nat.cast_nonneg (linesOn I sign).card)
      (le_of_not_gt hs) (hmiss _ _ hne havoid)
      (show ((pointsOn I).card : ℝ) ≤ (pointsOn W).card by exact_mod_cast Finset.card_le_card hT)
      hgap hm
    have hnat : (pointsOn I).card + (linesOn I sign).card < (linesOn W σ).card := by
      exact_mod_cast hlt
    have := hdom σ
    omega

end AffineExchange



end Problem
