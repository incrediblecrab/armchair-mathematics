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

namespace TemplateAxes

abbrev Vertex (B F : Type*) := B × F × F

variable {B F I A : Type*} [Field F]

def line (b : B → F) (d : F) (x : Vertex B F) : F × F :=
  (x.2.1 - d * b x.1, x.2.2 - d^2 * b x.1)

def point (b : B → F) (d : F) (l : F × F) (u : B) : Vertex B F :=
  (u, l.1 + d * b u, l.2 + d^2 * b u)

@[simp] theorem line_point (b : B → F) (d : F) (l : F × F) (u : B) :
    line b d (point b d l u) = l := by
  rcases l with ⟨s,t⟩
  simp [line, point]

@[simp] theorem point_line (b : B → F) (d : F) (x : Vertex B F) :
    point b d (line b d x) x.1 = x := by
  rcases x with ⟨u,s,t⟩
  simp [line, point]

private theorem line_step {b : B → F} {d : F} {x y : Vertex B F}
    (h : line b d x = line b d y) : Problem.IncidenceAxes.Step b d x y := by
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  dsimp only [line] at h₁ h₂
  constructor
  · linear_combination -h₁
  · linear_combination -h₂

private theorem unique_axis {b : B → F} (hb : Function.Injective b)
    {i j : F} {x y : Vertex B F} (hne : x ≠ y)
    (hi : line b i x = line b i y) (hj : line b j x = line b j y) : i = j := by
  have hn : b y.1 - b x.1 ≠ 0 := by
    intro hz
    have he : x.1 = y.1 := hb (sub_eq_zero.mp hz).symm
    apply hne
    calc
      x = point b i (line b i x) x.1 := (point_line _ _ _).symm
      _ = point b i (line b i y) y.1 := by rw [hi, he]
      _ = y := point_line _ _ _
  have u := line_step hi
  have v := line_step hj
  have e : (i-j) * (b y.1 - b x.1) = 0 := by
    linear_combination v.1 - u.1
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right hn)

def graph (H : SimpleGraph A) (b : B → F) (d : I → F)
    (f : Vertex B F → I → A) : SimpleGraph (Vertex B F) where
  Adj x y := ∃ i, line b (d i) x = line b (d i) y ∧ H.Adj (f x i) (f y i)
  symm := by
    first | constructor; intro x y h | intro x y h
    obtain ⟨i, hi, ha⟩ := h
    exact ⟨i, hi.symm, ha.symm⟩
  loopless := by
    first | constructor; intro x h | intro x h
    obtain ⟨i, _, ha⟩ := h
    exact ha.ne rfl

theorem graph_cliqueFree (H : SimpleGraph A) {b : B → F} {d : I → F}
    (hb : Function.Injective b) (hd : Function.Injective d)
    (f : Vertex B F → I → A) {r : ℕ} (hr : 2 ≤ r) (hH : H.CliqueFree r) :
    (graph H b d f).CliqueFree r := by
  classical
  intro S hS
  have hcard : S.card = r := hS.2
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
  obtain ⟨i, hi, _⟩ := hS.1 hx hy hxy
  have hline (z : Vertex B F) (hz : z ∈ S) :
      line b (d i) x = line b (d i) z := by
    by_cases ex : x = z
    · rw [ex]
    by_cases ey : y = z
    · exact ey ▸ hi
    obtain ⟨j, hj, _⟩ := hS.1 hx hz ex
    obtain ⟨k, hk, _⟩ := hS.1 hy hz ey
    rcases Problem.IncidenceAxes.triangle_axes hb
        (line_step hi) (line_step hj) (line_step hk) hxy with e | e
    · simpa only [e] using hj
    · exact hi.trans (by simpa only [e] using hk)
  have hadj {u v : Vertex B F} (hu : u ∈ S) (hv : v ∈ S) (hn : u ≠ v) :
      H.Adj (f u i) (f v i) := by
    obtain ⟨j, hj, ha⟩ := hS.1 hu hv hn
    have e : j = i := hd (unique_axis hb hn hj ((hline u hu).symm.trans (hline v hv)))
    exact e ▸ ha
  have himage : H.IsNClique r (S.image (fun z => f z i)) := by
    constructor
    · intro u hu v hv hne
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
      exact hadj hz hw (fun e => hne (congrArg (fun t => f t i) e))
    · calc
        _ = S.card := Finset.card_image_of_injOn (by
          intro z hz w hw e
          by_contra hn
          exact (hadj hz hw hn).ne e)
        _ = r := hcard
  first | exact hH _ himage | exact hH himage

/-- An exact decomposition of the ordered edges. In particular, counting edges
line by line costs no multiplicity factor, even for unbalanced labellings. -/
noncomputable def dartEquiv (H : SimpleGraph A) {b : B → F} {d : I → F}
    (hb : Function.Injective b) (hd : Function.Injective d) (f : Vertex B F → I → A) :
    (Σ p : I × (F × F), {uv : B × B //
      H.Adj (f (point b (d p.1) p.2 uv.1) p.1)
            (f (point b (d p.1) p.2 uv.2) p.1)}) ≃
      {xy : Vertex B F × Vertex B F // (graph H b d f).Adj xy.1 xy.2} := by
  let send (q : Σ p : I × (F × F), {uv : B × B //
      H.Adj (f (point b (d p.1) p.2 uv.1) p.1)
            (f (point b (d p.1) p.2 uv.2) p.1)}) :
      {xy : Vertex B F × Vertex B F // (graph H b d f).Adj xy.1 xy.2} :=
    ⟨(point b (d q.1.1) q.1.2 q.2.val.1, point b (d q.1.1) q.1.2 q.2.val.2),
      ⟨q.1.1, by simp, q.2.property⟩⟩
  apply Equiv.ofBijective send
  constructor
  · rintro ⟨⟨i,l⟩,⟨⟨u,v⟩,huv⟩⟩ ⟨⟨j,m⟩,⟨⟨s,t⟩,hst⟩⟩ e
    have ep := congrArg Subtype.val e
    change (point b (d i) l u, point b (d i) l v) =
      (point b (d j) m s, point b (d j) m t) at ep
    have ex := congrArg Prod.fst ep
    have ey := congrArg Prod.snd ep
    change point b (d i) l u = point b (d j) m s at ex
    change point b (d i) l v = point b (d j) m t at ey
    have hn : point b (d i) l u ≠ point b (d i) l v :=
      fun h => huv.ne (congrArg (fun x => f x i) h)
    have hj : line b (d j) (point b (d i) l u) =
        line b (d j) (point b (d i) l v) := by rw [ex, ey]; simp
    have hij : i = j := hd (unique_axis hb hn (by simp) hj)
    subst j
    have hl : l = m := by simpa only [line_point] using congrArg (line b (d i)) ex
    subst m
    have eu : u = s := congrArg Prod.fst ex
    have ev : v = t := congrArg Prod.fst ey
    subst s
    subst t
    rfl
  · rintro ⟨⟨x,y⟩,h⟩
    obtain ⟨i, hi, ha⟩ := h
    let l := line b (d i) x
    have ex : point b (d i) l x.1 = x := point_line _ _ _
    have ey : point b (d i) l y.1 = y := by
      dsimp only [l]
      rw [hi, point_line]
    refine ⟨⟨(i,l), ⟨(x.1,y.1), ?_⟩⟩, ?_⟩
    · change H.Adj (f (point b (d i) l x.1) i) (f (point b (d i) l y.1) i)
      rwa [ex, ey]
    · apply Subtype.ext
      change (point b (d i) l x.1, point b (d i) l y.1) = (x,y)
      rw [ex, ey]

end TemplateAxes



end Problem
