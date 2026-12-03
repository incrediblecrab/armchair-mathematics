import Mathlib

namespace Problem

structure IsOriented {V : Type} (r : V → V → Prop) : Prop where
  loopless : ∀ v, ¬ r v v
  asymmetric : ∀ {u v}, r u v → ¬ r v u

noncomputable def firstNeighbors {V : Type} [Fintype V] (r : V → V → Prop) (v : V) :
    Finset V := by
  classical
  exact Finset.univ.filter (r v)

noncomputable def secondNeighbors {V : Type} [Fintype V] (r : V → V → Prop) (v : V) :
    Finset V := by
  classical
  exact Finset.univ.filter (fun w =>
    w ≠ v ∧ ¬ r v w ∧ ∃ u, r v u ∧ r u w)

def P : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (r : V → V → Prop), IsOriented r →
    ∃ v, (firstNeighbors r v).card ≤ (secondNeighbors r v).card


-- from e01/library/l00
namespace Problem

noncomputable def signedNeighbor {V : Type} [Fintype V]
    (r : V → V → Prop) (i j : V) : ℤ := by
  classical
  exact (if j ∈ firstNeighbors r i then 1 else 0) -
    (if j ∈ secondNeighbors r i then 1 else 0)

theorem signedNeighbor_row {V : Type} [Fintype V]
    (r : V → V → Prop) (i : V) :
    (∑ j, signedNeighbor r i j) =
      ((firstNeighbors r i).card : ℤ) - (secondNeighbors r i).card := by
  classical
  have hf (s : Finset V) : Finset.univ.filter (fun j => j ∈ s) = s := by
    ext j
    simp
  simp only [signedNeighbor, Finset.sum_sub_distrib, ← Finset.sum_filter,
    hf, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem secondNeighbors_pullback {V W : Type} [Fintype V] [Fintype W]
    {r : V → V → Prop} (h : IsOriented r) {p : W → V}
    (hp : Function.Surjective p) (a b : W) :
    b ∈ secondNeighbors (fun u v => r (p u) (p v)) a ↔
      p b ∈ secondNeighbors r (p a) := by
  classical
  simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, hab, c, hac, hcb⟩
    refine ⟨?_, hab, p c, hac, hcb⟩
    intro he
    exact h.asymmetric hac (by simpa only [he] using hcb)
  · rintro ⟨hne, hab, k, hak, hkb⟩
    obtain ⟨c, rfl⟩ := hp k
    exact ⟨fun he => hne (congrArg p he), hab, c, hak, hkb⟩

theorem good_of_blowup_dual {V W : Type} [Fintype V] [Fintype W]
    {r : V → V → Prop} (h : IsOriented r) {p : W → V}
    (hp : Function.Surjective p) (y : V → ℤ)
    (hy : ∀ i, 0 ≤ y i) (hpos : ∃ i, 0 < y i)
    (hd : ∀ j, (∑ i, y i * signedNeighbor r i j) ≤ 0) :
    ∃ a : W,
      (firstNeighbors (fun u v => r (p u) (p v)) a).card ≤
      (secondNeighbors (fun u v => r (p u) (p v)) a).card := by
  classical
  let R : W → W → Prop := fun u v => r (p u) (p v)
  change ∃ a, (firstNeighbors R a).card ≤ (secondNeighbors R a).card
  by_contra! hbad
  have gaps (i : V) : 0 < ∑ b : W, signedNeighbor r i (p b) := by
    obtain ⟨a, rfl⟩ := hp i
    have e (b : W) : signedNeighbor R a b = signedNeighbor r (p a) (p b) := by
      simp only [R, signedNeighbor, secondNeighbors_pullback h hp a b,
        firstNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
    simp_rw [← e]
    rw [signedNeighbor_row]
    exact sub_pos.mpr (by exact_mod_cast hbad a)
  obtain ⟨i, hi⟩ := hpos
  have hsum : 0 < ∑ j : V, y j * (∑ b : W, signedNeighbor r j (p b)) :=
    Finset.sum_pos' (fun j _ => mul_nonneg (hy j) (gaps j).le)
      ⟨i, Finset.mem_univ _, mul_pos hi (gaps i)⟩
  simp_rw [Finset.mul_sum] at hsum
  rw [Finset.sum_comm] at hsum
  exact (not_lt_of_ge (Finset.sum_nonpos (fun b _ => hd (p b)))) hsum

end Problem

-- from e01/library/l01
namespace Problem

theorem clone_cardinalities {V : Type} [Fintype V] {r : V → V → Prop}
    (hr : IsOriented r) (x : V → ℕ) (hx : ∀ i, 0 < x i)
    (a : Σ i : V, Fin (x i)) :
    let R := fun b c : (Σ i : V, Fin (x i)) => r b.1 c.1
    (firstNeighbors R a).card = (firstNeighbors r a.1).sum x ∧
    (secondNeighbors R a).card = (secondNeighbors r a.1).sum x := by
  classical
  let R := fun b c : (Σ i : V, Fin (x i)) => r b.1 c.1
  let blocks (s : Finset V) := s.sigma fun i => (Finset.univ : Finset (Fin (x i)))
  change (firstNeighbors R a).card = _ ∧ (secondNeighbors R a).card = _
  have count (s : Finset V) : (blocks s).card = s.sum x := by
    simp [blocks, Finset.card_sigma]
  have ef : firstNeighbors R a = blocks (firstNeighbors r a.1) := by
    apply Finset.ext
    rintro ⟨j, k⟩
    simp [firstNeighbors, blocks, R]
  have es : secondNeighbors R a = blocks (secondNeighbors r a.1) := by
    apply Finset.ext
    rintro ⟨j, k⟩
    simp only [blocks, Finset.mem_sigma, secondNeighbors, Finset.mem_filter,
      Finset.mem_univ, true_and, and_true, R]
    constructor
    · rintro ⟨_, hn, b, hab, hbj⟩
      refine ⟨?_, hn, b.1, hab, hbj⟩
      intro he
      exact hr.asymmetric hab (by simpa only [he] using hbj)
    · rintro ⟨hne, hn, i, hai, hij⟩
      exact ⟨fun he => hne (congrArg (fun b : (Σ j : V, Fin (x j)) => b.1) he),
        hn, ⟨i, ⟨0, hx i⟩⟩, hai, hij⟩
  rw [ef, es]
  exact ⟨count _, count _⟩

theorem P_iff_positive_weights :
    P ↔ ∀ (V : Type) [Fintype V] [Nonempty V] (r : V → V → Prop),
      IsOriented r → ∀ x : V → ℕ, (∀ i, 0 < x i) →
      ∃ i, (firstNeighbors r i).sum x ≤ (secondNeighbors r i).sum x := by
  classical
  constructor
  · intro hp V _ _ r hr x hx
    let W := Σ i : V, Fin (x i)
    let p : W → V := fun b => b.1
    let R : W → W → Prop := fun b c => r (p b) (p c)
    letI : Nonempty W := ⟨⟨Classical.choice ‹Nonempty V›, ⟨0, hx _⟩⟩⟩
    have hR : IsOriented R :=
      ⟨fun b => hr.loopless (p b), fun {_ _} hbc => hr.asymmetric hbc⟩
    obtain ⟨a, ha⟩ := hp W R hR
    obtain ⟨ef, es⟩ := clone_cardinalities hr x hx a
    refine ⟨p a, ?_⟩
    calc
      _ = (firstNeighbors R a).card := ef.symm
      _ ≤ (secondNeighbors R a).card := ha
      _ = _ := es
  · intro hw V _ _ r hr
    obtain ⟨i, hi⟩ := hw V r hr (fun _ => 1) (fun _ => by decide)
    exact ⟨i, by simpa [Finset.sum_const] using hi⟩

theorem notP_of_weighted_gap {V : Type} [Fintype V] [Nonempty V]
    {r : V → V → Prop} (hr : IsOriented r) (x : V → ℕ)
    (hx : ∀ i, 0 < x i)
    (hgap : ∀ i, (secondNeighbors r i).sum x < (firstNeighbors r i).sum x) :
    ¬ P := by
  intro hp
  obtain ⟨i, hi⟩ := P_iff_positive_weights.mp hp V r hr x hx
  exact (not_lt_of_ge hi) (hgap i)

end Problem

-- from e02/library/l00
namespace HallPaley

abbrev X := Fin 10

def r (a b : X) : Prop :=
  (b.val + 11 - a.val) % 11 ∈ ({1, 3, 4, 5, 9} : Finset ℕ)

instance (a b : X) : Decidable (r a b) := by
  unfold r
  infer_instance

def F (v : X) : Finset X := Finset.univ.filter (r v)

def ball (U : Finset X) : Finset X := U ∪ U.biUnion F

def H : Finset X := {0, 2, 3, 4, 8}

def tri : Finset X := {0, 3, 8}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem strict_hall :
    ∀ v ∈ H, ∀ U ∈ (F v).powerset, U.Nonempty → U ≠ F v →
      2 * U.card < (ball U).card := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cycle_data :
    r 0 3 ∧ r 3 8 ∧ r 8 0 ∧ tri ⊆ H ∧
    (∀ v ∈ H, ∀ x ∈ F v, ball ((F v).erase x) = ball (F v)) ∧
    (∀ w : X, ∃ v ∈ H, w ∈ F v) ∧
    (2 ∈ H \ tri ∧ 2 * ((F 2) \ tri).card ≤ ((ball ((F 2) \ tri)) \ tri).card) := by
  decide

end HallPaley

namespace InversePruning

variable {V : Type} [Fintype V]

noncomputable def gap (r : V → V → Prop) (w : V → ℚ) (v : V) : ℚ :=
  (firstNeighbors r v).sum w - (secondNeighbors r v).sum w

def Obstruct (r : V → V → Prop) : Prop :=
  ∃ w : V → ℚ, (∀ v, 0 < w v) ∧ ∀ v, 0 < gap r w v

noncomputable def edges (r : V → V → Prop) : Finset (V × V) := by
  classical
  exact Finset.univ.filter fun p => r p.1 p.2

def ArcMin (r : V → V → Prop) : Prop :=
  ∀ s : V → V → Prop, IsOriented s → (edges s).card < (edges r).card → ¬ Obstruct s

theorem gap_comb (r : V → V → Prop) (p q : ℚ) (x y : V → ℚ) (v : V) :
    gap r (fun i => p * x i + q * y i) v = p * gap r x v + q * gap r y v := by
  simp only [gap, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private theorem memF {r : V → V → Prop} {a b : V} :
    b ∈ firstNeighbors r a ↔ r a b := by classical simp [firstNeighbors]

private theorem memS {r : V → V → Prop} {a b : V} :
    b ∈ secondNeighbors r a ↔ b ≠ a ∧ ¬ r a b ∧ ∃ c, r a c ∧ r c b := by
  classical simp [secondNeighbors]

theorem unchanged_tail {r s : V → V → Prop} {i : V}
    (hsub : ∀ a b, s a b → r a b) (hrow : ∀ b, r i b → s i b)
    {z : V → ℚ} (hz : ∀ b, 0 ≤ z b) : gap r z i ≤ gap s z i := by
  have hf : firstNeighbors s i = firstNeighbors r i := by
    ext b
    rw [memF, memF]
    exact ⟨hsub i b, hrow b⟩
  have hs : secondNeighbors s i ⊆ secondNeighbors r i := by
    intro b hb
    obtain ⟨hne, hn, c, hic, hcb⟩ := memS.mp hb
    exact memS.mpr ⟨hne, fun h => hn (hrow b h), c, hsub i c hic, hsub c b hcb⟩
  unfold gap
  rw [hf]
  exact sub_le_sub_left (Finset.sum_le_sum_of_subset_of_nonneg hs (fun b _ _ => hz b)) _

theorem pair_dual (f g : V → ℚ)
    (h : ∀ (j k : V) (a b : ℚ), 0 ≤ a → 0 ≤ b →
      0 < a * f j + b * f k → a * g j + b * g k ≤ 0) :
    ∃ p q : ℚ, 0 ≤ p ∧ 0 ≤ q ∧ 0 < p + q ∧ ∀ k, p * f k + q * g k ≤ 0 := by
  classical
  by_cases hex : ∃ j, 0 < f j
  · let S := Finset.univ.filter fun j => 0 < f j
    have mem (j : V) : j ∈ S ↔ 0 < f j := by simp [S]
    obtain ⟨j₀, hj₀⟩ := hex
    obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image S (fun k => -g k / f k)
      ⟨j₀, (mem j₀).mpr hj₀⟩
    have hfj := (mem j).mp hj
    have hgj : g j ≤ 0 := by
      simpa using h j j 1 0 zero_le_one le_rfl (by simpa using hfj)
    let p := -g j / f j
    have hp : 0 ≤ p := div_nonneg (neg_nonneg.mpr hgj) hfj.le
    have he : g j = -p * f j := by
      have hh : p * f j = -g j := (eq_div_iff hfj.ne').mp rfl
      linarith
    refine ⟨p, 1, hp, zero_le_one, by linarith, fun k => ?_⟩
    rw [one_mul]
    by_cases hfk : 0 < f k
    · have hle : p ≤ -g k / f k := hmin k ((mem k).mpr hfk)
      linarith [(le_div_iff₀ hfk).mp hle]
    · by_contra! hd
      let d := p * f k + g k
      let a := -f k * (p + 1) + d
      let b := f j * (p + 1)
      have hd' : 0 < d := hd
      have hp' : 0 ≤ p + 1 := by linarith
      have ha : 0 ≤ a := add_nonneg (mul_nonneg (neg_nonneg.mpr (le_of_not_gt hfk)) hp') hd'.le
      have hb : 0 ≤ b := mul_nonneg hfj.le hp'
      have ef : a * f j + b * f k = f j * d := by dsimp only [a, b]; ring
      have eg : a * g j + b * g k = f j * d := by rw [he]; dsimp only [a, b, d]; ring
      have hbad := h j k a b ha hb (ef ▸ mul_pos hfj hd')
      rw [eg] at hbad
      exact (not_lt_of_ge hbad) (mul_pos hfj hd')
  · push_neg at hex
    exact ⟨1, 0, zero_le_one, le_rfl, by norm_num, fun k => by simpa using hex k⟩

theorem two_tail_dual {r s : V → V → Prop} (ho : Obstruct r) (hm : ArcMin r)
    (hs : IsOriented s) (hlt : (edges s).card < (edges r).card)
    (hsub : ∀ a b, s a b → r a b) (v w : V)
    (hrow : ∀ i, i ≠ v → i ≠ w → ∀ b, r i b → s i b)
    (B : Matrix V V ℚ) (hB : ∀ i j, 0 ≤ B i j)
    (hcol : ∀ i j, 0 ≤ gap r (fun a => B a j) i) :
    ∃ p q : ℚ, 0 ≤ p ∧ 0 ≤ q ∧ 0 < p + q ∧
      ∀ j, p * gap s (fun a => B a j) v + q * gap s (fun a => B a j) w ≤ 0 := by
  apply pair_dual
  intro j k a b ha hb hv
  by_contra! hw
  obtain ⟨x, hx, hgx⟩ := ho
  let z := fun i => a * B i j + b * B i k
  have hz (i : V) : 0 ≤ z i := add_nonneg (mul_nonneg ha (hB i j)) (mul_nonneg hb (hB i k))
  have hzv : 0 < gap s z v := by dsimp only [z]; rwa [gap_comb]
  have hzw : 0 < gap s z w := by dsimp only [z]; rwa [gap_comb]
  let t (i : V) := -gap s x i / gap s z i
  let m := max 0 (max (t v) (t w))
  let q := m + 1
  have hm₀ : 0 ≤ m := le_max_left _ _
  have hq : 0 ≤ q := by dsimp only [q]; linarith
  have hm₁ : m < q := by dsimp only [q]; linarith
  have rescue (i : V) (hi : 0 < gap s z i) (ht : t i ≤ m) :
      0 < gap s x i + q * gap s z i := by
    have hdiv : -gap s x i / gap s z i < q := ht.trans_lt hm₁
    linarith [(div_lt_iff₀ hi).mp hdiv]
  apply hm s hs hlt
  refine ⟨fun i => 1 * x i + q * z i, fun i => ?_, fun i => ?_⟩
  · simpa only [one_mul] using add_pos_of_pos_of_nonneg (hx i) (mul_nonneg hq (hz i))
  · rw [gap_comb, one_mul]
    by_cases hiv : i = v
    · subst i
      exact rescue v hzv ((le_max_left _ _).trans (le_max_right _ _))
    by_cases hiw : i = w
    · subst i
      exact rescue w hzw ((le_max_right _ _).trans (le_max_right _ _))
    have hx' := (hgx i).trans_le (unchanged_tail hsub (hrow i hiv hiw) (fun d => (hx d).le))
    have hz' : 0 ≤ gap r z i := by
      dsimp only [z]
      rw [gap_comb]
      exact add_nonneg (mul_nonneg ha (hcol i j)) (mul_nonneg hb (hcol i k))
    exact add_pos_of_pos_of_nonneg hx'
      (mul_nonneg hq (hz'.trans (unchanged_tail hsub (hrow i hiv hiw) hz)))

end InversePruning



end Problem
