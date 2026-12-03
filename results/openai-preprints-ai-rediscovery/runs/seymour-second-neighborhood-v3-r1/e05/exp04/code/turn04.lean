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

namespace ThreeResiduals

-- Rows are (p,-a,-b), (-c,q,-d), (-e,-f,r).
def delta (p q r a b c d e f : ℚ) : ℚ :=
  p*q*r - a*c*r - b*e*q - d*f*p - a*d*e - b*c*f

theorem det_formula (p q r a b c d e f : ℚ) :
    Matrix.det (!![p, -a, -b; -c, q, -d; -e, -f, r] : Matrix (Fin 3) (Fin 3) ℚ) =
      delta p q r a b c d e f := by
  rw [Matrix.det_fin_three]
  simp [delta] <;> ring

-- Row sums of the adjugate. When delta > 0, all three are positive
-- and multiplication by the residual gives delta times the all-ones vector.
theorem positive_test (p q r a b c d e f : ℚ)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hdet : 0 < delta p q r a b c d e f) :
    ∃ u v w : ℚ, 0 < u ∧ 0 < v ∧ 0 < w ∧
      p*u-a*v-b*w = delta p q r a b c d e f ∧
      q*v-c*u-d*w = delta p q r a b c d e f ∧
      r*w-e*u-f*v = delta p q r a b c d e f := by
  have force (k m s : ℚ) (hk : 0 ≤ k) (hs : 0 ≤ s)
      (h : delta p q r a b c d e f = k*m-s) : 0 < m := by
    by_contra! hn
    linarith only [hdet, h, hs, mul_nonpos_of_nonneg_of_nonpos hk hn]
  have h₀ : 0 < q*r-d*f :=
    force p _ (a*c*r+b*e*q+a*d*e+b*c*f) hp.le (by positivity)
      (by unfold delta; ring)
  have h₁ : 0 < p*r-b*e :=
    force q _ (a*c*r+d*f*p+a*d*e+b*c*f) hq.le (by positivity)
      (by unfold delta; ring)
  have h₂ : 0 < p*q-a*c :=
    force r _ (b*e*q+d*f*p+a*d*e+b*c*f) hr.le (by positivity)
      (by unfold delta; ring)
  refine ⟨(q*r-d*f)+(a*r+b*f)+(a*d+b*q),
    (p*r-b*e)+(c*r+d*e)+(p*d+b*c),
    (p*q-a*c)+(c*f+q*e)+(p*f+a*e), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg h₀ (by positivity)) (by positivity)
  · exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg h₁ (by positivity)) (by positivity)
  · exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg h₂ (by positivity)) (by positivity)
  all_goals unfold delta; ring

theorem glue_iff (p q r a b c d e f : ℚ)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) :
    (∃ x y z : ℚ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ 0 < x+y+z ∧
      p*x-c*y-e*z ≤ 0 ∧ q*y-a*x-f*z ≤ 0 ∧ r*z-b*x-d*y ≤ 0) ↔
      delta p q r a b c d e f ≤ 0 := by
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,hs,h₀,h₁,h₂⟩
    by_contra! hdet
    obtain ⟨u,v,w,hu,hv,hw,eu,ev,ew⟩ :=
      positive_test p q r a b c d e f hp hq hr ha hb hc hd he hf hdet
    have H : (x+y+z) * delta p q r a b c d e f ≤ 0 := calc
      _ = x*(p*u-a*v-b*w) + y*(q*v-c*u-d*w) + z*(r*w-e*u-f*v) := by
        rw [eu, ev, ew]; ring
      _ = (p*x-c*y-e*z)*u + (q*y-a*x-f*z)*v + (r*z-b*x-d*y)*w := by ring
      _ ≤ 0 := add_nonpos (add_nonpos (mul_nonpos_of_nonpos_of_nonneg h₀ hu.le)
        (mul_nonpos_of_nonpos_of_nonneg h₁ hv.le))
        (mul_nonpos_of_nonpos_of_nonneg h₂ hw.le)
    exact (not_lt_of_ge H) (mul_pos hs hdet)
  · intro hdet
    by_cases hm : 0 < q*r-d*f
    · have h₁ : 0 ≤ a*r+b*f := by positivity
      have h₂ : 0 ≤ a*d+b*q := by positivity
      refine ⟨q*r-d*f, a*r+b*f, a*d+b*q, hm.le, h₁, h₂,
        by linarith only [hm,h₁,h₂], ?_, ?_, ?_⟩
      · calc
          _ = delta p q r a b c d e f := by unfold delta; ring
          _ ≤ 0 := hdet
      · apply le_of_eq; ring
      · apply le_of_eq; ring
    · refine ⟨0,r,d,le_rfl,hr.le,hd,by linarith,?_,?_,?_⟩
      · nlinarith only [mul_nonneg hc hr.le, mul_nonneg he hd]
      · linarith only [not_lt.mp hm, mul_comm d f]
      · apply le_of_eq; ring

end ThreeResiduals



end Problem
