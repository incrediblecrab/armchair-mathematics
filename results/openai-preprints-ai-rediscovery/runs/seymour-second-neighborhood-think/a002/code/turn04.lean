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

-- library carried over from seymour-second-neighborhood-v3-r1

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

-- from e05/library/l00
namespace Problem
namespace PooledGlue

variable {V : Type} [Fintype V]

def residual (R : Matrix V V ℤ) (c : V → ℤ) (j : V) : ℤ :=
  ∑ k, c k * R k j

def Glues (R : Matrix V V ℤ) : Prop :=
  ∃ c : V → ℤ, (∀ k, 0 ≤ c k) ∧ (∃ k, 0 < c k) ∧
    ∀ j, residual R c j ≤ 0

theorem residual_combine (R : Matrix V V ℤ) (a b : ℤ)
    (u v : V → ℤ) (j : V) :
    residual R (fun k => a * u k + b * v k) j =
      a * residual R u j + b * residual R v j := by
  simp only [residual, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem eliminate (R : Matrix V V ℤ) (hoff : ∀ i j, j ≠ i → R i j ≤ 0)
    (hng : ¬ Glues R) (s : Finset V) (i : V) :
    ∃ c : V → ℤ, (∀ k, 0 ≤ c k) ∧ 0 < c i ∧
      (∀ j, j ≠ i → residual R c j ≤ 0) ∧
      (∀ j ∈ s, j ≠ i → residual R c j = 0) := by
  classical
  induction s using Finset.induction_on generalizing i with
  | empty =>
    refine ⟨fun k => if k = i then 1 else 0,
      fun k => by by_cases h : k = i <;> simp [h], by simp, ?_, by simp⟩
    intro j hji
    simpa [residual, ite_mul] using hoff i j hji
  | @insert p s hps ih =>
    obtain ⟨u, hu, hui, huo, huz⟩ := ih i
    by_cases hip : i = p
    · subst i
      exact ⟨u, hu, hui, huo, fun j hj hjp =>
        huz j ((Finset.mem_insert.mp hj).resolve_left hjp) hjp⟩
    obtain ⟨v, hv, hvp, hvo, hvz⟩ := ih p
    let a := residual R v p
    let b := -residual R u p
    have ha : 0 < a := by
      by_contra! h
      apply hng
      refine ⟨v, hv, ⟨p, hvp⟩, fun j => ?_⟩
      by_cases hj : j = p
      · simpa [hj, a] using h
      · exact hvo j hj
    have hb : 0 ≤ b := neg_nonneg.mpr (huo p (Ne.symm hip))
    have hz : a * residual R u p + b * residual R v p = 0 := by
      dsimp [a,b]
      ring
    refine ⟨fun k => a * u k + b * v k,
      fun k => add_nonneg (mul_nonneg ha.le (hu k)) (mul_nonneg hb (hv k)),
      add_pos_of_pos_of_nonneg (mul_pos ha hui) (mul_nonneg hb (hv i)), ?_, ?_⟩
    · intro j hji
      rw [residual_combine]
      by_cases hjp : j = p
      · subst j
        exact hz.le
      · exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha.le (huo j hji))
          (mul_nonpos_of_nonneg_of_nonpos hb (hvo j hjp))
    · intro j hj hji
      rw [residual_combine]
      by_cases hjp : j = p
      · subst j
        exact hz
      · have hjs := (Finset.mem_insert.mp hj).resolve_left hjp
        rw [huz j hjs hji, hvz j hjs hjp]
        ring

variable [DecidableEq V]

theorem positive_multiple (R : Matrix V V ℤ)
    (hoff : ∀ i j, j ≠ i → R i j ≤ 0) (hng : ¬ Glues R) :
    ∃ (C : Matrix V V ℤ) (d : ℤ), 0 < d ∧
      (∀ i j, 0 ≤ C i j) ∧ (∀ i, 0 < C i i) ∧ C * R = d • 1 := by
  choose c hc hci ho hz using eliminate R hoff hng Finset.univ
  let a i := residual R (c i) i
  have ha (i : V) : 0 < a i := by
    by_contra! h
    apply hng
    refine ⟨c i, hc i, ⟨i, hci i⟩, fun j => ?_⟩
    by_cases hj : j = i
    · subst j
      exact h
    · exact ho i j hj
  let m i := ∏ k ∈ (Finset.univ : Finset V).erase i, a k
  have hm (i : V) : 0 < m i := Finset.prod_pos fun k _ => ha k
  refine ⟨Matrix.of (fun i j => m i * c i j), ∏ i, a i,
    Finset.prod_pos (fun i _ => ha i),
    fun i j => mul_nonneg (hm i).le (hc i j),
    fun i => mul_pos (hm i) (hci i), ?_⟩
  ext i j
  change (∑ k, (m i * c i k) * R k j) = _
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  change m i * residual R (c i) j = _
  by_cases he : j = i
  · subst j
    simpa [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, m, a] using
      Finset.prod_erase_mul Finset.univ a (Finset.mem_univ i)
  · simp [hz i j (Finset.mem_univ j) he, Matrix.smul_apply, Ne.symm he]

theorem scalar_swap {A B : Matrix V V ℤ} {d : ℤ} (hd : 0 < d)
    (h : A * B = d • 1) : B * A = d • 1 := by
  have hh := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one] at hh
  have hA : A.det ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hh
    exact (pow_ne_zero _ hd.ne') hh.symm
  have hc : A * (B * A) = A * (d • 1) := by
    rw [← mul_assoc, h, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
  have he : (A.adjugate * A) * (B * A) = (A.adjugate * A) * (d • 1) := by
    simpa only [mul_assoc] using congrArg (fun Z => A.adjugate * Z) hc
  rw [Matrix.adjugate_mul] at he
  simp only [Matrix.smul_mul, one_mul] at he
  ext i j
  apply mul_left_cancel₀ hA
  simpa only [Matrix.smul_apply, smul_eq_mul] using
    congrArg (fun Z : Matrix V V ℤ => Z i j) he

theorem weights_of_no_glue (Y M : Matrix V V ℤ)
    (hY : ∀ i j, 0 ≤ Y i j) (hrow : ∀ i, ∃ j, 0 < Y i j)
    (hoff : ∀ i j, j ≠ i → (Y * M) i j ≤ 0)
    (hng : ¬ Glues (Y * M)) :
    ∃ (x : V → ℤ) (d : ℤ), 0 < d ∧ (∀ i, 0 < x i) ∧
      ∀ i, M.mulVec x i = d := by
  obtain ⟨C,d,hd,hC,hdiag,hCR⟩ := positive_multiple (Y * M) hoff hng
  let X := C * Y
  have hXM : X * M = d • 1 := by simpa only [X, mul_assoc] using hCR
  have hMX := scalar_swap hd hXM
  have hxij (i j : V) : 0 ≤ X i j :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hC i k) (hY k j)
  refine ⟨X.mulVec (fun _ => 1), d, hd, fun i => ?_, fun i => ?_⟩
  · obtain ⟨j,hj⟩ := hrow i
    have hx : 0 < X i j :=
      Finset.sum_pos' (fun k _ => mul_nonneg (hC i k) (hY k j))
        ⟨i, Finset.mem_univ _, mul_pos (hdiag i) hj⟩
    change 0 < ∑ k, X i k * 1
    simpa only [mul_one] using
      (Finset.sum_pos' (fun k _ => hxij i k) ⟨j, Finset.mem_univ _, hx⟩)
  · rw [Matrix.mulVec_mulVec, hMX, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp

theorem glues_iff_global (Y M : Matrix V V ℤ)
    (hY : ∀ i j, 0 ≤ Y i j) (hrow : ∀ i, ∃ j, 0 < Y i j)
    (hoff : ∀ i j, j ≠ i → (Y * M) i j ≤ 0) :
    Glues (Y * M) ↔ Glues M := by
  constructor
  · rintro ⟨c,hc,⟨i,hi⟩,hres⟩
    obtain ⟨j,hj⟩ := hrow i
    let z k := ∑ t, c t * Y t k
    refine ⟨z, fun k => Finset.sum_nonneg fun t _ => mul_nonneg (hc t) (hY t k),
      ⟨j, Finset.sum_pos' (fun t _ => mul_nonneg (hc t) (hY t j))
        ⟨i, Finset.mem_univ _, mul_pos hi hj⟩⟩, fun k => ?_⟩
    calc
      residual M z k = residual (Y * M) c k := by
        simp only [residual, z, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      _ ≤ 0 := hres k
  · rintro ⟨z,hz,⟨i,hi⟩,hres⟩
    by_contra hng
    obtain ⟨x,d,hd,hx,he⟩ := weights_of_no_glue Y M hY hrow hoff hng
    have hgap (k : V) : 0 < ∑ j, M k j * x j := by
      change 0 < M.mulVec x k
      rw [he k]
      exact hd
    have hp : 0 < ∑ k, z k * (∑ j, M k j * x j) :=
      Finset.sum_pos' (fun k _ => mul_nonneg (hz k) (hgap k).le)
        ⟨i, Finset.mem_univ _, mul_pos hi (hgap i)⟩
    apply hp.not_ge
    calc
      _ = ∑ j, residual M z j * x j := by
        simp only [residual, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      _ ≤ 0 := Finset.sum_nonpos fun j _ =>
        mul_nonpos_of_nonpos_of_nonneg (hres j) (hx j).le

theorem surviving_entry {W : Type} [Fintype W] (p : W ↪ V)
    (r : V → V → Prop) (s : W → W → Prop)
    (hsub : ∀ a b, s a b → r (p a) (p b)) (a b : W)
    (hcol : ∀ u, r (p u) (p b) → s u b) :
    Problem.signedNeighbor r (p a) (p b) ≤ Problem.signedNeighbor s a b := by
  classical
  have hf : p b ∈ firstNeighbors r (p a) ↔ b ∈ firstNeighbors s a := by
    simpa [firstNeighbors] using (show r (p a) (p b) ↔ s a b from ⟨hcol a,hsub a b⟩)
  have hs : b ∈ secondNeighbors s a → p b ∈ secondNeighbors r (p a) := by
    simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨hne,hn,u,hu,hb⟩
    exact ⟨fun he => hne (p.injective he), fun he => hn (hcol a he),
      p u, hsub a u hu, hsub u b hb⟩
  simp only [Problem.signedNeighbor, hf]
  by_cases hb : b ∈ secondNeighbors s a
  · simp [hb, hs hb]
  · by_cases hp : p b ∈ secondNeighbors r (p a) <;> simp [hb,hp]

theorem operation_off {W : Type} [Fintype W] (p : W ↪ V)
    (r : V → V → Prop) (s : W → W → Prop) (h : V)
    (hsub : ∀ a b, s a b → r (p a) (p b))
    (hcover : ∀ j, j ≠ h → ∃ b, p b = j)
    (hkeep : ∀ a b, p b ≠ h → r (p a) (p b) → s a b)
    (y : W → ℤ) (hy : ∀ a, 0 ≤ y a)
    (hlocal : ∀ b, (∑ a, y a * Problem.signedNeighbor s a b) ≤ 0)
    (j : V) (hj : j ≠ h) :
    (∑ a, y a * Problem.signedNeighbor r (p a) j) ≤ 0 := by
  obtain ⟨b,rfl⟩ := hcover j hj
  exact (Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left
    (surviving_entry p r s hsub a b (fun u => hkeep u b hj)) (hy a))).trans (hlocal b)

end PooledGlue
end Problem

-- from e05/library/l01
namespace Problem
namespace PooledSupport

variable {H T V : Type} [Fintype H] [Fintype T] [Fintype V]

omit [Fintype V] in
theorem abs_glues (e : H ↪ V) (R : Matrix H V ℚ)
    (hoff : ∀ i j, j ≠ e i → R i j ≤ 0) (l : H → ℚ)
    (hcancel : ∀ i, (∑ k, l k * R k (e i)) = 0) (j : V) :
    (∑ k, |l k| * R k j) ≤ 0 := by
  classical
  by_cases hj : ∃ i, j = e i
  · obtain ⟨i,rfl⟩ := hj
    by_cases hi : 0 ≤ l i
    · calc
        _ ≤ ∑ k, l k * R k (e i) := by
          apply Finset.sum_le_sum
          intro k _
          by_cases hki : k = i
          · subst k
            rw [abs_of_nonneg hi]
          · exact mul_le_mul_of_nonpos_right (le_abs_self _)
              (hoff k _ fun h => hki (e.injective h.symm))
        _ = 0 := hcancel i
    · calc
        _ ≤ ∑ k, -(l k) * R k (e i) := by
          apply Finset.sum_le_sum
          intro k _
          by_cases hki : k = i
          · subst k
            rw [abs_of_nonpos (le_of_lt (lt_of_not_ge hi))]
          · exact mul_le_mul_of_nonpos_right (neg_le_abs _)
              (hoff k _ fun h => hki (e.injective h.symm))
        _ = 0 := by simp only [neg_mul, Finset.sum_neg_distrib, hcancel i, neg_zero]
  · exact Finset.sum_nonpos fun k _ =>
      mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) (hoff k j fun h => hj ⟨k,h⟩)

theorem small_support_glues (e : H ↪ V) (Y : Matrix H T ℚ) (M : Matrix T V ℚ)
    (hoff : ∀ i j, j ≠ e i → (Y * M) i j ≤ 0)
    (hsize : Fintype.card T < Fintype.card H) :
    ∃ c : H → ℚ, (∀ i, 0 ≤ c i) ∧ (∃ i, 0 < c i) ∧
      ∀ j, (∑ i, c i * (Y * M) i j) ≤ 0 := by
  classical
  let f := Matrix.vecMulLinear Y
  have hn : ¬ Function.Injective f := by
    intro hi
    have hfr : Module.finrank ℚ (H → ℚ) ≤ Module.finrank ℚ (T → ℚ) :=
      LinearMap.finrank_le_finrank_of_injective hi
    exact hsize.not_ge (by simpa using hfr)
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨u,v,he,huv⟩ := hn
  let l := u - v
  have hl : Matrix.vecMul l Y = 0 := by
    change f (u - v) = 0
    rw [map_sub, he, sub_self]
  have h0 : ∃ i, l i ≠ 0 := by
    by_contra! h
    exact huv (funext fun i => sub_eq_zero.mp (h i))
  have hz : Matrix.vecMul l (Y * M) = 0 := by
    rw [← Matrix.vecMul_vecMul, hl]
    simp
  obtain ⟨i,hi⟩ := h0
  exact ⟨fun k => |l k|, fun k => abs_nonneg _, ⟨i, abs_pos.mpr hi⟩,
    abs_glues e (Y*M) hoff l (fun k => congrFun hz (e k))⟩

end PooledSupport
end Problem

-- from e05/library/l02
namespace Problem
namespace PrivateDeletion
open Matrix

variable {V : Type} [Fintype V] [DecidableEq V]

theorem pairing (M B : Matrix V V ℚ) (hMB : M * B = 1) (hBM : B * M = 1)
    (d : V) (x y : V → ℚ) (hx : x d = 0) (hy : y d = 0) (a b : ℚ) :
    (Pi.single d a - y ᵥ* M) ⬝ᵥ (B *ᵥ (Pi.single d b - M *ᵥ x)) =
      a * b * B d d + y ⬝ᵥ (M *ᵥ x) := by
  have he : (B *ᵥ Pi.single d b) d = B d d * b := dotProduct_single (B d) b d
  rw [mulVec_sub, mulVec_mulVec, hBM, one_mulVec, sub_dotProduct,
    dotProduct_sub, dotProduct_sub, single_dotProduct, he, single_dotProduct,
    dotProduct_mulVec (y ᵥ* M) B _, vecMul_vecMul, hMB, vecMul_one,
    dotProduct_single, hx, hy, dotProduct_mulVec y M x]
  ring

theorem col_nonneg (A : Matrix V V ℚ) (hA : ∀ i j, 0 ≤ A i j)
    (v : V → ℚ) (hv : ∀ j, 0 ≤ v j) (i : V) : 0 ≤ (A *ᵥ v) i :=
  Finset.sum_nonneg (fun j _ => mul_nonneg (hA i j) (hv j))

theorem row_nonneg (A : Matrix V V ℚ) (hA : ∀ i j, 0 ≤ A i j)
    (v : V → ℚ) (hv : ∀ j, 0 ≤ v j) (i : V) : 0 ≤ (v ᵥ* A) i :=
  Finset.sum_nonneg (fun j _ => mul_nonneg (hv j) (hA j i))

theorem private_bound (M B L : Matrix V V ℚ)
    (hMB : M * B = 1) (hBM : B * M = 1)
    (hB : ∀ i j, 0 ≤ B i j) (hL : ∀ i j, 0 ≤ L i j)
    (d : V) (x y : V → ℚ) (hxd : x d = 0) (hyd : y d = 0)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hNx : ∀ i, i ≠ d → ((M + L) *ᵥ x) i ≤ 0)
    (hyN : ∀ j, j ≠ d → (y ᵥ* (M + L)) j ≤ 0) :
    y ⬝ᵥ (L *ᵥ x) ≤ (y ᵥ* M) d * (M *ᵥ x) d * B d d := by
  let a := (y ᵥ* M) d
  let b := (M *ᵥ x) d
  let p := Pi.single d a - y ᵥ* M
  let q := Pi.single d b - M *ᵥ x
  have hp (i : V) : 0 ≤ p i := by
    by_cases h : i = d
    · subst i; simp [p, a]
    · have hn := hyN i h
      rw [vecMul_add] at hn
      change (y ᵥ* M) i + (y ᵥ* L) i ≤ 0 at hn
      have hm : (y ᵥ* M) i ≤ 0 := by linarith [row_nonneg L hL y hy i]
      simpa [p, Pi.single_apply, h, Ne.symm h] using hm
  have hq (i : V) : 0 ≤ q i := by
    by_cases h : i = d
    · subst i; simp [q, b]
    · have hn := hNx i h
      rw [add_mulVec] at hn
      change (M *ᵥ x) i + (L *ᵥ x) i ≤ 0 at hn
      have hm : (M *ᵥ x) i ≤ 0 := by linarith [col_nonneg L hL x hx i]
      simpa [q, Pi.single_apply, h, Ne.symm h] using hm
  have hprod : 0 ≤ p ⬝ᵥ (B *ᵥ q) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (col_nonneg B hB q hq i))
  have hid : p ⬝ᵥ (B *ᵥ q) = a * b * B d d + y ⬝ᵥ (M *ᵥ x) :=
    pairing M B hMB hBM d x y hxd hyd a b
  have hdual : y ⬝ᵥ ((M + L) *ᵥ x) ≤ 0 := by
    change (∑ i, y i * ((M + L) *ᵥ x) i) ≤ 0
    apply Finset.sum_nonpos
    intro i _
    by_cases h : i = d
    · simp [h, hyd]
    · exact mul_nonpos_of_nonneg_of_nonpos (hy i) (hNx i h)
  rw [add_mulVec, dotProduct_add] at hdual
  change _ ≤ a * b * B d d
  linarith

end PrivateDeletion
end Problem

-- from e05/library/l03
namespace Problem
namespace PrivateCut

noncomputable def cover {V : Type} [Fintype V] (r : V → V → Prop) (s : Finset V) :
    Finset V := by
  classical
  exact s ∪ s.biUnion (firstNeighbors r)

noncomputable def lost {V : Type} [Fintype V] (r : V → V → Prop) (i d : V) :
    Finset V := by
  classical
  exact cover r (firstNeighbors r i) \ cover r ((firstNeighbors r i).erase d)

noncomputable def priv {V : Type} [Fintype V] (r : V → V → Prop) (i d : V) :
    Finset V := by
  classical
  exact (lost r i d).erase d

theorem priv_subset {V : Type} [Fintype V] (r : V → V → Prop) (i d : V) :
    priv r i d ⊆ lost r i d := by
  classical
  exact Finset.erase_subset _ _

theorem mem_priv {V : Type} [Fintype V] (r : V → V → Prop) (i d j : V)
    (hid : r i d) :
    j ∈ priv r i d ↔
      j ≠ d ∧ ¬ r i j ∧ r d j ∧ ∀ t, r i t → r t j → t = d := by
  classical
  simp only [priv, lost, cover, firstNeighbors, Finset.mem_erase, Finset.mem_sdiff,
    Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  grind

theorem card_budget {V : Type} [Fintype V] [DecidableEq V]
    (r : V → V → Prop) (B : V → V → ℚ) (hB : ∀ j k, 0 ≤ B j k)
    (cut : ∀ v u, r v u → ∀ k,
      (if v = k then (1 : ℚ) else 0) + ∑ j ∈ lost r v u, B j k ≤ 2 * B u k)
    (i d : V) (hid : r i d) :
    ((priv r i d).card : ℚ) ≤ 4 * B d d := by
  have hedge (j : V) (hj : j ∈ priv r i d) : 1 ≤ 2 * B j d := by
    have hdj := ((mem_priv r i d j hid).mp hj).2.2.1
    have hh : 1 + ∑ t ∈ lost r d j, B t d ≤ 2 * B j d := by
      simpa using cut d j hdj d
    linarith [Finset.sum_nonneg (s := lost r d j) (fun t _ => hB t d)]
  have hs : ∑ j ∈ priv r i d, B j d ≤ ∑ j ∈ lost r i d, B j d :=
    Finset.sum_le_sum_of_subset_of_nonneg (priv_subset r i d) (fun j _ _ => hB j d)
  have hc := cut i d hid d
  have hn : (0 : ℚ) ≤ (if i = d then 1 else 0) := by split <;> norm_num
  calc
    ((priv r i d).card : ℚ) = ∑ _j ∈ priv r i d, (1 : ℚ) := by simp
    _ ≤ ∑ j ∈ priv r i d, 2 * B j d := Finset.sum_le_sum hedge
    _ = 2 * ∑ j ∈ priv r i d, B j d := (Finset.mul_sum ..).symm
    _ ≤ 4 * B d d := by linarith

theorem second_survives {V : Type} [Fintype V] [DecidableEq V]
    (r : V → V → Prop) (d : V) (hp : ∀ i, r i d → priv r i d = ∅)
    (i j : {t : V // t ≠ d}) :
    j ∈ secondNeighbors (fun a b : {t : V // t ≠ d} => r a.val b.val) i ↔
      j.val ∈ secondNeighbors r i.val := by
  classical
  simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hne, hn, t, hit, htj⟩
    exact ⟨fun h => hne (Subtype.ext h), hn, t.val, hit, htj⟩
  · rintro ⟨hne, hn, u, hiu, huj⟩
    refine ⟨fun he => hne (congrArg Subtype.val he), hn, ?_⟩
    by_cases h : u = d
    · subst u
      by_contra hno
      have huniq (t : V) (hit : r i.val t) (htj : r t j.val) : t = d := by
        by_contra htd
        exact hno ⟨⟨t, htd⟩, hit, htj⟩
      have hm := (mem_priv r i.val d j.val hiu).mpr ⟨j.property, hn, huj, huniq⟩
      simpa [hp i.val hiu] using hm
    · exact ⟨⟨u, h⟩, hiu, huj⟩

end PrivateCut

namespace PrivateCofactor
open Matrix

theorem principal_cofactor {n : ℕ} (M B : Matrix (Fin (n+1)) (Fin (n+1)) ℚ)
    (hMB : M * B = 1) :
    (M.submatrix Fin.succ Fin.succ).det = M.det * B 0 0 := by
  have hadj : M.adjugate = M.det • B := calc
    M.adjugate = M.adjugate * (M * B) := by rw [hMB, mul_one]
    _ = (M.adjugate * M) * B := (mul_assoc ..).symm
    _ = M.det • B := by rw [Matrix.adjugate_mul, smul_mul_assoc, one_mul]
  let T := M.updateRow 0 (Pi.single (0 : Fin (n+1)) (1 : ℚ))
  have hs : T.submatrix Fin.succ (0 : Fin (n+1)).succAbove =
      M.submatrix Fin.succ Fin.succ := by
    ext i j
    simp [T, Matrix.submatrix, Matrix.updateRow, Function.update, Fin.zero_succAbove]
  have hc : M.adjugate 0 0 = (M.submatrix Fin.succ Fin.succ).det := by
    rw [Matrix.adjugate_apply]
    change T.det = _
    rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (0 : Fin (n+1))]
    · rw [hs]
      simp [T, Matrix.updateRow, Function.update]
    · intro j _ hj
      simp [T, Matrix.updateRow, Function.update, Pi.single_apply, hj, Ne.symm hj]
    · simp
  rw [← hc, hadj]
  rfl

theorem zero_diag_of_singular {n : ℕ} (M B : Matrix (Fin (n+1)) (Fin (n+1)) ℚ)
    (hMB : M * B = 1) (hs : (M.submatrix Fin.succ Fin.succ).det = 0) :
    B 0 0 = 0 := by
  have hd := congrArg Matrix.det hMB
  rw [Matrix.det_mul, Matrix.det_one] at hd
  have hn : M.det ≠ 0 := by intro h; simp [h] at hd
  rw [principal_cofactor M B hMB] at hs
  exact (mul_eq_zero.mp hs).resolve_left hn

theorem singular_deletion_preserves_seconds {n : ℕ}
    (M B : Matrix (Fin (n+1)) (Fin (n+1)) ℚ) (r : Fin (n+1) → Fin (n+1) → Prop)
    (hMB : M * B = 1) (hs : (M.submatrix Fin.succ Fin.succ).det = 0)
    (hB : ∀ j k, 0 ≤ B j k)
    (cut : ∀ v u, r v u → ∀ k,
      (if v = k then (1 : ℚ) else 0) + ∑ j ∈ PrivateCut.lost r v u, B j k ≤ 2 * B u k)
    (i j : {t : Fin (n+1) // t ≠ 0}) :
    j ∈ secondNeighbors (fun a b : {t : Fin (n+1) // t ≠ 0} => r a.val b.val) i ↔
      j.val ∈ secondNeighbors r i.val := by
  have hz := zero_diag_of_singular M B hMB hs
  refine PrivateCut.second_survives r 0 ?_ i j
  intro t ht
  apply Finset.card_eq_zero.mp
  have hh := PrivateCut.card_budget r (fun j k => B j k) hB cut t 0 ht
  rw [hz, mul_zero] at hh
  exact_mod_cast (le_antisymm hh (by positivity))

end PrivateCofactor
end Problem

-- from e05/library/l04
namespace Problem
namespace CloneFloor

noncomputable abbrev coeff {V : Type} [Fintype V] (r : V → V → Prop) (a b : V) : ℚ :=
  (signedNeighbor r a b : ℚ)

private theorem coeff_bounds {V : Type} [Fintype V] (r : V → V → Prop) (a b : V) :
    -1 ≤ coeff r a b ∧ coeff r a b ≤ 1 := by
  classical
  unfold coeff signedNeighbor
  split_ifs <;> norm_num

private theorem coeff_arc {V : Type} [Fintype V] {r : V → V → Prop} {a b : V}
    (h : r a b) : coeff r a b = 1 := by
  classical
  simp [coeff, signedNeighbor, firstNeighbors, secondNeighbors, h]

private theorem coeff_nonarc {V : Type} [Fintype V] {r : V → V → Prop} {a b : V}
    (h : ¬ r a b) : coeff r a b ≤ 0 := by
  classical
  have hn : b ∉ firstNeighbors r a := by simpa [firstNeighbors] using h
  simp only [coeff, signedNeighbor, if_neg hn]
  split_ifs <;> norm_num

private theorem three_le_sum {V : Type} [Fintype V] (f : V → ℚ) (hf : ∀ t, 0 ≤ f t)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    f a + f b + f c ≤ ∑ t, f t := by
  classical
  calc
    _ = ∑ t ∈ ({a, b, c} : Finset V), f t := by simp [hab, hac, hbc, add_assoc]
    _ ≤ ∑ t, f t :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun t _ _ => hf t)

theorem inverse_row_floor {V : Type} [Fintype V] {r : V → V → Prop} (hr : IsOriented r)
    (j : V) (w : V → ℚ) (hw : ∀ t, 0 ≤ w t)
    (diag : (∑ t, w t * coeff r t j) = 1)
    (off : ∀ k, j ≠ k → (∑ t, w t * coeff r t k) = 0)
    (succ : ∃ k, r j k)
    (half : ∀ i, r i j → 1 ≤ 2 * w i)
    (whole : ∀ i, r i j → (¬ ∃ k, r i k ∧ r k j) → 1 ≤ w i) :
    2 ≤ ∑ t, w t := by
  classical
  have total (k : V) (s : ℚ) :
      (∑ t, w t * (1 + s * coeff r t k)) =
        (∑ t, w t) + s * (∑ t, w t * coeff r t k) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  have single (i : V) (hi : r i j) : 2 * w i ≤ ∑ t, w t := by
    obtain ⟨k, hk⟩ := succ
    have hjk : j ≠ k := by
      intro e
      exact hr.loopless j (by simpa only [← e] using hk)
    have hki : k ≠ i := by
      intro e
      exact hr.asymmetric hi (by simpa only [e] using hk)
    obtain ⟨s, hs, hv⟩ : ∃ s : ℚ, (s = 1 ∨ s = -1) ∧ s * coeff r i k = 1 := by
      by_cases h : r i k
      · exact ⟨1, Or.inl rfl, by simp [coeff_arc h]⟩
      · have path : ∃ u, r i u ∧ r u k := ⟨j, hi, hk⟩
        exact ⟨-1, Or.inr rfl, by
          simp [coeff, signedNeighbor, firstNeighbors, secondNeighbors, hki, h, path]⟩
    have hn (t : V) : 0 ≤ w t * (1 + s * coeff r t k) := by
      apply mul_nonneg (hw t)
      obtain ⟨hl, hu⟩ := coeff_bounds r t k
      rcases hs with h | h <;> rw [h] <;> linarith
    have hle := Finset.single_le_sum (f := fun t => w t * (1 + s * coeff r t k))
      (s := Finset.univ) (fun t _ => hn t) (Finset.mem_univ i)
    rw [total, off k hjk, hv] at hle
    linarith
  by_cases clean : ∃ i, r i j ∧ ¬ ∃ k, r i k ∧ r k j
  · obtain ⟨i, hi, hc⟩ := clean
    linarith [single i hi, whole i hi hc]
  · have alt (i : V) (hi : r i j) : ∃ k, r i k ∧ r k j := by
      by_contra hn
      exact clean ⟨i, hi, hn⟩
    have pred : ∃ i, r i j := by
      by_contra! h
      have hn := Finset.sum_nonpos (s := (Finset.univ : Finset V))
        (fun t _ => mul_nonpos_of_nonneg_of_nonpos (hw t) (coeff_nonarc (h t)))
      linarith
    obtain ⟨a, ha⟩ := pred
    obtain ⟨b, ab, hb⟩ := alt a ha
    obtain ⟨c, bc, hc⟩ := alt b hb
    have hab : a ≠ b := by
      intro e
      exact hr.loopless b (by simpa only [e] using ab)
    have hbc : b ≠ c := by
      intro e
      exact hr.loopless c (by simpa only [e] using bc)
    have hac : a ≠ c := by
      intro e
      exact hr.asymmetric ab (by simpa only [← e] using bc)
    have le := three_le_sum (fun t => w t * (1 + 1 * coeff r t j))
      (fun t => mul_nonneg (hw t) (by linarith [(coeff_bounds r t j).1]))
      hab hac hbc
    rw [total, diag] at le
    simp only [coeff_arc ha, coeff_arc hb, coeff_arc hc] at le
    linarith [half a ha, half b hb, half c hc]

theorem counts_floor {V : Type} [Fintype V] [DecidableEq V] {r : V → V → Prop}
    (hr : IsOriented r) (B : V → V → ℚ) (hB : ∀ j i, 0 ≤ B j i)
    (inv : ∀ j k, (∑ t, B j t * coeff r t k) = if j = k then 1 else 0)
    (half : ∀ i j, r i j → 1 ≤ 2 * B j i)
    (whole : ∀ i j, r i j → (¬ ∃ k, r i k ∧ r k j) → 1 ≤ B j i)
    (x : V → ℕ) (gap : ∀ i, 1 ≤ ∑ t, coeff r i t * (x t : ℚ)) (j : V) :
    2 ≤ x j := by
  classical
  have succ : ∃ k, r j k := by
    by_contra! hn
    have hle := Finset.sum_nonpos (s := (Finset.univ : Finset V))
      (fun t _ => mul_nonpos_of_nonpos_of_nonneg (coeff_nonarc (hn t))
        (Nat.cast_nonneg (x t) : (0 : ℚ) ≤ x t))
    linarith [gap j]
  have floor := inverse_row_floor hr j (B j) (hB j)
    (by simpa using inv j j) (fun k hk => by simpa [hk] using inv j k)
    succ (fun i => half i j) (fun i => whole i j)
  have bound : (2 : ℚ) ≤ x j := calc
    2 ≤ ∑ i, B j i := floor
    _ ≤ ∑ i, B j i * ∑ t, coeff r i t * (x t : ℚ) :=
      Finset.sum_le_sum fun i _ => by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (gap i) (hB j i)
    _ = (x j : ℚ) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [← mul_assoc, ← Finset.sum_mul, inv]
      simp [ite_mul]
  exact_mod_cast bound

end CloneFloor
end Problem

-- from e05/library/l05
namespace Problem
namespace DeletionPartner

variable {V : Type} [Fintype V]

noncomputable def mass (E : V → V → Prop) (f : V → V → ℚ) : ℚ := by
  classical
  exact ∑ i, ∑ j, if E i j then f i j else 0

theorem residual_bound (E : V → V → Prop) {f : V → V → ℚ} {y : V → ℚ}
    (hf : ∀ i j, 0 ≤ f i j) (hout : ∀ i, ∑ j, f i j = y i)
    (hin : ∀ j, ∑ i, f i j = y j) {u : ℚ} (hu : 0 ≤ u)
    (p : V → ℚ) (hp : ∀ i, 0 ≤ p i) :
    u * mass E f - (∑ i, y i * p i) ≤
      mass E (fun i j => f i j * max (u - min u (p i) - (p j - min u (p j))) 0) := by
  classical
  let a (i : V) := min u (p i)
  let b (i : V) := p i - a i
  let c (i j : V) := max (u - a i - b j) 0
  change _ ≤ mass E (fun i j => f i j * c i j)
  have ha (i : V) : 0 ≤ a i := le_min hu (hp i)
  have hb (i : V) : 0 ≤ b i := sub_nonneg.mpr (min_le_right _ _)
  have h₁ : (∑ i, ∑ j, f i j * a i) = ∑ i, y i * a i := by
    simp_rw [← Finset.sum_mul, hout]
  have h₂ : (∑ i, ∑ j, f i j * b j) = ∑ j, y j * b j := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hin]
  have hcost : (∑ i, ∑ j, f i j * (a i + b j)) = ∑ i, y i * p i := by
    calc
      _ = (∑ i, ∑ j, f i j * a i) + ∑ i, ∑ j, f i j * b j := by
        simp only [mul_add, Finset.sum_add_distrib]
      _ = _ := by
        rw [h₁, h₂, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [b]
        ring
  apply sub_le_iff_le_add.mpr
  rw [← hcost]
  unfold mass
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
  by_cases h : E i j
  · simp only [if_pos h]
    have hle : u - a i - b j ≤ c i j := le_max_left _ _
    have hd : u ≤ c i j + (a i + b j) := by linarith
    calc
      u * f i j = f i j * u := mul_comm _ _
      _ ≤ f i j * (c i j + (a i + b j)) := mul_le_mul_of_nonneg_left hd (hf i j)
      _ = _ := by ring
  · simp only [if_neg h, mul_zero, zero_add]
    exact mul_nonneg (hf i j) (add_nonneg (ha i) (hb j))

theorem clean_to_light (E : V → V → Prop) {f : V → V → ℚ} {y w : V → ℚ}
    (hf : ∀ i j, 0 ≤ f i j) (hout : ∀ i, ∑ j, f i j = y i)
    (hin : ∀ j, ∑ i, f i j = y j) (d : V) (K : V → Finset V)
    (hw : ∀ j, 0 ≤ w j) (hmin : ∀ j, w d ≤ w j)
    (hgap : (∑ i, y i * (K i).sum w) < w d * mass E f) :
    ∃ i k, E i k ∧ 0 < f i k ∧ K i = ∅ ∧
      (K k).sum w < 2 * w d ∧ (K k).card ≤ 1 := by
  classical
  let p (i : V) := (K i).sum w
  have hp (i : V) : 0 ≤ p i := Finset.sum_nonneg (fun j _ => hw j)
  let g (i j : V) :=
    f i j * max (w d - min (w d) (p i) - (p j - min (w d) (p j))) 0
  have hpos : 0 < mass E g :=
    (sub_pos.mpr hgap).trans_le (residual_bound E hf hout hin (hw d) p hp)
  have hex : ∃ i j, E i j ∧ 0 < g i j := by
    by_contra! h
    have hh : mass E g ≤ 0 := by
      unfold mass
      refine Finset.sum_nonpos (fun i _ => Finset.sum_nonpos (fun j _ => ?_))
      by_cases he : E i j
      · simpa only [if_pos he] using h i j he
      · simp [he]
    exact (not_lt_of_ge hh) hpos
  obtain ⟨i, k, he, hg⟩ := hex
  have hfpos : 0 < f i k := by
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hn (le_max_right _ _))) hg
  have hcredit : 0 < w d - min (w d) (p i) - (p k - min (w d) (p k)) := by
    by_contra! hn
    simp [g, max_eq_right hn] at hg
  have htail : p i < w d := by
    by_contra! hn
    rw [min_eq_left hn] at hcredit
    linarith [min_le_right (w d) (p k)]
  have hhead : p k < 2 * w d := by
    have ht : 0 ≤ min (w d) (p i) := le_min (hw d) (hp i)
    linarith [min_le_left (w d) (p k)]
  refine ⟨i, k, he, hfpos, ?_, hhead, ?_⟩
  · by_contra hn
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hn
    exact (not_lt_of_ge ((hmin j).trans
      (Finset.single_le_sum (f := w) (fun v _ => hw v) hj))) htail
  · have hsum : ((K k).card : ℚ) * w d ≤ p k := by
      have hh := Finset.sum_le_sum (s := K k) (fun j _ => hmin j)
      simpa [p, Finset.sum_const, nsmul_eq_mul] using hh
    by_contra! hn
    have htwo : 2 ≤ (K k).card := by omega
    have htwo' : (2 : ℚ) ≤ ((K k).card : ℚ) := by exact_mod_cast htwo
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right htwo' (hw d)).trans hsum)) hhead

end DeletionPartner
end Problem

-- from e05/library/l06
namespace Problem
namespace CollisionCover

variable {I G : Type} [AddCommGroup G]

def gap (A T : I → I → Finset G) (i j : I) : ℤ :=
  2 * ((A i j).card : ℤ) - (T i j).card

theorem path_card {A T : I → I → Finset G}
    (step : ∀ {i k j a b}, a ∈ A i k → b ∈ A k j → a + b ∈ T i j)
    {i k j : I} (h : (A k j).Nonempty) : (A i k).card ≤ (T i j).card := by
  classical
  obtain ⟨b, hb⟩ := h
  let e : G ↪ G := ⟨fun a => a + b, fun _ _ he => add_right_cancel he⟩
  have hs : (A i k).map e ⊆ T i j := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hz
    exact step ha hb
  simpa using Finset.card_le_card hs

theorem unique_positive {A T : I → I → Finset G}
    (direct : ∀ {i j}, A i j ⊆ T i j)
    (step : ∀ {i k j a b}, a ∈ A i k → b ∈ A k j → a + b ∈ T i j)
    (full : ∀ {i j}, i ≠ j → (A i j).Nonempty)
    (ori : ∀ {i j a b}, a ∈ A i j → b ∈ A j i → a + b ≠ 0)
    {i j k : I}
    (wide : ∀ {s t}, 1 < (A i s).card → 1 < (A i t).card → s = t)
    (hj : 0 < gap A T i j) (hk : 0 < gap A T i k) : j = k := by
  classical
  by_contra hne
  have h₁ := path_card (A := A) (T := T) (i := i) (k := j) (j := k) @step (full hne)
  have h₂ := path_card (A := A) (T := T) (i := i) (k := k) (j := j) @step
    (full (Ne.symm hne))
  unfold gap at hj hk
  have hn : (A i j).card ≤ 1 ∨ (A i k).card ≤ 1 := by
    by_contra! h
    exact hne (wide h.1 h.2)
  have htj : (T i j).card ≤ 1 := by rcases hn with h | h <;> omega
  have htk : (T i k).card ≤ 1 := by rcases hn with h | h <;> omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < (A i j).card by omega)
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < (A i k).card by omega)
  obtain ⟨c, hc⟩ := full hne
  obtain ⟨d, hd⟩ := full (Ne.symm hne)
  have same {s : Finset G} (hs : s.card ≤ 1) {u v : G}
      (hu : u ∈ s) (hv : v ∈ s) : u = v := by
    first | exact Finset.card_le_one.mp hs u hu v hv | exact Finset.card_le_one.mp hs hu hv
  have e₁ : a + c = b := same htk (step ha hc) (direct hb)
  have e₂ : b + d = a := same htj (step hb hd) (direct ha)
  apply ori hc hd
  calc
    c + d = -a + ((a + c) + d) := by abel
    _ = 0 := by rw [e₁, e₂]; simp

theorem max_layer [Fintype I] {A T : I → I → Finset G}
    (diag : ∀ i, A i i = ∅)
    (direct : ∀ {i j}, A i j ⊆ T i j)
    (step : ∀ {i k j a b}, a ∈ A i k → b ∈ A k j → a + b ∈ T i j)
    (full : ∀ {i j}, i ≠ j → (A i j).Nonempty)
    (ori : ∀ {i j a b}, a ∈ A i j → b ∈ A j i → a + b ≠ 0)
    {i : I} (wide : ∀ {s t}, 1 < (A i s).card → 1 < (A i t).card → s = t)
    (x : I → ℤ) (hx : ∀ j, 0 ≤ x j) (hm : ∀ j, x j ≤ x i) :
    (∑ k, gap A T i k * x k) ≤ 0 := by
  classical
  have hii : gap A T i i = -((T i i).card : ℤ) := by simp [gap, diag]
  by_cases he : ∃ j, 0 < gap A T i j
  · obtain ⟨j, hj⟩ := he
    have hji : j ≠ i := by rintro rfl; rw [hii] at hj; omega
    have hc := path_card (A := A) (T := T) (i := i) (k := j) (j := i) @step (full hji)
    have hd := Finset.card_le_card (direct (i := i) (j := j))
    have hg : gap A T i i + gap A T i j ≤ 0 := by
      rw [hii]; unfold gap; omega
    calc
      _ ≤ ∑ k : I, ((if k = i then gap A T i i * x i else 0) +
            (if k = j then gap A T i j * x j else 0)) := by
        apply Finset.sum_le_sum
        intro k _
        by_cases hi : k = i
        · subst k; simp [hji.symm]
        by_cases h : k = j
        · subst k; simp [hji]
        have hn : gap A T i k ≤ 0 := by
          by_contra! hp
          exact h (unique_positive (A := A) (T := T) @direct @step @full @ori @wide hp hj)
        simpa [hi, h] using mul_nonpos_of_nonpos_of_nonneg hn (hx k)
      _ = gap A T i i * x i + gap A T i j * x j := by simp [Finset.sum_add_distrib]
      _ ≤ gap A T i i * x i + gap A T i j * x i :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (hm j) hj.le)
      _ ≤ 0 := by rw [← add_mul]; exact mul_nonpos_of_nonpos_of_nonneg hg (hx i)
  · push Not at he
    exact Finset.sum_nonpos (fun k _ => mul_nonpos_of_nonpos_of_nonneg (he k) (hx k))

theorem one_wide_blowups [Fintype I] [Nonempty I] [Fintype G]
    (A : I → I → Finset G) (diag : ∀ i, A i i = ∅)
    (full : ∀ {i j}, i ≠ j → (A i j).Nonempty)
    (ori : ∀ {i j a b}, a ∈ A i j → b ∈ A j i → a + b ≠ 0)
    (wide : ∀ i {s t}, 1 < (A i s).card → 1 < (A i t).card → s = t)
    {W : Type} [Fintype W] (p : W → I × G) (hp : Function.Surjective p) :
    let R := fun u v : W => (p v).2 - (p u).2 ∈ A (p u).1 (p v).1
    ∃ v, (firstNeighbors R v).card ≤ (secondNeighbors R v).card := by
  classical
  let R (u v : I × G) : Prop := v.2 - u.2 ∈ A u.1 v.1
  let T (i j : I) := Finset.univ.filter fun z : G =>
    z ∈ A i j ∨ ∃ (k : I) (a b : G), a ∈ A i k ∧ b ∈ A k j ∧ a + b = z
  have memT {i j : I} {z : G} : z ∈ T i j ↔
      z ∈ A i j ∨ ∃ (k : I) (a b : G), a ∈ A i k ∧ b ∈ A k j ∧ a + b = z := by simp [T]
  have direct : ∀ {i j}, A i j ⊆ T i j := fun {_ _} _ ha => memT.mpr (Or.inl ha)
  have step : ∀ {i k j a b}, a ∈ A i k → b ∈ A k j → a + b ∈ T i j :=
    fun {_ k _ a b} ha hb => memT.mpr (Or.inr ⟨k,a,b,ha,hb,rfl⟩)
  have hR : IsOriented R := by
    refine ⟨fun v => ?_, fun {u v} huv hvu => ?_⟩
    · simp [R, diag]
    · exact ori (i := u.1) (j := v.1) huv hvu (by change (v.2-u.2)+(u.2-v.2)=0; abel)
  have both (i : I) (g : G) (v : I × G) :
      v.2 - g ∈ T i v.1 ↔
      v ∈ firstNeighbors R (i,g) ∨ v ∈ secondNeighbors R (i,g) := by
    rw [memT]
    simp only [firstNeighbors, secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (ha | ⟨k,a,b,ha,hb,he⟩)
      · exact Or.inl ha
      · by_cases hv : R (i,g) v
        · exact Or.inl hv
        · have h₁ : R (i,g) (k,g+a) := by
            change (g+a)-g ∈ A i k
            rwa [show g+a-g=a by abel]
          have h₂ : R (k,g+a) v := by
            change v.2-(g+a) ∈ A k v.1
            rw [show v.2-(g+a) = (v.2-g)-a by abel, ← he, show a+b-a=b by abel]
            exact hb
          exact Or.inr ⟨fun eq => hR.asymmetric h₁ (eq ▸ h₂), hv, (k,g+a), h₁, h₂⟩
    · rintro (ha | ⟨_,_,u,ha,hb⟩)
      · exact Or.inl ha
      · exact Or.inr ⟨u.1,u.2-g,v.2-u.2,ha,hb,by abel⟩
  have cnt (s : Finset G) (z : G) :
      (∑ g : G, if z-g ∈ s then (1 : ℤ) else 0) = s.card := by
    let e : G ≃ G := ⟨fun g => z-g, fun g => z-g, fun g => by dsimp; abel, fun g => by dsimp; abel⟩
    calc
      _ = ∑ d : G, if d ∈ s then (1 : ℤ) else 0 :=
        e.sum_comp (fun d => if d ∈ s then (1 : ℤ) else 0)
      _ = _ := by
        have hf : Finset.univ.filter (fun d => d ∈ s) = s := by ext; simp
        simp only [← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul, mul_one]
  have total (i : I) (v : I × G) :
      (∑ g : G, Problem.signedNeighbor R (i,g) v) = gap A T i v.1 := by
    have term (g : G) : Problem.signedNeighbor R (i,g) v =
        2 * (if v.2-g ∈ A i v.1 then (1 : ℤ) else 0) -
        (if v.2-g ∈ T i v.1 then 1 else 0) := by
      have hf : v ∈ firstNeighbors R (i,g) ↔ v.2-g ∈ A i v.1 := by simp [firstNeighbors,R]
      by_cases h : v ∈ firstNeighbors R (i,g)
      · have hr : R (i,g) v := hf.mp h
        have ns : v ∉ secondNeighbors R (i,g) := by simp [secondNeighbors,hr]
        simp [Problem.signedNeighbor,h,hf.mp h,ns,(both i g v).mpr (Or.inl h)]
      · have ha : v.2-g ∉ A i v.1 := fun hh => h (hf.mpr hh)
        by_cases s : v ∈ secondNeighbors R (i,g)
        · simp [Problem.signedNeighbor,h,ha,s,(both i g v).mpr (Or.inr s)]
        · have ht : v.2-g ∉ T i v.1 := fun hh => ((both i g v).mp hh).elim h s
          simp [Problem.signedNeighbor,h,ha,s,ht]
    simp_rw [term]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, cnt, gap]
  change ∃ v, (firstNeighbors (fun u z : W => R (p u) (p z)) v).card ≤
    (secondNeighbors (fun u z : W => R (p u) (p z)) v).card
  by_contra! hbad
  have positive (i : I) (g : G) : 0 < ∑ b : W, Problem.signedNeighbor R (i,g) (p b) := by
    obtain ⟨u,hu⟩ := hp (i,g)
    have e (b : W) : Problem.signedNeighbor (fun a z : W => R (p a) (p z)) u b =
        Problem.signedNeighbor R (i,g) (p b) := by
      rw [← hu]
      simp only [Problem.signedNeighbor, Problem.secondNeighbors_pullback hR hp u b,
        firstNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
      <;> by_cases hf : R (p u) (p b) <;> by_cases hs : p b ∈ secondNeighbors R (p u)
        <;> simp [hf, hs]
    simp_rw [← e]
    rw [Problem.signedNeighbor_row]
    exact sub_pos.mpr (by exact_mod_cast hbad u)
  let x (j : I) : ℤ := ∑ b : W, if (p b).1 = j then 1 else 0
  have hx (j : I) : 0 ≤ x j := by
    dsimp only [x]
    exact Finset.sum_nonneg fun b _ => by split <;> decide
  obtain ⟨i, _, hm⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  have hle := max_layer (A := A) (T := T) (i := i) diag @direct @step @full @ori
    (@wide i) x hx (fun j => hm j (Finset.mem_univ j))
  have agg : (∑ k, gap A T i k * x k) = ∑ b : W, gap A T i (p b).1 := by
    simp only [x, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun b _ => by simp [mul_ite])
  rw [agg] at hle
  have hpos : 0 < ∑ g : G, ∑ b : W, Problem.signedNeighbor R (i,g) (p b) :=
    Finset.sum_pos' (fun g _ => (positive i g).le) ⟨0, Finset.mem_univ _, positive i 0⟩
  rw [Finset.sum_comm] at hpos
  simp_rw [total] at hpos
  exact (not_lt_of_ge hle) hpos

end CollisionCover
end Problem

-- from e05/library/l07
namespace Problem
namespace ThreeResiduals

def delta (p q r a b c d e f : ℚ) : ℚ :=
  p*q*r - a*c*r - b*e*q - d*f*p - a*d*e - b*c*f

theorem det_formula (p q r a b c d e f : ℚ) :
    Matrix.det (!![p, -a, -b; -c, q, -d; -e, -f, r] : Matrix (Fin 3) (Fin 3) ℚ) =
      delta p q r a b c d e f := by
  rw [Matrix.det_fin_three]
  simp [delta] <;> ring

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

-- from e05/library/l08
namespace Problem
namespace BlockInterface

theorem lift {I W : Type} [Fintype I] [Fintype W]
    (Q : I → I → Prop) (R : W → W → Prop) (p : W → I)
    (q : I → ℚ) (z : I → W → ℚ)
    (hq : ∀ i, 0 ≤ q i) (hqpos : ∃ i, 0 < q i)
    (hz : ∀ i a, 0 ≤ z i a) (hzpos : ∀ i, ∃ a, 0 < z i a)
    (hQ : ∀ j, (∑ i, q i * (signedNeighbor Q i j : ℚ)) ≤ 0)
    (hrow : ∀ i b, (∑ a, z i a * (signedNeighbor R a b : ℚ)) ≤
      (signedNeighbor Q i (p b) : ℚ)) :
    ∃ y : W → ℚ, (∀ a, 0 ≤ y a) ∧ (∃ a, 0 < y a) ∧
      ∀ b, (∑ a, y a * (signedNeighbor R a b : ℚ)) ≤ 0 := by
  classical
  refine ⟨fun a => ∑ i, q i * z i a,
    fun a => Finset.sum_nonneg (fun i _ => mul_nonneg (hq i) (hz i a)), ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hqpos
    obtain ⟨a, ha⟩ := hzpos i
    exact ⟨a, Finset.sum_pos' (fun j _ => mul_nonneg (hq j) (hz j a))
      ⟨i, Finset.mem_univ _, mul_pos hi ha⟩⟩
  · intro b
    calc
      (∑ a, (∑ i, q i * z i a) * (signedNeighbor R a b : ℚ)) =
          ∑ i, ∑ a, (q i * z i a) * (signedNeighbor R a b : ℚ) := by
            simp only [Finset.sum_mul]
            rw [Finset.sum_comm]
      _ = ∑ i, q i * (∑ a, z i a * (signedNeighbor R a b : ℚ)) := by
            simp only [Finset.mul_sum, mul_assoc]
      _ ≤ ∑ i, q i * (signedNeighbor Q i (p b) : ℚ) :=
            Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hrow i b) (hq i))
      _ ≤ 0 := hQ (p b)

theorem weighted_witness {W : Type} [Fintype W]
    (R : W → W → Prop) (y : W → ℚ) (hy : ∀ a, 0 ≤ y a)
    (hpos : ∃ a, 0 < y a)
    (hd : ∀ b, (∑ a, y a * (signedNeighbor R a b : ℚ)) ≤ 0)
    (x : W → ℚ) (hx : ∀ b, 0 ≤ x b) :
    ∃ a, (∑ b, (signedNeighbor R a b : ℚ) * x b) ≤ 0 := by
  classical
  by_contra! h
  obtain ⟨a, ha⟩ := hpos
  have hp : 0 < ∑ i, y i * (∑ b, (signedNeighbor R i b : ℚ) * x b) :=
    Finset.sum_pos' (fun i _ => mul_nonneg (hy i) (h i).le)
      ⟨a, Finset.mem_univ _, mul_pos ha (h a)⟩
  simp_rw [Finset.mul_sum, ← mul_assoc] at hp
  rw [Finset.sum_comm] at hp
  simp_rw [← Finset.sum_mul] at hp
  exact (not_lt_of_ge (Finset.sum_nonpos (fun b _ => mul_nonpos_of_nonpos_of_nonneg
    (hd b) (hx b)))) hp

end BlockInterface
end Problem

namespace SixColumnReduction

variable {V : Type} [DecidableEq V]

def hood (F : V → Finset V) (S : Finset V) : Finset V :=
  S ∪ S.biUnion F

private theorem mem_hood {F : V → Finset V} {S : Finset V} {a : V} :
    a ∈ hood F S ↔ a ∈ S ∨ ∃ j ∈ S, a ∈ F j := by simp [hood]

private theorem hood_mono (F : V → Finset V) {S T : Finset V} (h : S ⊆ T) :
    hood F S ⊆ hood F T := by
  intro a ha
  rcases mem_hood.mp ha with hs | ⟨j,hj,hja⟩
  · exact mem_hood.mpr (.inl (h hs))
  · exact mem_hood.mpr (.inr ⟨j,h hj,hja⟩)

private theorem part (S T : Finset V) :
    (S \ T).card + (S ∩ T).card = S.card := by
  have hd : Disjoint (S \ T) (S ∩ T) := Finset.disjoint_left.mpr
    (fun _ hx hy => (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp hy).2)
  rw [← Finset.card_union_of_disjoint hd]
  congr 1
  ext a
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
  tauto

private theorem disjoint_bound {S T U : Finset V} (hd : Disjoint S T)
    (hs : S ⊆ U) (ht : T ⊆ U) : S.card + T.card ≤ U.card := by
  rw [← Finset.card_union_of_disjoint hd]
  exact Finset.card_le_card fun _ h => (Finset.mem_union.mp h).elim (@hs _) (@ht _)

private theorem overlap {H J T U : Finset V} (hd : Disjoint H J)
    (hh : H ⊆ U) (hj : J ⊆ U) (ht : T ⊆ U) :
    H.card + J.card + T.card ≤ U.card + (H ∩ T).card + (J ∩ T).card := by
  have sub : (H ∪ J) ∪ T ⊆ U := by
    intro a ha
    rcases Finset.mem_union.mp ha with h | h
    · exact (Finset.mem_union.mp h).elim (@hh _) (@hj _)
    · exact ht h
  have e : (H ∪ J) ∩ T = (H ∩ T) ∪ (J ∩ T) := by
    ext a
    simp only [Finset.mem_union, Finset.mem_inter]
    tauto
  have h := Finset.card_union_add_card_inter (H ∪ J) T
  rw [e, Finset.card_union_of_disjoint hd] at h
  have hu := Finset.card_le_card sub
  have hc := Finset.card_union_le (H ∩ T) (J ∩ T)
  omega

private theorem flip_count (F : V → Finset V) (S T : Finset V) :
    (∑ i ∈ S, (T ∩ F i).card) =
      ∑ j ∈ T, (S.filter fun i => j ∈ F i).card := by
  have one (i : V) : (T ∩ F i).card = ∑ j ∈ T, if j ∈ F i then 1 else 0 := by
    have e : T.filter (fun j => j ∈ F i) = T ∩ F i := by ext; simp
    rw [← Finset.sum_filter, e]
    simp
  simp_rw [one]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_filter]
  simp

private theorem cap (F : V → Finset V) (ori : ∀ {i j}, j ∈ F i → i ∉ F j)
    (S : Finset V) :
    2 * (∑ i ∈ S, (S ∩ F i).card) ≤ S.card * (S.card - 1) := by
  let pred (i : V) := S.filter fun j => i ∈ F j
  have e : (∑ i ∈ S, (S ∩ F i).card) = ∑ i ∈ S, (pred i).card :=
    flip_count F S S
  calc
    _ = (∑ i ∈ S, (S ∩ F i).card) + ∑ i ∈ S, (pred i).card := by omega
    _ = ∑ i ∈ S, ((S ∩ F i).card + (pred i).card) := Finset.sum_add_distrib.symm
    _ ≤ ∑ _i ∈ S, (S.card - 1) := by
      apply Finset.sum_le_sum
      intro i hi
      have hd : Disjoint (S ∩ F i) (pred i) := Finset.disjoint_left.mpr
        (fun _ hx hy => ori (Finset.mem_inter.mp hx).2 (Finset.mem_filter.mp hy).2)
      have hs : S ∩ F i ⊆ S.erase i := by
        intro a ha
        obtain ⟨hS,hF⟩ := Finset.mem_inter.mp ha
        exact Finset.mem_erase.mpr ⟨fun he => by subst a; exact ori hF hF, hS⟩
      have ht : pred i ⊆ S.erase i := by
        intro a ha
        obtain ⟨hS,hF⟩ := Finset.mem_filter.mp ha
        exact Finset.mem_erase.mpr ⟨fun he => by subst a; exact ori hF hF, hS⟩
      simpa only [Finset.card_erase_of_mem hi] using disjoint_bound hd hs ht
    _ = _ := by simp

def RowOK (k z h w : ℕ) : Prop :=
  (z = 0 → 5*h ≤ w + 10*k) ∧
  (z = 1 → 4*h + 6 ≤ w + 8*k) ∧
  (z = 2 → 3*h + 9 ≤ w + 6*k) ∧
  (z = 3 → 2*h + 9 ≤ w + 4*k) ∧
  (z = 4 → h + 6 ≤ w + 2*k)

private theorem row_arith {c k z h w u e : ℕ}
    (hc : z+c = 5) (hr : u < 2*(k+c))
    (hs : c*(h+c+6) ≤ c*u + w + e) (he : 2*e ≤ c*(c-1)) :
    RowOK k z h w := by
  refine ⟨fun hz => ?_, fun hz => ?_, fun hz => ?_, fun hz => ?_, fun hz => ?_⟩
  · have : c = 5 := by omega
    subst c; omega
  · have : c = 4 := by omega
    subst c; omega
  · have : c = 3 := by omega
    subst c; omega
  · have : c = 2 := by omega
    subst c; omega
  · have : c = 1 := by omega
    subst c; omega

def Local (A : Finset V) (D : V → Finset V) (m : V → ℕ) (p : Finset V) (q : ℕ) :
    Prop :=
  p ⊆ A ∧ (∑ i ∈ A, (D i).card) ≤ 15 ∧ (∑ i ∈ A, m i) ≤ 9 ∧
  (q = 2 ∨ q = 3) ∧ 5*q ≤ 10 + ∑ i ∈ A, m i ∧ 6 ≤ p.card + q ∧
  ∀ i ∈ A,
    let k := (D i).card
    let H := hood D (D i)
    let full := A.filter fun a => m a = 0
    m i < k ∧ m i ≤ 4 ∧ RowOK k (m i) H.card (∑ j ∈ H, m j) ∧
    (∀ L : Finset V, L ⊆ D i → L.card < k →
      ((H ∩ full) \ hood D L).card + 2*L.card < 2*k) ∧
    (i ∈ p → ∀ j ∈ insert i (D i),
      8 + 2*m i ≤ 2*k + q + m j + (p \ H).card)

theorem extract_in_layer [Fintype V] (r : V → V → Prop) (hr : IsOriented r) (v : V)
    (B : Finset V) (h6 : (firstNeighbors r v).card = 6) (h5 : B.card = 5)
    (hB : secondNeighbors r v ⊆ B) (ab : Disjoint (firstNeighbors r v) B)
    (hmin : ∀ i, 6 ≤ (firstNeighbors r i).card)
    (hbad : ∀ i, (secondNeighbors r i).card < (firstNeighbors r i).card)
    (hcut : ∀ i (S : Finset V), S ⊆ firstNeighbors r i → S ≠ firstNeighbors r i →
      2*S.card ≤ (hood (firstNeighbors r) S).card) :
    let A := firstNeighbors r v
    ∃ (p : Finset V) (q : ℕ),
      Local A (fun i => A ∩ firstNeighbors r i) (fun i => (B \ firstNeighbors r i).card) p q := by
  classical
  let F := firstNeighbors r
  let A := F v
  let D (i : V) := A ∩ F i
  let C (i : V) := B ∩ F i
  let m (i : V) := (B \ F i).card
  let H (i : V) := hood D (D i)
  let U (i : V) := hood F (F i)
  let full := A.filter fun a => m a = 0
  change ∃ p q, Local A D m p q
  change A.card = 6 at h6
  change Disjoint A B at ab
  change ∀ i, 6 ≤ (F i).card at hmin
  have memF {a b : V} : b ∈ F a ↔ r a b := by simp [F, firstNeighbors]
  have ori : ∀ {a b}, b ∈ F a → a ∉ F b :=
    fun hab hba => hr.asymmetric (memF.mp hab) (memF.mp hba)
  have eqU (i : V) : U i = F i ∪ secondNeighbors r i := by
    ext a
    change a ∈ hood F (F i) ↔ _
    simp only [mem_hood, Finset.mem_union, memF, secondNeighbors, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro (h | ⟨j,hj,ha⟩)
      · exact .inl h
      · by_cases hi : r i a
        · exact .inl hi
        · exact .inr ⟨fun he => hr.asymmetric hj (he ▸ ha), hi, j, hj, ha⟩
    · rintro (h | ⟨_,_,j,hj,ha⟩)
      · exact .inl h
      · exact .inr ⟨j,hj,ha⟩
  have bad (i : V) : (U i).card < 2*(F i).card := by
    rw [eqU]
    have h := Finset.card_union_le (F i) (secondNeighbors r i)
    have h' : (secondNeighbors r i).card < (F i).card := hbad i
    omega
  have child {i j : V} (hj : j ∈ F i) : F j ⊆ U i :=
    fun a ha => mem_hood.mpr (.inr ⟨j,hj,ha⟩)
  have dA (i : V) : D i ⊆ A := fun _ h => (Finset.mem_inter.mp h).1
  have dF (i : V) : D i ⊆ F i := fun _ h => (Finset.mem_inter.mp h).2
  have cB (i : V) : C i ⊆ B := fun _ h => (Finset.mem_inter.mp h).1
  have cF (i : V) : C i ⊆ F i := fun _ h => (Finset.mem_inter.mp h).2
  have lay {i : V} (hi : i ∈ A) : (F i).card = (D i).card + (C i).card := by
    have e : D i ∪ C i = F i := by
      ext a
      constructor
      · intro h
        exact (Finset.mem_union.mp h).elim (@dF i _) (@cF i _)
      · intro h
        have ha := child hi h
        rw [eqU v] at ha
        rcases Finset.mem_union.mp ha with hh | hh
        · exact Finset.mem_union.mpr (.inl (Finset.mem_inter.mpr ⟨hh,h⟩))
        · exact Finset.mem_union.mpr (.inr (Finset.mem_inter.mpr ⟨hB hh,h⟩))
    exact e ▸ Finset.card_union_of_disjoint
      (show Disjoint (D i) (C i) from Finset.disjoint_left.mpr
        fun _ h h' => Finset.disjoint_left.mp ab (dA i h) (cB i h'))
  have mc (i : V) : m i + (C i).card = 5 := (part B (F i)).trans h5
  have small (i : V) (hi : i ∈ A) : m i < (D i).card := by
    have h := hmin i
    have h' := lay hi
    have h'' := mc i
    omega
  have sumD : (∑ i ∈ A, (D i).card) ≤ 15 := by
    have h := cap F @ori A
    change 2*(∑ i ∈ A, (D i).card) ≤ A.card * (A.card - 1) at h
    rw [h6] at h
    omega
  have sumM : (∑ i ∈ A, m i) ≤ 9 := by
    have h := Finset.sum_le_sum (s := A) (f := fun i => m i + 1)
      (g := fun i => (D i).card) (fun i hi => small i hi)
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, h6] at h
    omega
  let par (b : V) := A.filter fun i => b ∈ F i
  let cost (b : V) := (B ∩ F b).card + (A \ par b).card
  have missed : (∑ b ∈ B, (A \ par b).card) = ∑ i ∈ A, m i := by
    let G (i : V) := B \ F i
    have h := flip_count G A B
    have left (i : V) : B ∩ G i = G i := by ext; simp [G]
    simp_rw [left] at h
    refine Eq.trans ?_ h.symm
    apply Finset.sum_congr rfl
    intro b hb
    congr 1
    ext i
    simp only [par, G, Finset.mem_sdiff, Finset.mem_filter]
    tauto
  have totalCost : (∑ b ∈ B, cost b) ≤ 10 + ∑ i ∈ A, m i := by
    have h := cap F @ori B
    rw [h5] at h
    simp only [cost, Finset.sum_add_distrib, missed]
    omega
  let q := (10 + ∑ i ∈ A, m i) / 5
  obtain ⟨b,hb,hbest⟩ := Finset.exists_min_image B cost
    (Finset.card_pos.mp (show 0 < B.card by omega))
  have cheap : cost b ≤ q := by
    have h := Finset.sum_le_sum (s := B) (fun t ht => hbest t ht)
    simp only [Finset.sum_const, nsmul_eq_mul, h5] at h
    dsimp only [q]
    omega
  have pA : par b ⊆ A := fun _ h => (Finset.mem_filter.mp h).1
  have ppart : (A \ par b).card + (par b).card = 6 := by
    have e : A ∩ par b = par b := by ext; simp [par]
    simpa only [e,h6] using part A (par b)
  change (B ∩ F b).card + (A \ par b).card ≤ q at cheap
  refine ⟨par b,q,pA,sumD,sumM,by dsimp only [q]; omega,
    by dsimp only [q]; omega,by omega,?_⟩
  intro i hi
  change m i < (D i).card ∧ m i ≤ 4 ∧ RowOK (D i).card (m i) (H i).card _ ∧
    (∀ L : Finset V, L ⊆ D i → L.card < (D i).card →
      ((H i ∩ full) \ hood D L).card + 2*L.card < 2*(D i).card) ∧ _
  have dc : (D i).card ≤ 5 := by
    have hs : D i ⊆ A.erase i := fun a ha => Finset.mem_erase.mpr
      ⟨fun e => by subst a; exact ori (dF i ha) (dF i ha), dA i ha⟩
    simpa only [Finset.card_erase_of_mem hi,h6] using Finset.card_le_card hs
  have hsm := small i hi
  have hrow := bad i
  rw [lay hi] at hrow
  have hA : H i ⊆ A := by
    intro a ha
    rcases mem_hood.mp ha with h | ⟨j,_,h⟩
    · exact dA i h
    · exact dA j h
  have hU : H i ⊆ U i := by
    intro a ha
    rcases mem_hood.mp ha with h | ⟨j,hj,h⟩
    · exact mem_hood.mpr (.inl (dF i h))
    · exact child (dF i hj) (dF j h)
  have disBC (j : V) : Disjoint (H i) (C j) := Finset.disjoint_left.mpr
    (fun _ h h' => Finset.disjoint_left.mp ab (hA h) (cB j h'))
  have cU {j : V} (hj : j ∈ insert i (D i)) : C j ⊆ U i := by
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact fun _ h => mem_hood.mpr (.inl (cF _ h))
    · exact fun _ h => child (dF i hj) (cF j h)
  refine ⟨hsm,by omega,?_,?_,?_⟩
  · have per (t : V) (ht : t ∈ C i) :
        (H i).card + (C i).card + 6 ≤
          (U i).card + (H i ∩ F t).card + (C i ∩ F t).card := by
      have h := overlap (disBC i) hU (cU (Finset.mem_insert_self ..)) (child (cF i ht))
      have h' := hmin t
      omega
    have incoming : (∑ t ∈ C i, (H i ∩ F t).card) ≤ ∑ j ∈ H i, m j := by
      rw [flip_count]
      apply Finset.sum_le_sum
      intro a _
      apply Finset.card_le_card
      intro t ht
      obtain ⟨hc,ha⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_sdiff.mpr ⟨cB i hc, ori ha⟩
    apply row_arith (mc i) hrow (e := ∑ t ∈ C i, (C i ∩ F t).card)
      _ (cap F @ori (C i))
    calc
      _ ≤ (C i).card * (U i).card + (∑ t ∈ C i, (H i ∩ F t).card) +
            ∑ t ∈ C i, (C i ∩ F t).card := by
        simpa [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.mul_add]
          using Finset.sum_le_sum (s := C i) per
      _ ≤ _ := add_le_add (add_le_add le_rfl incoming) le_rfl
  · intro L hL hsize
    let S := C i ∪ L
    let K := ((H i ∩ full) \ hood D L)
    have hS : S ⊆ F i := fun _ h =>
      (Finset.mem_union.mp h).elim (@cF i _) (fun h => dF i (hL h))
    have sCard : S.card = (C i).card + L.card :=
      Finset.card_union_of_disjoint (Finset.disjoint_left.mpr
        fun _ hc hl => Finset.disjoint_left.mp ab (dA i (hL hl)) (cB i hc))
    have ne : S ≠ F i := by
      intro e
      have h := congrArg Finset.card e
      have h' := lay hi
      omega
    have retained := hcut i S hS ne
    change 2*S.card ≤ (hood F S).card at retained
    have subK : K ⊆ U i := fun _ ha =>
      hU (Finset.mem_inter.mp (Finset.mem_sdiff.mp ha).1).1
    have hd : Disjoint K (hood F S) := by
      apply Finset.disjoint_left.mpr
      intro a ha hs
      obtain ⟨hpair,hn⟩ := Finset.mem_sdiff.mp ha
      obtain ⟨hh,hf⟩ := Finset.mem_inter.mp hpair
      have hz : (B \ F a).card = 0 := (Finset.mem_filter.mp hf).2
      have allB {t : V} (ht : t ∈ B) : t ∈ F a := by
        by_contra ht'
        have pos := Finset.card_pos.mpr
          (show (B \ F a).Nonempty from ⟨t,Finset.mem_sdiff.mpr ⟨ht,ht'⟩⟩)
        omega
      rcases mem_hood.mp hs with h | ⟨t,ht,hta⟩
      · rcases Finset.mem_union.mp h with hc | hl
        · exact Finset.disjoint_left.mp ab (hA hh) (cB i hc)
        · exact hn (mem_hood.mpr (.inl hl))
      · rcases Finset.mem_union.mp ht with hc | hl
        · exact ori hta (allB (cB i hc))
        · exact hn (mem_hood.mpr (.inr ⟨t,hl,Finset.mem_inter.mpr ⟨hA hh,hta⟩⟩))
    have h := disjoint_bound hd subK (hood_mono F hS)
    change K.card + 2*L.card < 2*(D i).card
    omega
  · intro hip j hj
    have ib : b ∈ F i := (Finset.mem_filter.mp hip).2
    have ov := overlap (disBC j) hU (cU hj) (child ib)
    have lim : (C j ∩ F b).card ≤ (B ∩ F b).card :=
      Finset.card_le_card fun _ h => Finset.mem_inter.mpr
        ⟨cB j (Finset.mem_inter.mp h).1,(Finset.mem_inter.mp h).2⟩
    have hd : Disjoint (H i ∩ F b) (par b ∩ H i) := by
      apply Finset.disjoint_left.mpr
      intro a ha ha'
      exact ori (Finset.mem_inter.mp ha).2
        (Finset.mem_filter.mp (Finset.mem_inter.mp ha').1).2
    have left := disjoint_bound hd
      (show H i ∩ F b ⊆ H i from fun _ h => (Finset.mem_inter.mp h).1)
      (show par b ∩ H i ⊆ H i from fun _ h => (Finset.mem_inter.mp h).2)
    have right := part (par b) (H i)
    have hdeg := hmin b
    have hci := mc i
    have hcj := mc j
    change 8 + 2*m i ≤ 2*(D i).card + q + m j + (par b \ H i).card
    omega

private theorem extend_layer {S Y : Finset V} (sub : S ⊆ Y) :
    ∀ k : ℕ, S.card ≤ k → k ≤ Y.card →
      ∃ Z : Finset V, S ⊆ Z ∧ Z ⊆ Y ∧ Z.card = k := by
  intro k
  induction k with
  | zero =>
    intro hs _
    exact ⟨S, fun _ h => h, sub, by omega⟩
  | succ k ih =>
    intro hs hy
    by_cases h : S.card = k+1
    · exact ⟨S,fun _ ha => ha,sub,h⟩
    obtain ⟨Z,hS,hY,hk⟩ := ih (by omega) (by omega)
    obtain ⟨a,ha,hn⟩ : ∃ a ∈ Y, a ∉ Z := by
      by_contra! hno
      have hle := Finset.card_le_card (show Y ⊆ Z from fun i hi => hno i hi)
      omega
    refine ⟨insert a Z, fun _ ht => Finset.mem_insert.mpr (.inr (hS ht)), ?_, ?_⟩
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact ha
      · exact hY ht
    · simp [hn,hk]

def SortedProfile : Prop :=
  ∃ (D : Fin 6 → Finset (Fin 6)) (m : Fin 6 → ℕ) (p : Finset (Fin 6)) (q : ℕ),
    (∀ i j, j ∈ D i → i ∉ D j) ∧
    Monotone (fun i => 16*m i + 2*(D i).card + if i ∈ p then 1 else 0) ∧
    Local Finset.univ D m p q

private theorem sorted_of_local {A : Finset V} (ha : A.card = 6)
    {D : V → Finset V} {m : V → ℕ} {p : Finset V} {q : ℕ}
    (closed : ∀ i ∈ A, D i ⊆ A) (ori : ∀ {i j}, j ∈ D i → i ∉ D j)
    (h : Local A D m p q) : SortedProfile := by
  classical
  let key (i : V) := 16*m i + 2*(D i).card + if i ∈ p then 1 else 0
  let f₀ : Fin 6 ≃ ↥A := (Fintype.equivFinOfCardEq (by simpa using ha : Fintype.card ↥A = 6)).symm
  let g (i : Fin 6) := key (f₀ i).val
  let f := (Tuple.sort g).trans f₀
  let e : Fin 6 ↪ V := ⟨fun i => (f i).val, fun _ _ he => f.injective (Subtype.ext he)⟩
  have sortKey : Monotone (fun i : Fin 6 => key (e i)) := by
    change Monotone (g ∘ Tuple.sort g)
    exact Tuple.monotone_sort g
  let back (S : Finset V) := Finset.univ.filter (fun i : Fin 6 => e i ∈ S)
  have mb (S : Finset V) (i : Fin 6) : i ∈ back S ↔ e i ∈ S := by simp [back]
  have ea (i : Fin 6) : e i ∈ A := (f i).property
  have push (S : Finset V) (hs : S ⊆ A) : (back S).map e = S := by
    ext a
    constructor
    · intro ht
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ht
      exact (mb S i).mp hi
    · intro ht
      let i := f.symm ⟨a, hs ht⟩
      have ei : e i = a := congrArg Subtype.val (f.apply_symm_apply ⟨a,hs ht⟩)
      exact Finset.mem_map.mpr ⟨i,(mb S i).mpr (by rwa [ei]),ei⟩
  have univMap : (Finset.univ : Finset (Fin 6)).map e = A := by
    have hu : back A = Finset.univ := by ext i; simp [back, ea i]
    simpa only [hu] using push A (fun _ hi => hi)
  have cardOf {X : Finset (Fin 6)} {Y : Finset V} (hXY : X.map e = Y) :
      X.card = Y.card := by simpa only [Finset.card_map] using congrArg Finset.card hXY
  have sumOf (X : Finset (Fin 6)) (w : V → ℕ) :
      (∑ i ∈ X, w (e i)) = ∑ a ∈ X.map e, w a := by simp
  obtain ⟨hp,hd,hm,hq,hq',hpc,rows⟩ := h
  let E (i : Fin 6) := back (D (e i))
  let μ (i : Fin 6) := m (e i)
  let P' := back p
  have ed (i : Fin 6) : (E i).map e = D (e i) := push _ (closed _ (ea i))
  have ec (i : Fin 6) : (E i).card = (D (e i)).card := cardOf (ed i)
  have ep : P'.map e = p := push p hp
  have ek (i : Fin 6) :
      (16*μ i + 2*(E i).card + if i ∈ P' then 1 else 0) = key (e i) := by
    simp only [μ, ec, P', mb, key]
  have sumD : (∑ i, (E i).card) = ∑ a ∈ A, (D a).card := by
    simp_rw [ec]
    simpa only [univMap] using sumOf Finset.univ (fun a => (D a).card)
  have sumM : (∑ i, μ i) = ∑ a ∈ A, m a := by
    simpa only [univMap] using sumOf Finset.univ m
  have hoodMap (L : Finset (Fin 6)) : (hood E L).map e = hood D (L.map e) := by
    ext a
    simp only [Finset.mem_map, mem_hood]
    constructor
    · rintro ⟨i,(hi | ⟨j,hj,hi⟩),rfl⟩
      · exact .inl ⟨i,hi,rfl⟩
      · exact .inr ⟨e j,⟨j,hj,rfl⟩,(mb _ _).mp hi⟩
    · rintro (⟨i,hi,rfl⟩ | ⟨_,⟨j,hj,rfl⟩,ha'⟩)
      · exact ⟨i,.inl hi,rfl⟩
      · rw [← ed j] at ha'
        obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ha'
        exact ⟨i,.inr ⟨j,hj,hi⟩,rfl⟩
  refine ⟨E, μ, P', q, fun i j hij hji => ori ((mb _ _).mp hij) ((mb _ _).mp hji),
    fun i j hij => ?_, Finset.subset_univ _, sumD.le.trans hd, sumM.le.trans hm,
    hq, by simpa only [sumM] using hq', by simpa only [cardOf ep] using hpc, ?_⟩
  · simpa only [ek] using sortKey hij
  · intro i _
    let H := hood E (E i)
    let F' := (Finset.univ : Finset (Fin 6)).filter fun a => μ a = 0
    have eH : H.map e = hood D (D (e i)) := (hoodMap _).trans (congrArg (hood D) (ed i))
    have eF : F'.map e = A.filter (fun a => m a = 0) := by
      have ef' : F' = back (A.filter (fun a => m a = 0)) := by
        ext t; simp [F', back, μ, ea t]
      rw [ef']
      exact push _ (Finset.filter_subset ..)
    have sH : (∑ j ∈ H, μ j) = ∑ a ∈ hood D (D (e i)), m a := by
      simpa only [eH] using sumOf H m
    obtain ⟨hs,hz,hr,hcut,hcol⟩ := rows (e i) (ea i)
    change μ i < (E i).card ∧ μ i ≤ 4 ∧ RowOK (E i).card (μ i) H.card (∑ j ∈ H, μ j) ∧
      (∀ L : Finset (Fin 6), L ⊆ E i → L.card < (E i).card →
        ((H ∩ F') \ hood E L).card + 2*L.card < 2*(E i).card) ∧
      (i ∈ P' → ∀ j ∈ insert i (E i),
        8 + 2*μ i ≤ 2*(E i).card + q + μ j + (P' \ H).card)
    refine ⟨by simpa only [ec,μ] using hs, hz,
      by simpa only [ec,μ,cardOf eH,sH] using hr, ?_, ?_⟩
    · intro L hL hsize
      have hLD : L.map e ⊆ D (e i) := by
        intro t ht
        obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp ht
        exact (mb _ _).mp (hL hj)
      have hlt : (L.map e).card < (D (e i)).card := by
        simpa only [Finset.card_map,ec] using hsize
      have elt : (((H ∩ F') \ hood E L).map e) =
          (hood D (D (e i)) ∩ A.filter (fun a => m a = 0)) \ hood D (L.map e) := by
        rw [Finset.map_sdiff, Finset.map_inter, eH, eF, hoodMap]
      simpa only [Finset.card_map, cardOf elt, ec] using hcut (L.map e) hLD hlt
    · intro hi j hj
      have ej : e j ∈ insert (e i) (D (e i)) := by
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact Finset.mem_insert_self ..
        · exact Finset.mem_insert.mpr (.inr ((mb _ _).mp hj))
      have epH : (P' \ H).map e = p \ hood D (D (e i)) := by
        rw [Finset.map_sdiff,ep,eH]
      simpa only [ec,μ,cardOf epH] using hcol ((mb _ _).mp hi) (e j) ej

theorem sorted_profile_of_six [Fintype V] (r : V → V → Prop) (hr : IsOriented r) (v : V)
    (h6 : (firstNeighbors r v).card = 6)
    (hmin : ∀ i, 6 ≤ (firstNeighbors r i).card)
    (hbad : ∀ i, (secondNeighbors r i).card < (firstNeighbors r i).card)
    (hcut : ∀ i (S : Finset V), S ⊆ firstNeighbors r i → S ≠ firstNeighbors r i →
      2*S.card ≤ (hood (firstNeighbors r) S).card) : SortedProfile := by
  classical
  let A := firstNeighbors r v
  let Y := Finset.univ \ A
  change A.card = 6 at h6
  have sub : secondNeighbors r v ⊆ Y := by
    intro a ha
    have hn : ¬r v a := by
      simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      exact ha.2.1
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,by simpa [A,firstNeighbors] using hn⟩
  have ori : ∀ {i j}, j ∈ firstNeighbors r i → i ∉ firstNeighbors r j := by
    intro i j hij hji
    exact hr.asymmetric (by simpa [firstNeighbors] using hij : r i j)
      (by simpa [firstNeighbors] using hji)
  have enough : 5 ≤ Y.card := by
    have cnt : Y.card + 6 = Fintype.card V := by
      simpa only [Finset.univ_inter, h6, Finset.card_univ] using part Finset.univ A
    by_contra! hn
    have deg : Fintype.card V * 6 ≤ ∑ i, (firstNeighbors r i).card := by
      simpa [Finset.sum_const, nsmul_eq_mul] using
        (Finset.sum_le_sum (s := Finset.univ) (f := fun _ : V => 6)
          (g := fun i => (firstNeighbors r i).card) (fun i _ => hmin i))
    have hc := cap (firstNeighbors r) @ori Finset.univ
    simp only [Finset.univ_inter, Finset.card_univ] at hc
    have lim : Fintype.card V - 1 ≤ 10 := by omega
    have hh := Nat.mul_le_mul_left (Fintype.card V) lim
    omega
  have small : (secondNeighbors r v).card ≤ 5 := by
    have hv : (secondNeighbors r v).card < A.card := hbad v
    omega
  obtain ⟨B,hB,hY,h5⟩ := extend_layer sub 5 small enough
  have ab : Disjoint A B := Finset.disjoint_left.mpr fun _ ha hb =>
    (Finset.mem_sdiff.mp (hY hb)).2 ha
  obtain ⟨p,q,h⟩ := extract_in_layer r hr v B h6 h5 hB ab hmin hbad hcut
  apply sorted_of_local h6 (D := fun i => A ∩ firstNeighbors r i)
    (m := fun i => (B \ firstNeighbors r i).card) (p := p) (q := q) _ _ h
  · exact fun _ _ _ ht => (Finset.mem_inter.mp ht).1
  · exact fun {_ _} hj hi => ori (Finset.mem_inter.mp hj).2 (Finset.mem_inter.mp hi).2

namespace Reflection

abbrev I := Fin 6
abbrev W := BitVec 8
abbrev Mask := I → Bool

def flag (S : Finset I) : Mask := fun i => decide (i ∈ S)
def word (b : Bool) : W := bif b then 1 else 0
def pack (b : Mask) : W :=
  word (b 0) ||| (word (b 1) <<< 1) ||| (word (b 2) <<< 2) |||
    (word (b 3) <<< 3) ||| (word (b 4) <<< 4) ||| (word (b 5) <<< 5)

def count (b : Mask) : W :=
  let x := pack b
  let u := (x &&& 0x55) + ((x >>> 1) &&& 0x55)
  let v := (u &&& 0x33) + ((u >>> 2) &&& 0x33)
  (v &&& 0x0f) + (v >>> 4)

def thin (b : Mask) : Prop := pack b &&& (pack b - 1) = 0

def has (b : Mask) := b 0 || b 1 || b 2 || b 3 || b 4 || b 5
def total (f : I → W) := f 0 + f 1 + f 2 + f 3 + f 4 + f 5
def ball (d : I → Mask) (l : Mask) (a : I) :=
  l a || has (fun j => l j && d j a)
def weight (m : I → W) (l : Mask) := total fun j => bif l j then m j else 0
def six (T : I → Prop) := T 0 ∧ T 1 ∧ T 2 ∧ T 3 ∧ T 4 ∧ T 5

def rank (d : I → Mask) (m : I → W) (p : Mask) (i : I) :=
  16*m i + 2*count (d i) + word (p i)

def rowW (k z h w : W) : Prop :=
  (z = 0 → 5*h ≤ w + 10*k) ∧ (z = 1 → 4*h + 6 ≤ w + 8*k) ∧
  (z = 2 → 3*h + 9 ≤ w + 6*k) ∧ (z = 3 → 2*h + 9 ≤ w + 4*k) ∧
  (z = 4 → h + 6 ≤ w + 2*k)

def circuit (d : I → Mask) (m : I → W) (p : Mask) (q : W) : Prop :=
  let key := rank d m p
  key 0 ≤ key 1 ∧ key 1 ≤ key 2 ∧ key 2 ≤ key 3 ∧ key 3 ≤ key 4 ∧ key 4 ≤ key 5 ∧
  total (fun i => count (d i)) ≤ 15 ∧ total m ≤ 9 ∧ (q = 2 ∨ q = 3) ∧
  5*q ≤ 10 + total m ∧ 6 ≤ count p + q ∧
  six fun i =>
    let k := count (d i)
    let h := ball d (d i)
    let f := fun t => h t && (m t == 0)
    m i < k ∧ m i ≤ 4 ∧ rowW k (m i) (count h) (weight m h) ∧
    count f < 2*k ∧ six fun j =>
      (d i j = true → d j i = false) ∧
      (d i j = true → thin (fun t => f t && !(ball d (fun a => d i a && decide (a ≠ j)) t))) ∧
      (p i = true → (j = i ∨ d i j = true) →
        8 + 2*m i ≤ 2*k + q + m j + count (fun t => p t && !(h t)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem circuit_unsat (d : I → Mask) (m : I → W) (p : Mask) (q : W) :
    ¬ circuit d m p q := by
  dsimp only [circuit,rank,ball,has,six,total,count,weight,word,pack,rowW,thin]
  bv_decide (config := { timeout := 1200 })

private theorem all6 {T : I → Prop} (ht : ∀ i, T i) : six T :=
  ⟨ht _,ht _,ht _,ht _,ht _,ht _⟩

private theorem bool_ext {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem mask_facts : ∀ b : Mask,
    (count b).toNat = (Finset.univ.filter fun i => b i = true).card ∧
    (thin b ↔ (count b).toNat ≤ 1) ∧ (has b = true ↔ ∃ i, b i = true) := by
  unfold thin
  decide

private theorem count_of {b : Mask} {S : Finset I} (h : ∀ i, b i = true ↔ i ∈ S) :
    (count b).toNat = S.card := by
  have e : Finset.univ.filter (fun i => b i = true) = S := by ext i; simp [h]
  exact (mask_facts b).1.trans (congrArg Finset.card e)

private theorem card6 (S : Finset I) : S.card ≤ 6 := by simpa using Finset.card_le_univ S

private theorem ball_of (D : I → Finset I) (L : Finset I) :
    ball (fun i => flag (D i)) (flag L) = flag (hood D L) := by
  funext t
  apply bool_ext
  simp [ball,flag,mem_hood,(mask_facts _).2.2]

private theorem total_of (f : I → W) (g : I → ℕ)
    (he : ∀ i, (f i).toNat = g i) (hb : (∑ i, g i) < 256) :
    (total f).toNat = ∑ i, g i := by
  have expand : (∑ i, g i) = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 := by
    simp [Fin.sum_univ_succ,add_assoc]
  rw [expand] at hb ⊢
  simp only [total,BitVec.toNat_add,he]
  omega

private theorem weight_of (m : I → W) (n : I → ℕ) (hv : ∀ t, (m t).toNat = n t)
    (S : Finset I) (hb : (∑ t ∈ S, n t) < 256) :
    (weight m (flag S)).toNat = ∑ t ∈ S, n t := by
  have e : (∑ t : I, if t ∈ S then n t else 0) = ∑ t ∈ S, n t := by
    rw [← Finset.sum_filter]
    have hs : Finset.univ.filter (fun t : I => t ∈ S) = S := by ext; simp
    rw [hs]
  rw [← e]
  apply total_of
  · intro t
    by_cases ht : t ∈ S <;> simp [flag,ht,hv]
  · rwa [e]

private theorem wle {x y : W} (h : x.toNat ≤ y.toNat) : x ≤ y := h
private theorem wlt {x y : W} (h : x.toNat < y.toNat) : x < y := h

private theorem row_of (k z h w : W) (hk : k.toNat ≤ 6) (hh : h.toNat ≤ 6)
    (hw : w.toNat ≤ 9) (hr : RowOK k.toNat z.toNat h.toNat w.toNat) :
    rowW k z h w := by
  obtain ⟨a,b,c,d,e⟩ := hr
  refine ⟨?_,?_,?_,?_,?_⟩ <;> intro hz <;> subst z <;> apply wle <;>
    simp only [BitVec.toNat_add,BitVec.toNat_mul,BitVec.toNat_ofNat] at * <;> omega

set_option maxHeartbeats 2000000 in
theorem not_sorted : ¬ SortedProfile := by
  rintro ⟨D,m,p,q,ori,ord,hl⟩
  obtain ⟨_,hd,hm,hq,h5,h6,rows⟩ := hl
  let d (i : I) := flag (D i)
  let z (i : I) := BitVec.ofNat 8 (m i)
  let b := flag p
  let Q := BitVec.ofNat 8 q
  have m4 (i : I) : m i ≤ 4 := (rows i (Finset.mem_univ _)).2.1
  have zN (i : I) : (z i).toNat = m i := by
    have hi := m4 i
    simp only [z,BitVec.toNat_ofNat]
    omega
  have q3 : q ≤ 3 := by omega
  have qN : Q.toNat = q := by simp only [Q,BitVec.toNat_ofNat]; omega
  have cN (S : Finset I) : (count (flag S)).toNat = S.card :=
    count_of (fun i => by simp [flag])
  have kN (i : I) : (count (d i)).toNat = (D i).card := cN _
  have pN : (count b).toNat = p.card := cN _
  have sd := total_of (fun i => count (d i)) (fun i => (D i).card) kN (by omega)
  have sm := total_of z m zN (by omega)
  have ms (S : Finset I) : (∑ j ∈ S, m j) ≤ 9 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun j _ _ => Nat.zero_le (m j))).trans hm
  have keyN (i : I) : (rank d z b i).toNat =
      16*m i + 2*(D i).card + if i ∈ p then 1 else 0 := by
    have h := m4 i
    have h' := card6 (D i)
    by_cases hi : i ∈ p <;>
      simp only [rank,BitVec.toNat_add,BitVec.toNat_mul,zN,kN,b,flag,word,hi,
        decide_true,decide_false,Bool.cond_true,Bool.cond_false,ite_true,ite_false,
        BitVec.toNat_ofNat] <;> omega
  have mon (i j : I) (hij : i ≤ j) : rank d z b i ≤ rank d z b j := by
    apply wle
    rw [keyN,keyN]
    exact ord hij
  apply circuit_unsat d z b Q
  refine ⟨mon 0 1 (by decide),mon 1 2 (by decide),mon 2 3 (by decide),
    mon 3 4 (by decide),mon 4 5 (by decide),wle (by rw [sd]; exact hd),
    wle (by rw [sm]; exact hm),?_,?_,?_,all6 ?_⟩
  · rcases hq with h | h <;> simp [Q,h]
  · apply wle
    simp only [BitVec.toNat_mul,BitVec.toNat_add,BitVec.toNat_ofNat,qN,sm]
    omega
  · apply wle
    have hp := card6 p
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat,pN,qN]
    omega
  intro i
  let H := hood D (D i)
  let F := (Finset.univ : Finset I).filter fun t => m t = 0
  let hf (t : I) := ball d (d i) t && (z t == 0)
  have he : ball d (d i) = flag H := ball_of D (D i)
  have z0 (t : I) : (z t == 0) = true ↔ m t = 0 := by
    rw [beq_iff_eq]
    constructor
    · intro h
      simpa only [h] using (zN t).symm
    · intro h
      simp [z,h]
  have hfE (t : I) : hf t = true ↔ t ∈ H ∩ F := by simp [hf,he,flag,z0,F]
  have cf := count_of hfE
  have cw : (weight z (ball d (d i))).toNat = ∑ j ∈ H, m j := by
    rw [he]
    exact weight_of z m zN H (lt_of_le_of_lt (ms H) (by decide))
  obtain ⟨hs,hz,hr,cut,col⟩ := rows i (Finset.mem_univ _)
  have k6 := card6 (D i)
  have hh6 := card6 H
  have hN : (count (ball d (d i))).toNat = H.card := by rw [he,cN]
  refine ⟨wlt (by rwa [kN,zN]),wle (by rw [zN]; exact hz),
    row_of _ _ _ _ (by rwa [kN]) (by rwa [hN]) (by rw [cw]; exact ms H)
      (by rw [kN,zN,hN,cw]; exact hr),?_,all6 ?_⟩
  · have cp := cut ∅ (Finset.empty_subset _) (by simp; omega)
    have need : (H ∩ F).card < 2*(D i).card := by simpa [H,F,hood] using cp
    apply wlt
    change (count hf).toNat < (2 * count (d i)).toNat
    simp only [cf,BitVec.toNat_mul,BitVec.toNat_ofNat,kN]
    omega
  intro j
  refine ⟨?_,?_,?_⟩
  · intro ht
    have hj : j ∈ D i := by simpa [d,flag] using ht
    simp [d,flag,ori i j hj]
  · intro ht
    have hj : j ∈ D i := by simpa [d,flag] using ht
    let L := (D i).erase j
    have er : (fun a => d i a && decide (a ≠ j)) = flag L := by
      funext a
      apply bool_ext
      simp [d,flag,L,and_comm]
    have size : L.card < (D i).card := Finset.card_erase_lt_of_mem hj
    have cp := cut L (Finset.erase_subset ..) size
    change ((H ∩ F) \ hood D L).card + 2*L.card < 2*(D i).card at cp
    have lc : L.card = (D i).card - 1 := Finset.card_erase_of_mem hj
    change thin (fun t => hf t && !(ball d (fun a => d i a && decide (a ≠ j)) t))
    rw [er,show ball d (flag L) = flag (hood D L) from ball_of D L]
    apply (mask_facts _).2.1.mpr
    have cc : (count (fun t => hf t && !(flag (hood D L) t))).toNat =
        ((H ∩ F) \ hood D L).card := count_of (fun t => by simp [flag,hfE])
    rw [cc]
    omega
  · intro hi hj
    have ip : i ∈ p := by simpa [b,flag] using hi
    have jp : j ∈ insert i (D i) := by simpa [d,flag] using hj
    have lim := col ip j jp
    change 8 + 2*m i ≤ 2*(D i).card + q + m j + (p \ H).card at lim
    have diff : (count (fun t => b t && !(ball d (d i) t))).toNat = (p \ H).card :=
      count_of (fun t => by simp [he,b,flag])
    have h₁ := m4 i
    have h₂ := m4 j
    have h₃ := card6 (p \ H)
    apply wle
    simp only [BitVec.toNat_add,BitVec.toNat_mul,BitVec.toNat_ofNat,zN,kN,qN,diff]
    omega

end Reflection

theorem good_at_min_six_under_cuts [Fintype V] (r : V → V → Prop)
    (hr : IsOriented r) (v : V) (hv : (firstNeighbors r v).card = 6)
    (hmin : ∀ i, 6 ≤ (firstNeighbors r i).card)
    (hcut : ∀ i (S : Finset V), S ⊆ firstNeighbors r i → S ≠ firstNeighbors r i →
      2*S.card ≤ (hood (firstNeighbors r) S).card) :
    ∃ i, (firstNeighbors r i).card ≤ (secondNeighbors r i).card := by
  by_contra! bad
  exact Reflection.not_sorted (sorted_profile_of_six r hr v hv hmin bad hcut)

end SixColumnReduction



end Problem
