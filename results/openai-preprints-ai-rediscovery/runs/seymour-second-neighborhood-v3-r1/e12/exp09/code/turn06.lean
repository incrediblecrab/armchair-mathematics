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

-- from e07/library/l00
namespace Problem.InsertionRefit

variable {V : Type} [Fintype V]
attribute [local instance] Classical.propDecidable

def reached (r : V → V → Prop) (i j : V) : Prop :=
  r i j ∨ ∃ k, r i k ∧ r k j

def insertArc (r : V → V → Prop) (u v i j : V) : Prop :=
  r i j ∨ i = u ∧ j = v

private theorem signed_eq {r : V → V → Prop} (hr : IsOriented r) (i j : V) :
    signedNeighbor r i j = 2 * (if r i j then (1 : ℤ) else 0) -
      (if reached r i j then 1 else 0) := by
  by_cases ha : r i j
  · simp [signedNeighbor, firstNeighbors, secondNeighbors, reached, ha] <;> norm_num
  · by_cases hp : ∃ k, r i k ∧ r k j
    · have hn : j ≠ i := by
        rintro rfl
        obtain ⟨k, hik, hki⟩ := hp
        exact hr.asymmetric hik hki
      simp [signedNeighbor, firstNeighbors, secondNeighbors, reached, ha, hp, hn]
    · simp [signedNeighbor, firstNeighbors, secondNeighbors, reached, ha, hp]

theorem reached_insert (r : V → V → Prop) {u v : V} (hne : u ≠ v) (i j : V) :
    reached (insertArc r u v) i j ↔ reached r i j ∨ (i = u ∧ j = v) ∨
      (i = u ∧ r v j) ∨ (r i u ∧ j = v) := by
  unfold reached insertArc
  constructor
  · rintro ((h | h) | ⟨k, h₁, h₂⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · rcases h₁ with ha | ⟨hi, hk⟩
      · rcases h₂ with hb | ⟨hk, hj⟩
        · exact Or.inl (Or.inr ⟨k, ha, hb⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨hk ▸ ha, hj⟩))
      · rcases h₂ with hb | ⟨hku, _⟩
        · exact Or.inr (Or.inr (Or.inl ⟨hi, hk ▸ hb⟩))
        · exact (hne (hku.symm.trans hk)).elim
  · rintro ((h | ⟨k, ha, hb⟩) | h | ⟨hi, hb⟩ | ⟨ha, hj⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inr ⟨k, Or.inl ha, Or.inl hb⟩
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨v, Or.inr ⟨hi, rfl⟩, Or.inl hb⟩
    · exact Or.inr ⟨u, Or.inl ha, Or.inr ⟨rfl, hj⟩⟩

theorem coeff_insert {r : V → V → Prop} (hr : IsOriented r) {u v : V}
    (hne : u ≠ v) (huv : ¬ r u v) (hvu : ¬ r v u) (i j : V) :
    signedNeighbor (insertArc r u v) i j = signedNeighbor r i j +
      (if i = u ∧ j = v then (if reached r u v then (2 : ℤ) else 1) else 0) -
      (if i = u ∧ r v j ∧ ¬ reached r u j then 1 else 0) -
      (if r i u ∧ ¬ reached r i v ∧ j = v then 1 else 0) := by
  have ho : IsOriented (insertArc r u v) := by
    constructor
    · intro a ha
      rcases ha with h | ⟨h₁, h₂⟩
      · exact hr.loopless a h
      · exact hne (h₁.symm.trans h₂)
    · intro a b hab hba
      rcases hab with h | ⟨rfl, rfl⟩
      · rcases hba with h' | ⟨rfl, rfl⟩
        · exact hr.asymmetric h h'
        · exact hvu h
      · rcases hba with h | ⟨hv, _⟩
        · exact hvu h
        · exact hne hv.symm
  simp only [signed_eq ho, signed_eq hr, reached_insert r hne]
  by_cases hi : i = u <;> by_cases hj : j = v
  · subst i
    subst j
    by_cases h : reached r u v <;>
      simp [insertArc, huv, hr.loopless u, hr.loopless v, h] <;> norm_num
  · subst i
    by_cases h : reached r u j <;> by_cases he : r v j <;>
      simp [insertArc, hj, hr.loopless u, h, he] <;> ring
  · subst j
    by_cases h : reached r i v <;> by_cases he : r i u <;>
      simp [insertArc, hi, h, he] <;> ring
  · simp [insertArc, hi, hj]

end Problem.InsertionRefit

-- from e07/library/l01
namespace Problem.InsertionRefit

open Matrix

theorem coordinates {V : Type} [Fintype V] [DecidableEq V]
    {M B : Matrix V V ℚ} (hBM : B * M = 1) (u v : V) (K : Finset V)
    (l : V → ℚ) (c : ℚ) (w g : V → ℚ)
    (hw : g = M *ᵥ w + Pi.single u (c * w v - K.sum w) - (w v) • l) :
    let a := fun i => B i u
    let m := B *ᵥ l
    let x := B *ᵥ g
    let k := K.sum a
    let h := K.sum m
    let q := K.sum x
    let D := (1 - k) * (1 - m v) + a v * (c - h)
    let E := (c - h) * x v - (1 - m v) * q
    let T := (1 - k) * x v + a v * q
    D * w v = T ∧ ∀ i, D * w i = D * x i - a i * E + m i * T := by
  let a := fun i => B i u
  let m := B *ᵥ l
  let x := B *ᵥ g
  let k := K.sum a
  let h := K.sum m
  let q := K.sum x
  let D := (1 - k) * (1 - m v) + a v * (c - h)
  let E := (c - h) * x v - (1 - m v) * q
  let T := (1 - k) * x v + a v * q
  let s := c * w v - K.sum w
  have he (i : V) : x i = w i + a i * s - m i * w v := by
    change (B *ᵥ g) i = _
    rw [hw, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_mulVec, hBM,
      Matrix.one_mulVec]
    change w i + (B i ⬝ᵥ Pi.single u s) - (∑ j, B i j * (w v * l j)) = _
    rw [dotProduct_single]
    have hm : (∑ j, B i j * (w v * l j)) = m i * w v := by
      change _ = (∑ j, B i j * l j) * w v
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [hm]
  have hq : q = K.sum w + k * s - h * w v := by
    calc
      q = ∑ j ∈ K, (w j + a j * s - m j * w v) :=
        Finset.sum_congr rfl (fun j _ => he j)
      _ = _ := by simp only [k, h, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_mul]
  have hT : T = D * w v := by
    change (1 - k) * x v + a v * q = D * w v
    rw [he v, hq]
    dsimp only [D, s]
    ring
  have hE : E = D * s := by
    change (c - h) * x v - (1 - m v) * q = D * s
    rw [he v, hq]
    dsimp only [D, s]
    ring
  change D * w v = T ∧ ∀ i, D * w i = D * x i - a i * E + m i * T
  refine ⟨hT.symm, fun i => ?_⟩
  rw [hE, hT, he i]
  ring

end Problem.InsertionRefit

-- from e08/library/l00
namespace Problem.BatchInsertion

open InsertionRefit
attribute [local instance] Classical.propDecidable
variable {I V : Type}

def added (u v : I ↪ V) (H : Finset I) (a b : V) : Prop :=
  ∃ i ∈ H, a = u i ∧ b = v i

def augmented (r : V → V → Prop) (u v : I ↪ V) (H : Finset I) (a b : V) : Prop :=
  r a b ∨ added u v H a b

def paid (u v : I ↪ V) (s : Equiv.Perm I) (H : Finset I) (a b : V) : Prop :=
  ∃ i, (i ∈ H ∨ s i ∈ H) ∧ a = u i ∧ b = v (s i)

private theorem oriented (u v : I ↪ V) (H : Finset I) {r : V → V → Prop}
    (hr : IsOriented r) (disj : ∀ i j, u i ≠ v j) (revMissing : ∀ i, ¬ r (v i) (u i)) :
    IsOriented (augmented r u v H) := by
  constructor
  · intro a ha
    rcases ha with old | ⟨i, _, h₁, h₂⟩
    · exact hr.loopless a old
    · exact disj i i (h₁.symm.trans h₂)
  · intro a b hab hba
    rcases hab with old | ⟨i, _, rfl, rfl⟩
    · rcases hba with back | ⟨i, _, rfl, rfl⟩
      · exact hr.asymmetric old back
      · exact revMissing i old
    · rcases hba with back | ⟨j, _, _, h₂⟩
      · exact revMissing i back
      · exact disj i j h₂

private theorem sign_formula [Fintype V] {r : V → V → Prop} (hr : IsOriented r) (i j : V) :
    signedNeighbor r i j = 2 * (if r i j then (1 : ℤ) else 0) -
      (if reached r i j then 1 else 0) := by
  by_cases ha : r i j
  · simp [signedNeighbor, firstNeighbors, secondNeighbors, reached, ha] <;> norm_num
  · by_cases hp : ∃ k, r i k ∧ r k j
    · have hn : j ≠ i := by
        rintro rfl
        obtain ⟨k, hik, hki⟩ := hp
        exact hr.asymmetric hik hki
      simp [signedNeighbor, firstNeighbors, secondNeighbors, reached, ha, hp, hn]
    · simp [signedNeighbor, firstNeighbors, secondNeighbors, reached, ha, hp]

variable {r : V → V → Prop} (u v : I ↪ V) (s : Equiv.Perm I) (H : Finset I)
variable (hK : ∀ i b, r (v i) b ∧ ¬ reached r (u i) b ↔ b = v (s i))
variable (hL : ∀ i a, r a (u i) ∧ ¬ reached r a (v i) ↔ a = u (s.symm i))

include hK hL in
private theorem reached_batch (disj : ∀ i j, u i ≠ v j) (a b : V) :
    reached (augmented r u v H) a b ↔ reached r a b ∨ added u v H a b ∨ paid u v s H a b := by
  constructor
  · rintro ((hab | hab) | ⟨k, hk, hkb⟩)
    · exact Or.inl (Or.inl hab)
    · exact Or.inr (Or.inl hab)
    · rcases hk with old | ⟨i, hi, rfl, rfl⟩
      · rcases hkb with back | ⟨i, hi, rfl, rfl⟩
        · exact Or.inl (Or.inr ⟨k, old, back⟩)
        · by_cases h : reached r a (v i)
          · exact Or.inl h
          · exact Or.inr (Or.inr ⟨s.symm i, Or.inr (by simpa using hi),
              (hL i a).mp ⟨old, h⟩, by simp⟩)
      · rcases hkb with back | ⟨j, _, hj, _⟩
        · by_cases h : reached r (u i) b
          · exact Or.inl h
          · exact Or.inr (Or.inr ⟨i, Or.inl hi, rfl, (hK i b).mp ⟨back, h⟩⟩)
        · exact (disj j i hj.symm).elim
  · rintro (old | ha | ⟨i, hi, rfl, rfl⟩)
    · rcases old with edge | ⟨k, hk, hb⟩
      · exact Or.inl (Or.inl edge)
      · exact Or.inr ⟨k, Or.inl hk, Or.inl hb⟩
    · exact Or.inl (Or.inr ha)
    · rcases hi with hi | hi
      · exact Or.inr ⟨v i, Or.inr ⟨i, hi, rfl, rfl⟩, Or.inl (((hK i _).mpr rfl).1)⟩
      · have hb : r (u i) (u (s i)) := ((hL (s i) (u i)).mpr (by simp)).1
        exact Or.inr ⟨u (s i), Or.inl hb, Or.inr ⟨s i, hi, rfl, rfl⟩⟩

include hK hL in
theorem coeff_batch [Fintype V] (hr : IsOriented r)
    (disj : ∀ i j, u i ≠ v j)
    (missing : ∀ i, ¬ r (u i) (v i)) (revMissing : ∀ i, ¬ r (v i) (u i))
    (a b : V) :
    signedNeighbor (augmented r u v H) a b = signedNeighbor r a b +
      (if added u v H a b then (if reached r a b then (2 : ℤ) else 1) else 0) -
      (if paid u v s H a b then 1 else 0) := by
  have ho := oriented u v H hr disj revMissing
  simp only [sign_formula ho, sign_formula hr, reached_batch u v s H hK hL disj]
  by_cases ha : added u v H a b
  · have hn : ¬ r a b := by
      obtain ⟨i, _, rfl, rfl⟩ := ha
      exact missing i
    have np : ¬ paid u v s H a b := by
      obtain ⟨i, _, rfl, rfl⟩ := ha
      rintro ⟨j, _, ej, fj⟩
      have ij := u.injective ej
      subst j
      exact hr.loopless (v i) (((hK i (v i)).mpr fj).1)
    by_cases old : reached r a b <;> simp [augmented, ha, hn, np, old] <;> ring
  · by_cases hp : paid u v s H a b
    · have no : ¬ reached r a b := by
        obtain ⟨i, _, rfl, rfl⟩ := hp
        exact ((hK i _).mpr rfl).2
      have hn : ¬ r a b := fun h => no (Or.inl h)
      simp [augmented, ha, hp, no, hn]
    · simp [augmented, ha, hp]

end Problem.BatchInsertion

-- from e08/library/l01
namespace Problem.BatchRefit

open Matrix
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V]

private theorem left_nonpos {S T : Type} [Fintype S] (v : S → ℚ) (A : Matrix S T ℚ)
    (hv : ∀ i, v i ≤ 0) (hA : ∀ i j, 0 ≤ A i j) (j : T) : (v ᵥ* A) j ≤ 0 :=
  Finset.sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg (hv i) (hA i j)

theorem projected_dual [DecidableEq I]
    (M B : Matrix V V ℚ) (U Q : Matrix V I ℚ) (A : Matrix I I ℚ)
    (hMB : M * B = 1) (hB : ∀ i j, 0 ≤ B i j) (hU : ∀ i j, 0 ≤ U i j)
    (y : V → ℚ) (hy : ∀ i, 0 ≤ y i) (hpos : ∃ i, 0 < y i)
    (hd : ∀ j, (y ᵥ* (M + U * A * Q.transpose)) j ≤ 0) :
    let z := y ᵥ* U
    (∀ i, 0 ≤ z i) ∧ (∃ i, 0 < z i) ∧
    (∀ k, y k + ((z ᵥ* A) ᵥ* (Q.transpose * B)) k ≤ 0) ∧
    (∀ k, (z ᵥ* (1 + A * (Q.transpose * B * U))) k ≤ 0) := by
  let z := y ᵥ* U
  have hz (i : I) : 0 ≤ z i :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hy j) (hU j i)
  have he : (y ᵥ* (M + U * A * Q.transpose)) ᵥ* B =
      y + (z ᵥ* A) ᵥ* (Q.transpose * B) := by
    rw [vecMul_vecMul, add_mul, hMB, vecMul_add, vecMul_one]
    simp only [z, vecMul_vecMul, Matrix.mul_assoc]
  have hfull (k : V) : (y + (z ᵥ* A) ᵥ* (Q.transpose * B)) k ≤ 0 := by
    rw [← he]
    exact left_nonpos _ B hd hB k
  refine ⟨hz, ?_, hfull, ?_⟩
  · by_contra! h
    have e : z = 0 := funext fun i => le_antisymm (h i) (hz i)
    obtain ⟨k, hk⟩ := hpos
    have hh := hfull k
    simp [e] at hh
    exact hk.not_ge hh
  · intro k
    have hh := left_nonpos _ U hfull hU k
    simpa only [add_vecMul, vecMul_vecMul, vecMul_add, vecMul_one, Matrix.mul_assoc, z]
      using hh

end Problem.BatchRefit

-- from e08/library/l02
namespace Problem.BatchTransfer

open Matrix
variable {K V J : Type} [Fintype K] [Fintype V] [Fintype J]

def mix {S : Type} (μ : K → ℚ) (M : K → Matrix S S ℚ) : Matrix S S ℚ :=
  fun i j => ∑ k, μ k * M k i j

theorem strict_transfer (M : Matrix V V ℚ) (T : Matrix J J ℚ) (P Q : Matrix J V ℚ)
    (hP : ∀ i j, 0 ≤ P i j) (hQ : ∀ i j, 0 ≤ Q i j)
    (hrow : ∀ i, ∃ j, 0 < Q i j) (h : ∀ i j, (Q * M) i j ≤ (T * P) i j)
    (w : V → ℚ) (hw : ∀ j, 0 < w j) (hg : ∀ j, 0 < (M *ᵥ w) j) :
    ∃ z : J → ℚ, (∀ i, 0 < z i) ∧ ∀ i, 0 < (T *ᵥ z) i := by
  classical
  let z := P *ᵥ w
  have hz (i : J) : 0 ≤ z i :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hP i j) (hw j).le
  have hg' (i : J) : 0 < (T *ᵥ z) i := by
    obtain ⟨j, hj⟩ := hrow i
    have hh : 0 < (Q *ᵥ (M *ᵥ w)) i :=
      Finset.sum_pos' (fun k _ => mul_nonneg (hQ i k) (hg k).le)
        ⟨j, Finset.mem_univ _, mul_pos hj (hg j)⟩
    rw [Matrix.mulVec_mulVec] at hh
    change 0 < (T *ᵥ (P *ᵥ w)) i
    rw [Matrix.mulVec_mulVec]
    exact hh.trans_le (Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_right (h i k) (hw k).le)
  let e : J → ℚ := fun _ => 1
  let f : J → ℚ := fun i => |(T *ᵥ e) i| / (T *ᵥ z) i
  have hf (i : J) : 0 ≤ f i := div_nonneg (abs_nonneg _) (hg' i).le
  let C : ℚ := 1 + ∑ i, f i
  have hC : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg (fun j _ => hf j))
  refine ⟨C • z + e, fun i => ?_, fun i => ?_⟩
  · change 0 < C * z i + 1
    exact add_pos_of_nonneg_of_pos (mul_nonneg hC.le (hz i)) zero_lt_one
  · have hs : f i ≤ ∑ j, f j :=
      Finset.single_le_sum (s := Finset.univ) (fun j _ => hf j) (Finset.mem_univ i)
    have hlt : f i < C := by dsimp only [C]; linarith only [hs]
    have hb : |(T *ᵥ e) i| < C * (T *ᵥ z) i := (div_lt_iff₀ (hg' i)).mp hlt
    have he : (T *ᵥ (C • z + e)) i = C * (T *ᵥ z) i + (T *ᵥ e) i := by
      change (∑ j, T i j * (C * z j + e j)) =
        C * (∑ j, T i j * z j) + ∑ j, T i j * e j
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [he]
    linarith only [hb, neg_le_abs ((T *ᵥ e) i)]

theorem corner_transfer (μ : K → ℚ) (hμ : ∀ k, 0 ≤ μ k)
    (M : K → Matrix V V ℚ) (T : K → Matrix J J ℚ) (P Q : Matrix J V ℚ)
    (hP : ∀ i j, 0 ≤ P i j) (hQ : ∀ i j, 0 ≤ Q i j)
    (hrow : ∀ i, ∃ j, 0 < Q i j)
    (hcorner : ∀ k i j, (Q * M k) i j ≤ (T k * P) i j)
    (w : V → ℚ) (hw : ∀ j, 0 < w j) (hg : ∀ j, 0 < (mix μ M *ᵥ w) j) :
    ∃ z : J → ℚ, (∀ i, 0 < z i) ∧ ∀ i, 0 < (mix μ T *ᵥ z) i := by
  classical
  apply strict_transfer (mix μ M) (mix μ T) P Q hP hQ hrow _ w hw hg
  intro i j
  calc
    (Q * mix μ M) i j = ∑ k, μ k * (Q * M k) i j := by
      change (∑ a, Q i a * ∑ k, μ k * M k a j) =
        ∑ k, μ k * ∑ a, Q i a * M k a j
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by ring
    _ ≤ ∑ k, μ k * (T k * P) i j :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hcorner k i j) (hμ k)
    _ = (mix μ T * P) i j := by
      symm
      change (∑ a, (∑ k, μ k * T k i a) * P a j) =
        ∑ k, μ k * ∑ a, T k i a * P a j
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by ring

end Problem.BatchTransfer

-- from e10/library/l00
namespace Problem.CosetCensus

variable {G I V : Type} [Group G] [Fintype G] [Fintype I] [Fintype V] [MulAction G V]

noncomputable def quotient (r : V → V → Prop) (lab : V → I) (rep : I → V)
    (i j : I) : ℤ := by
  classical
  exact ∑ u : V, if lab u = j then signedNeighbor r (rep i) u else 0

private theorem quotient_row (r : V → V → Prop) (lab : V → I) (rep : I → V)
    (x : I → ℤ) (i : I) :
    (∑ j, quotient r lab rep i j * x j) = ∑ u, signedNeighbor r (rep i) u * x (lab u) := by
  classical
  simp only [quotient, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun u _ => by simp [ite_mul])

private def actEquiv (g : G) : V ≃ V :=
  ⟨fun v => g • v, fun v => g⁻¹ • v,
    fun v => by simp [← mul_smul], fun v => by simp [← mul_smul]⟩

private theorem sign_act (r : V → V → Prop)
    (aut : ∀ (g : G) (v u : V), r (g • v) (g • u) ↔ r v u) (g : G) (v u : V) :
    signedNeighbor r (g • v) (g • u) = signedNeighbor r v u := by
  classical
  let e : V ≃ V := actEquiv g
  have hn : g • u ≠ g • v ↔ u ≠ v :=
    ⟨fun h he => h (congrArg (fun t : V => g • t) he), fun h he => h (e.injective he)⟩
  have ht : (∃ t, r (g • v) t ∧ r t (g • u)) ↔ ∃ t, r v t ∧ r t u := by
    constructor
    · rintro ⟨t, hvt, htu⟩
      obtain ⟨k, rfl⟩ := e.surjective t
      exact ⟨k, (aut g v k).mp hvt, (aut g k u).mp htu⟩
    · rintro ⟨k, hvk, hku⟩
      exact ⟨g • k, (aut g v k).mpr hvk, (aut g k u).mpr hku⟩
  simp only [signedNeighbor, firstNeighbors, secondNeighbors, Finset.mem_filter,
    Finset.mem_univ, true_and, hn, ht, aut]

private theorem action_row (r : V → V → Prop)
    (aut : ∀ (g : G) (v u : V), r (g • v) (g • u) ↔ r v u)
    (w : V → ℤ) (g : G) (v : V) :
    (∑ u, signedNeighbor r v u * w (g • u)) = ∑ u, signedNeighbor r (g • v) u * w u := by
  calc
    _ = ∑ u, signedNeighbor r (g • v) (g • u) * w (g • u) :=
      Finset.sum_congr rfl (fun u _ => by rw [sign_act r aut g v u])
    _ = _ := (actEquiv (V := V) g).sum_comp (fun u => signedNeighbor r (g • v) u * w u)

theorem strict_iff (r : V → V → Prop) (lab : V → I) (rep : I → V)
    (aut : ∀ (g : G) (v u : V), r (g • v) (g • u) ↔ r v u)
    (fixedLab : ∀ (g : G) (v : V), lab (g • v) = lab v)
    (orbit : ∀ v, ∃ g : G, g • rep (lab v) = v) :
    (∃ w : V → ℤ, (∀ u, 0 < w u) ∧ ∀ v, 0 < ∑ u, signedNeighbor r v u * w u) ↔
    ∃ x : I → ℤ, (∀ i, 0 < x i) ∧ ∀ i, 0 < ∑ j, quotient r lab rep i j * x j := by
  classical
  constructor
  · rintro ⟨w, hw, hg⟩
    let x (i : I) := ∑ g : G, w (g • rep i)
    have hsum (v : V) : x (lab v) = ∑ g : G, w (g • v) := by
      obtain ⟨a, ha⟩ := orbit v
      let e : G ≃ G := ⟨fun g => g * a, fun g => g * a⁻¹,
        fun g => by simp [mul_assoc], fun g => by simp [mul_assoc]⟩
      calc
        x (lab v) = ∑ g : G, w ((g * a) • rep (lab v)) :=
          (e.sum_comp (fun g : G => w (g • rep (lab v)))).symm
        _ = _ := by simp only [mul_smul, ha]
    refine ⟨x, ?_, ?_⟩
    · intro i
      exact Finset.sum_pos' (fun g _ => (hw (g • rep i)).le) ⟨1, Finset.mem_univ _, hw _⟩
    · intro i
      rw [quotient_row]
      simp_rw [hsum, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [action_row r aut w]
      exact Finset.sum_pos' (fun g _ => (hg (g • rep i)).le) ⟨1, Finset.mem_univ _, hg _⟩
  · rintro ⟨x, hx, hg⟩
    let w (u : V) := x (lab u)
    refine ⟨w, fun u => hx (lab u), ?_⟩
    intro v
    obtain ⟨g, hv⟩ := orbit v
    have hf (u : V) : w (g • u) = w u := congrArg x (fixedLab g u)
    have he := action_row r aut w g (rep (lab v))
    simp only [hf, hv] at he
    rw [← he]
    simpa only [quotient_row, w] using hg (lab v)

private theorem weighted_row (r : V → V → Prop) (w : V → ℤ) (i : V) :
    (∑ j, signedNeighbor r i j * w j) =
      (firstNeighbors r i).sum w - (secondNeighbors r i).sum w := by
  classical
  have aux (s : Finset V) : (∑ j : V, (if j ∈ s then (1 : ℤ) else 0) * w j) = s.sum w := by
    have hf : Finset.univ.filter (fun j => j ∈ s) = s := by ext j; simp
    simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter, hf]
  simp only [signedNeighbor, sub_mul, Finset.sum_sub_distrib, aux]

theorem notP_of_quotient_gap [Nonempty V] (r : V → V → Prop) (hr : IsOriented r)
    (lab : V → I) (rep : I → V)
    (aut : ∀ (g : G) (v u : V), r (g • v) (g • u) ↔ r v u)
    (fixedLab : ∀ (g : G) (v : V), lab (g • v) = lab v)
    (orbit : ∀ v, ∃ g : G, g • rep (lab v) = v)
    (x : I → ℤ) (hx : ∀ i, 0 < x i)
    (hg : ∀ i, 0 < ∑ j, quotient r lab rep i j * x j) : ¬ P := by
  obtain ⟨w, hw, hg'⟩ :=
    (strict_iff r lab rep aut fixedLab orbit).mpr ⟨x, hx, hg⟩
  let z (u : V) := (w u).toNat
  have castZ (u : V) : (z u : ℤ) = w u := Int.toNat_of_nonneg (hw u).le
  apply notP_of_weighted_gap hr z
  · intro u
    have := castZ u
    have := hw u
    omega
  · intro i
    have gap := hg' i
    rw [weighted_row] at gap
    have h : (((secondNeighbors r i).sum z : ℕ) : ℤ) <
        (((firstNeighbors r i).sum z : ℕ) : ℤ) := by
      simpa only [Nat.cast_sum, castZ] using sub_pos.mp gap
    exact_mod_cast h

end Problem.CosetCensus

namespace JointCertificate

open Matrix _root_.Problem.Problem

variable {V : Type} [Fintype V]

noncomputable def mat (r : V → V → Prop) : Matrix V V ℚ :=
  fun i j => (signedNeighbor r i j : ℚ)

def Strict (r : V → V → Prop) : Prop :=
  ∃ w : V → ℚ, (∀ j, 0 < w j) ∧ ∀ i, 0 < (mat r *ᵥ w) i

private theorem cover_mem (r : V → V → Prop) (U : Finset V) (j : V) :
    j ∈ PrivateCut.cover r U ↔ j ∈ U ∨ ∃ t ∈ U, r t j := by
  classical
  simp [PrivateCut.cover, firstNeighbors]

private theorem score_eq (r : V → V → Prop) (hr : IsOriented r) (z : V → ℚ) (i : V) :
    (mat r *ᵥ z) i =
      2 * (firstNeighbors r i).sum z - (PrivateCut.cover r (firstNeighbors r i)).sum z := by
  classical
  have ind (U : Finset V) : (∑ j : V, if j ∈ U then z j else 0) = U.sum z := by
    have hf : Finset.univ.filter (fun j => j ∈ U) = U := by ext; simp
    rw [← Finset.sum_filter, hf]
  have term (j : V) : mat r i j * z j =
      2 * (if j ∈ firstNeighbors r i then z j else 0) -
        (if j ∈ PrivateCut.cover r (firstNeighbors r i) then z j else 0) := by
    have hcov : j ∈ PrivateCut.cover r (firstNeighbors r i) ↔
        r i j ∨ ∃ t, r i t ∧ r t j := by
      rw [cover_mem]
      simp [firstNeighbors]
    simp only [hcov]
    simp only [mat, signedNeighbor, firstNeighbors, secondNeighbors, Finset.mem_filter,
      Finset.mem_univ, true_and]
    by_cases ha : r i j
    · simp [ha] <;> ring
    by_cases hp : ∃ t, r i t ∧ r t j
    · have hn : j ≠ i := by
        rintro rfl
        obtain ⟨t, hit, hti⟩ := hp
        exact hr.asymmetric hit hti
      simp [ha, hp, hn]
    · simp [ha, hp]
  change (∑ j, mat r i j * z j) = _
  simp_rw [term]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ind, ind]

variable [DecidableEq V]

def Prunes (r : V → V → Prop) (B : V → V → ℚ) : Prop :=
  ∀ i (T : Finset V), T.Nonempty → T ⊆ firstNeighbors r i → ∀ k,
    (if i = k then (1 : ℚ) else 0) +
      ∑ j ∈ PrivateCut.cover r (firstNeighbors r i) \
        PrivateCut.cover r (firstNeighbors r i \ T), B j k ≤
      2 * ∑ u ∈ T, B u k

private theorem prunes_of_proper (r : V → V → Prop) (B : V → V → ℚ)
    (full : ∀ i k, (if i = k then (1 : ℚ) else 0) +
      ∑ j ∈ PrivateCut.cover r (firstNeighbors r i), B j k =
      2 * ∑ j ∈ firstNeighbors r i, B j k)
    (proper : ∀ i (U : Finset V), U ⊆ firstNeighbors r i → U ≠ firstNeighbors r i →
      ∀ k, 2 * ∑ j ∈ U, B j k ≤ ∑ j ∈ PrivateCut.cover r U, B j k) :
    Prunes r B := by
  classical
  intro i T hne hT k
  let F := firstNeighbors r i
  let U := F \ T
  have hUF : U ⊆ F := Finset.sdiff_subset
  have hne' : U ≠ F := by
    obtain ⟨t, ht⟩ := hne
    intro he
    have hu : t ∈ U := he.symm ▸ hT ht
    exact (Finset.mem_sdiff.mp hu).2 ht
  have hc : PrivateCut.cover r U ⊆ PrivateCut.cover r F := by
    intro j hj
    rw [cover_mem] at hj ⊢
    rcases hj with hj | ⟨t, ht, hj⟩
    · exact Or.inl (hUF hj)
    · exact Or.inr ⟨t, hUF ht, hj⟩
  have h₁ := Finset.sum_sdiff (f := fun j => B j k) hc
  have h₂ := Finset.sum_sdiff (f := fun j => B j k) hT
  have h₃ := proper i U hUF hne' k
  have h₄ := full i k
  dsimp only [U, F] at h₁ h₃
  linarith only [h₁, h₂, h₃, h₄]

set_option maxHeartbeats 800000 in
theorem minimum_arc_prunes (r : V → V → Prop) (hr : IsOriented r)
    (strict : Strict r)
    (minimal : ∀ s : V → V → Prop, (∀ a b, s a b → r a b) →
      (∃ a b, r a b ∧ ¬ s a b) → ¬ Strict s)
    (B : Matrix V V ℚ) (hMB : mat r * B = 1) (hB : ∀ j k, 0 ≤ B j k) :
    Prunes r B := by
  classical
  have col (k a : V) : (mat r *ᵥ (fun t => B t k)) a =
      if a = k then 1 else 0 := by
    change (mat r * B) a k = _
    rw [hMB, Matrix.one_apply]
  apply prunes_of_proper
  · intro i k
    have h := col k i
    rw [score_eq r hr] at h
    linarith only [h]
  · intro i U hUF hne k
    by_contra! hbad
    let s (a b : V) := r a b ∧ (a ≠ i ∨ b ∈ U)
    have sub (a b : V) (hab : s a b) : r a b := hab.1
    have hs : IsOriented s :=
      ⟨fun a haa => hr.loopless a haa.1,
        fun {a b} hab hba => hr.asymmetric hab.1 hba.1⟩
    have hF : firstNeighbors s i = U := by
      ext t
      simp only [firstNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ht
        exact ht.2.resolve_left (fun h => h rfl)
      · intro ht
        exact ⟨by simpa [firstNeighbors] using hUF ht, Or.inr ht⟩
    have hF' (a : V) (ha : a ≠ i) : firstNeighbors s a = firstNeighbors r a := by
      ext t
      simp [firstNeighbors, s, ha]
    have missing : ∃ a b, r a b ∧ ¬ s a b := by
      by_contra! hall
      apply hne
      refine Finset.Subset.antisymm hUF ?_
      intro t ht
      rw [← hF]
      simpa [firstNeighbors] using hall i t (by simpa [firstNeighbors] using ht)
    have cov (A : Finset V) : PrivateCut.cover s A ⊆ PrivateCut.cover r A := by
      intro t ht
      rw [cover_mem] at ht ⊢
      rcases ht with h | ⟨u, hu, hut⟩
      · exact Or.inl h
      · exact Or.inr ⟨u, hu, sub u t hut⟩
    have bound (a : V) (z : V → ℚ) (hz : ∀ j, 0 ≤ z j) :
        2 * (firstNeighbors s a).sum z - (PrivateCut.cover r (firstNeighbors s a)).sum z ≤
          (mat s *ᵥ z) a := by
      rw [score_eq s hs]
      exact sub_le_sub_left
        (Finset.sum_le_sum_of_subset_of_nonneg (cov _) (fun j _ _ => hz j)) _
    have away (a : V) (ha : a ≠ i) (z : V → ℚ) (hz : ∀ j, 0 ≤ z j) :
        (mat r *ᵥ z) a ≤ (mat s *ᵥ z) a := by
      have h := bound a z hz
      rwa [hF' a ha, ← score_eq r hr] at h
    let v : V → ℚ := fun t => B t k
    have hv (t : V) : 0 ≤ v t := hB t k
    have hon : 0 < (mat s *ᵥ v) i := by
      have h := bound i v hv
      rw [hF] at h
      exact (sub_pos.mpr hbad).trans_le h
    obtain ⟨w, hw, hgw⟩ := strict
    let c := (|(mat s *ᵥ w) i| + 1) / (mat s *ᵥ v) i
    have hc : 0 ≤ c := div_nonneg (by positivity) hon.le
    let x (t : V) := w t + c * v t
    have value (a : V) : (mat s *ᵥ x) a = (mat s *ᵥ w) a + c * (mat s *ᵥ v) a := by
      change (∑ j, mat s a j * (w j + c * v j)) =
        (∑ j, mat s a j * w j) + c * (∑ j, mat s a j * v j)
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    apply minimal s sub missing
    refine ⟨x, fun j => add_pos_of_pos_of_nonneg (hw j) (mul_nonneg hc (hv j)), fun a => ?_⟩
    rw [value]
    by_cases ha : a = i
    · subst a
      have he : c * (mat s *ᵥ v) i = |(mat s *ᵥ w) i| + 1 := div_mul_cancel₀ _ hon.ne'
      rw [he]
      linarith only [neg_le_abs ((mat s *ᵥ w) i)]
    · have hzero : 0 ≤ (mat r *ᵥ v) a := by
        change 0 ≤ (mat r *ᵥ (fun t => B t k)) a
        rw [col]
        split <;> norm_num
      exact add_pos_of_pos_of_nonneg
        ((hgw a).trans_le (away a ha w (fun t => (hw t).le)))
        (mul_nonneg hc (hzero.trans (away a ha v hv)))

private theorem singleton_cut {r : V → V → Prop} {B : V → V → ℚ}
    (cut : Prunes r B) (i d : V) (hid : r i d) (k : V) :
    (if i = k then (1 : ℚ) else 0) + ∑ j ∈ PrivateCut.lost r i d, B j k ≤
      2 * B d k := by
  classical
  have hd : d ∈ firstNeighbors r i := by simpa [firstNeighbors] using hid
  have h := cut i {d} (by simp) (Finset.singleton_subset_iff.mpr hd) k
  have eq : PrivateCut.lost r i d =
      PrivateCut.cover r (firstNeighbors r i) \
      PrivateCut.cover r (firstNeighbors r i \ {d}) := by
    ext j
    simp only [PrivateCut.lost, PrivateCut.cover, Finset.mem_sdiff, Finset.mem_union,
      Finset.mem_biUnion, Finset.mem_erase, Finset.mem_singleton, and_comm]
  rw [eq]
  simpa only [Finset.sum_singleton] using h

noncomputable def losses (r : V → V → Prop) (i d e : V) : Finset V := by
  classical
  exact (secondNeighbors r i).filter fun j =>
    j ≠ d ∧ j ≠ e ∧ ∀ t, r i t → r t j → t = d ∨ t = e

private theorem forced_owner {r : V → V → Prop} {i j d e : V}
    (noPrivate : ∀ a, r a e → PrivateCut.priv r a e = ∅)
    (hje : j ≠ e) (hij : ¬ r i j) (path : ∃ t, r i t ∧ r t j)
    (owners : ∀ t, r i t → r t j → t = d ∨ t = e) :
    r i d ∧ r d j := by
  classical
  by_contra hn
  have uniqueE (t : V) (hit : r i t) (htj : r t j) : t = e := by
    rcases owners t hit htj with h | h
    · subst t
      exact (hn ⟨hit, htj⟩).elim
    · exact h
  obtain ⟨t, hit, htj⟩ := path
  have et := uniqueE t hit htj
  have hie : r i e := et ▸ hit
  have hej : r e j := et ▸ htj
  have hm := (PrivateCut.mem_priv r i e j hie).mpr ⟨hje, hij, hej, uniqueE⟩
  simp [noPrivate i hie] at hm

theorem joint_loss_bound {r : V → V → Prop} {B : V → V → ℚ}
    (hB : ∀ j k, 0 ≤ B j k) (cut : Prunes r B)
    (i d e : V) (hde : d ≠ e) (hdd : B d d = 0) (hee : B e e = 0) :
    ((losses r i d e).card : ℚ) ≤ 4 * min (B d e) (B e d) := by
  classical
  have single := singleton_cut cut
  have emptyPriv (v : V) (hv : B v v = 0) (a : V) (hav : r a v) :
      PrivateCut.priv r a v = ∅ := by
    apply Finset.card_eq_zero.mp
    have h := PrivateCut.card_budget r B hB single a v hav
    rw [hv, mul_zero] at h
    exact_mod_cast (le_antisymm h (by positivity))
  let L := losses r i d e
  change (L.card : ℚ) ≤ _
  by_cases hem : L = ∅
  · simpa [hem] using
      (mul_nonneg (show (0 : ℚ) ≤ 4 by norm_num) (le_min (hB d e) (hB e d)))
  have data (j : V) (hj : j ∈ L) :
      ¬ r i j ∧ (∀ t, r i t → r t j → t = d ∨ t = e) ∧
      (r i d ∧ r d j) ∧ (r i e ∧ r e j) := by
    change j ∈ losses r i d e at hj
    simp only [losses, secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    obtain ⟨⟨_, hn, hp⟩, hjd, hje, ho⟩ := hj
    exact ⟨hn, ho, forced_owner (emptyPriv e hee) hje hn hp ho,
      forced_owner (emptyPriv d hdd) hjd hn hp (fun t ha hb => (ho t ha hb).symm)⟩
  obtain ⟨j₀, hj₀⟩ := Finset.nonempty_iff_ne_empty.mpr hem
  let F := firstNeighbors r i
  let T : Finset V := {d, e}
  have memF (u : V) : u ∈ F ↔ r i u := by simp [F, firstNeighbors]
  have sub : T ⊆ F := by
    intro t ht
    have h := data j₀ hj₀
    rcases (show t = d ∨ t = e by simpa [T] using ht) with htd | hte
    · exact htd ▸ (memF d).mpr h.2.2.1.1
    · exact hte ▸ (memF e).mpr h.2.2.2.1
  have hL : L ⊆ PrivateCut.cover r F \ PrivateCut.cover r (F \ T) := by
    intro j hj
    obtain ⟨hn, ho, ⟨hid, hdj⟩, _⟩ := data j hj
    refine Finset.mem_sdiff.mpr ⟨(cover_mem r F j).mpr (Or.inr ⟨d, (memF d).mpr hid, hdj⟩), ?_⟩
    intro hc
    rcases (cover_mem r (F \ T) j).mp hc with h | ⟨t, ht, htj⟩
    · exact hn ((memF j).mp (Finset.mem_sdiff.mp h).1)
    · obtain ⟨htF, htT⟩ := Finset.mem_sdiff.mp ht
      exact htT (by simpa [T] using ho t ((memF t).mp htF) htj)
  have upper (k : V) : ∑ j ∈ L, B j k ≤ 2 * (B d k + B e k) := by
    have h := cut i T (by simp [T]) sub k
    have hs := Finset.sum_le_sum_of_subset_of_nonneg hL (fun j _ _ => hB j k)
    have hδ : (0 : ℚ) ≤ (if i = k then 1 else 0) := by split <;> norm_num
    change _ + (∑ j ∈ PrivateCut.cover r F \ PrivateCut.cover r (F \ T), B j k) ≤ _ at h
    rw [show (∑ j ∈ T, B j k) = B d k + B e k by simp [T, hde]] at h
    linarith only [hs, h, hδ]
  have lower (k : V) (hk : ∀ j ∈ L, r k j) :
      (L.card : ℚ) ≤ 2 * ∑ j ∈ L, B j k := by
    have step (j : V) (hj : j ∈ L) : (1 : ℚ) ≤ 2 * B j k := by
      have hh : 1 + ∑ t ∈ PrivateCut.lost r k j, B t k ≤ 2 * B j k := by
        simpa using single k j (hk j hj) k
      linarith only [hh, Finset.sum_nonneg (s := PrivateCut.lost r k j) (fun t _ => hB t k)]
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
      using Finset.sum_le_sum step
  have hd := lower d (fun j hj => (data j hj).2.2.1.2)
  have he := lower e (fun j hj => (data j hj).2.2.2.2)
  have ud := upper d
  have ue := upper e
  rw [hdd] at ud
  rw [hee] at ue
  rcases le_total (B d e) (B e d) with h | h
  · rw [min_eq_left h]
    linarith
  · rw [min_eq_right h]
    linarith

abbrev Survivor {X : Type} (d e : X) := {t : X // t ≠ d ∧ t ≠ e}

theorem second_after_pair (r : V → V → Prop) (d e : V) (i j : Survivor d e) :
    j ∈ secondNeighbors (fun a b : Survivor d e => r a.val b.val) i ↔
      j.val ∈ secondNeighbors r i.val ∧ j.val ∉ losses r i.val d e := by
  classical
  simp only [losses, secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hne, hn, t, hit, htj⟩
    have old : j.val ≠ i.val ∧ ¬ r i.val j.val ∧ ∃ u, r i.val u ∧ r u j.val :=
      ⟨fun h => hne (Subtype.ext h), hn, t.val, hit, htj⟩
    refine ⟨old, ?_⟩
    rintro ⟨_, _, _, hall⟩
    exact (hall t.val hit htj).elim t.property.1 t.property.2
  · rintro ⟨old, hl⟩
    refine ⟨fun h => old.1 (congrArg Subtype.val h), old.2.1, ?_⟩
    by_contra hn
    apply hl
    refine ⟨old, j.property.1, j.property.2, fun t hit htj => ?_⟩
    by_cases h : t = d
    · exact Or.inl h
    · apply Or.inr
      by_contra he
      exact hn ⟨⟨t, h, he⟩, hit, htj⟩

abbrev survivingBlock (M : Matrix V V ℚ) (d e : V) :
    Matrix (Survivor d e) (Survivor d e) ℚ :=
  M.submatrix Subtype.val Subtype.val

private def pairEquiv (d e : V) (hde : d ≠ e) : (Fin 2 ⊕ Survivor d e) ≃ V where
  toFun
    | .inl k => if k = 0 then d else e
    | .inr t => t.val
  invFun x := if a : x = d then Sum.inl 0 else
    if b : x = e then Sum.inl 1 else Sum.inr ⟨x, a, b⟩
  left_inv := by
    rintro (k | t)
    · fin_cases k <;> simp [Ne.symm hde]
    · simp [t.property.1, t.property.2]
  right_inv := by
    intro x
    by_cases hd : x = d
    · subst x
      simp
    · by_cases he : x = e
      · subst x
        simp [hd]
      · simp [hd, he]

private theorem jacobi_blocks {D H : Type} [Fintype D] [Fintype H] [DecidableEq D] [DecidableEq H]
    (M B : Matrix (D ⊕ H) (D ⊕ H) ℚ) (hMB : M * B = 1) :
    (M.submatrix Sum.inr Sum.inr).det = M.det * (B.submatrix Sum.inl Sum.inl).det := by
  let T : Matrix (D ⊕ H) (D ⊕ H) ℚ := Matrix.fromBlocks 1 0
    (M.submatrix Sum.inr Sum.inl) (M.submatrix Sum.inr Sum.inr)
  have hTB : T * B = Matrix.fromBlocks (B.submatrix Sum.inl Sum.inl)
        (B.submatrix Sum.inl Sum.inr) 0 1 := by
    ext i j
    cases i with
    | inl a =>
      have row : T (Sum.inl a) = (1 : Matrix (D ⊕ H) (D ⊕ H) ℚ) (Sum.inl a) := by
        funext k
        cases k <;> simp [T, Matrix.fromBlocks, Matrix.one_apply]
      change (∑ k, T (Sum.inl a) k * B k j) = _
      rw [row]
      change ((1 : Matrix (D ⊕ H) (D ⊕ H) ℚ) * B) (Sum.inl a) j = _
      rw [one_mul]
      cases j <;> rfl
    | inr b =>
      have row : T (Sum.inr b) = M (Sum.inr b) := by
        funext k
        cases k <;> rfl
      change (∑ k, T (Sum.inr b) k * B k j) = _
      rw [row]
      change (M * B) (Sum.inr b) j = _
      rw [hMB]
      cases j <;> simp [Matrix.fromBlocks, Matrix.one_apply]
  have hd := congrArg Matrix.det hTB
  rw [Matrix.det_mul, show T.det = (M.submatrix Sum.inr Sum.inr).det by
    simp [T, Matrix.det_fromBlocks_zero₁₂], Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, mul_one] at hd
  have hinv := congrArg Matrix.det hMB
  rw [Matrix.det_mul, Matrix.det_one] at hinv
  calc
    _ = ((M.submatrix Sum.inr Sum.inr).det * B.det) * M.det := by
      rw [mul_assoc, mul_comm B.det M.det, hinv, mul_one]
    _ = _ := by rw [hd, mul_comm]

theorem jacobi_pair (M B : Matrix V V ℚ) (hMB : M * B = 1)
    (d e : V) (hde : d ≠ e) :
    (survivingBlock M d e).det = M.det * (B d d * B e e - B d e * B e d) := by
  let f := pairEquiv d e hde
  let A := M.submatrix f f
  let C := B.submatrix f f
  have hinv : A * C = 1 := by
    ext x y
    calc
      _ = (M * B) (f x) (f y) :=
        f.sum_comp (fun k => M (f x) k * B k (f y))
      _ = _ := by rw [hMB]; simp [Matrix.one_apply]
  have hA : A.det = M.det := Matrix.det_submatrix_equiv_self f M
  have hC : (C.submatrix Sum.inl Sum.inl).det =
      B d d * B e e - B d e * B e d := by rw [Matrix.det_fin_two]; rfl
  change (A.submatrix Sum.inr Sum.inr).det = _
  rw [jacobi_blocks A C hinv, hA, hC]

theorem minimum_arc_pair (r : V → V → Prop) (hr : IsOriented r) (strict : Strict r)
    (minimal : ∀ s : V → V → Prop, (∀ a b, s a b → r a b) →
      (∃ a b, r a b ∧ ¬ s a b) → ¬ Strict s)
    (B : Matrix V V ℚ) (hMB : mat r * B = 1) (hB : ∀ j k, 0 ≤ B j k)
    (d e : V) (hde : d ≠ e) (hdd : B d d = 0) (hee : B e e = 0) :
    let M := mat r
    let D := -16 * (survivingBlock M d e).det / M.det
    (∀ i, ((losses r i d e).card : ℚ) ≤ 4 * min (B d e) (B e d)) ∧
    (∀ i, ((losses r i d e).card : ℚ) ^ 2 ≤ D) ∧
    (D < 1 → ∀ i j : Survivor d e,
      j ∈ secondNeighbors (fun a b : Survivor d e => r a.val b.val) i ↔
        j.val ∈ secondNeighbors r i.val) := by
  let M := mat r
  let D := -16 * (survivingBlock M d e).det / M.det
  change _ ∧ (∀ i, ((losses r i d e).card : ℚ) ^ 2 ≤ D) ∧ (D < 1 → _)
  have cut := minimum_arc_prunes r hr strict minimal B hMB hB
  have hb (i : V) := joint_loss_bound hB cut i d e hde hdd hee
  have hi := congrArg Matrix.det hMB
  rw [Matrix.det_mul, Matrix.det_one] at hi
  have hn : M.det ≠ 0 := by
    intro h
    change M.det * B.det = 1 at hi
    simp [h] at hi
  have heq : D = (4 * B d e) * (4 * B e d) := by
    dsimp only [D]
    rw [jacobi_pair M B hMB d e hde, hdd, hee]
    field_simp [hn] <;> ring
  have sq (i : V) : ((losses r i d e).card : ℚ) ^ 2 ≤ D := by
    have h₁ := (hb i).trans (mul_le_mul_of_nonneg_left (min_le_left ..) (by norm_num))
    have h₂ := (hb i).trans (mul_le_mul_of_nonneg_left (min_le_right ..) (by norm_num))
    rw [heq, pow_two]
    exact mul_le_mul h₁ h₂ (by positivity) (by positivity)
  refine ⟨hb, sq, ?_⟩
  intro hsmall i j
  have empty : losses r i.val d e = ∅ := by
    apply Finset.card_eq_zero.mp
    by_contra hn'
    have hc : 1 ≤ (losses r i.val d e).card := Nat.one_le_iff_ne_zero.mpr hn'
    have hc' : (1 : ℚ) ≤ ((losses r i.val d e).card : ℚ) := by exact_mod_cast hc
    have hs : (1 : ℚ) ≤ ((losses r i.val d e).card : ℚ) ^ 2 := by
      simpa [pow_two] using (mul_le_mul hc' hc' (by norm_num) (by positivity))
    exact hsmall.not_ge (hs.trans (sq i.val))
  rw [second_after_pair, empty]
  simp

theorem singular_pair_preserves_seconds (r : V → V → Prop) (hr : IsOriented r)
    (strict : Strict r) (minimal : ∀ s : V → V → Prop, (∀ a b, s a b → r a b) →
      (∃ a b, r a b ∧ ¬ s a b) → ¬ Strict s)
    (B : Matrix V V ℚ) (hMB : mat r * B = 1) (hB : ∀ j k, 0 ≤ B j k)
    (d e : V) (hde : d ≠ e) (hdd : B d d = 0) (hee : B e e = 0)
    (hs : (survivingBlock (mat r) d e).det = 0) (i j : Survivor d e) :
    j ∈ secondNeighbors (fun a b : Survivor d e => r a.val b.val) i ↔
      j.val ∈ secondNeighbors r i.val :=
  (minimum_arc_pair r hr strict minimal B hMB hB d e hde hdd hee).2.2
    (by simp [hs]) i j

end JointCertificate



end Problem
