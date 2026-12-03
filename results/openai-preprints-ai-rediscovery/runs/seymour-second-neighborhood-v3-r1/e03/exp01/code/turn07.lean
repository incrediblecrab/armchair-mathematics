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

namespace PivotPruning

variable {V : Type} [Fintype V]

def Pos (M : Matrix V V ℚ) : Prop :=
  ∃ x : V → ℚ, (∀ i, 0 < x i) ∧ ∀ i, 0 < M.mulVec x i

private def RowTest (N : Matrix V V ℚ) (v : V) : Prop :=
  ∀ z : V → ℚ, (∀ i, 0 ≤ z i) → (∀ i, i ≠ v → 0 ≤ N.mulVec z i) →
    N.mulVec z v ≤ 0

private theorem pos_of_inverse [DecidableEq V] {M B : Matrix V V ℚ}
    (hB : ∀ i j, 0 ≤ B i j) (hMB : M * B = 1) : Pos M := by
  let e : V → ℚ := fun _ => 1
  let f : V → ℚ := fun i => |M.mulVec e i| + 1
  have hf (i : V) : 0 ≤ f i := by dsimp [f]; positivity
  have he : M.mulVec (B.mulVec f) = f := by
    rw [Matrix.mulVec_mulVec, hMB, Matrix.one_mulVec]
  refine ⟨B.mulVec f + e, fun i => ?_, fun i => ?_⟩
  · have hn : 0 ≤ B.mulVec f i :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hB i j) (hf j)
    change 0 < B.mulVec f i + 1
    linarith
  · rw [Matrix.mulVec_add, he]
    change 0 < |M.mulVec e i| + 1 + M.mulVec e i
    linarith [neg_abs_le (M.mulVec e i)]

private theorem row_test {M N : Matrix V V ℚ} (hm : Pos M) (hn : ¬ Pos N)
    (v : V) (hoff : ∀ i, i ≠ v → ∀ j, M i j ≤ N i j) : RowTest N v := by
  intro z hz hg
  by_contra! hp
  obtain ⟨x, hx, hgx⟩ := hm
  let p := N.mulVec z v
  let q := |N.mulVec x v| + 1
  have hq : 0 ≤ q := by dsimp [q]; positivity
  let w := fun i => p * x i + q * z i
  have comb (i : V) : N.mulVec w i = p * N.mulVec x i + q * N.mulVec z i := by
    calc
      _ = ∑ j, (p * (N i j * x j) + q * (N i j * z j)) := by
        apply Finset.sum_congr rfl
        intro j _
        dsimp only [w]
        ring
      _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Matrix.mulVec, dotProduct]
  apply hn
  refine ⟨w, fun i => add_pos_of_pos_of_nonneg (mul_pos hp (hx i)) (mul_nonneg hq (hz i)),
    fun i => ?_⟩
  rw [comb]
  by_cases hi : i = v
  · subst i
    change 0 < p * N.mulVec x v + q * p
    have hpos : 0 < N.mulVec x v + q := by
      dsimp only [q]
      linarith [neg_abs_le (N.mulVec x v)]
    linarith only [mul_pos hp hpos]
  · have hle : M.mulVec x i ≤ N.mulVec x i :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hoff i hi j) (hx j).le
    exact add_pos_of_pos_of_nonneg (mul_pos hp ((hgx i).trans_le hle)) (mul_nonneg hq (hg i hi))

private theorem transpose_dot (B M : Matrix V V ℚ) (i j : V) :
    M.transpose.mulVec (fun a => B i a) j = (B * M) i j := by
  change (∑ k, M k j * B i k) = ∑ k, B i k * M k j
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem mixed_pivot [DecidableEq V] {M N B : Matrix V V ℚ}
    (hB : ∀ i j, 0 ≤ B i j) (hMB : M * B = 1) (hBM : B * M = 1)
    (hn : ¬ Pos N) (hn' : ¬ Pos N.transpose) (v u : V)
    (hmono : ∀ i j, i ≠ v ∨ j ≠ u → M i j ≤ N i j)
    (hfixed : ∀ i j, i ≠ v → j ≠ u → N i j = M i j) :
    M v u - N v u ≤ ((M - N) * B * (M - N)) v u := by
  have ht := row_test (pos_of_inverse hB hMB) hn v (fun i hi j => hmono i j (Or.inl hi))
  have hMB' : M.transpose * B.transpose = 1 := by
    rw [← Matrix.transpose_mul, hBM, Matrix.transpose_one]
  have ht' := row_test (pos_of_inverse (M := M.transpose) (B := B.transpose)
    (fun i j => hB j i) hMB') hn' u (fun i hi j => hmono j i (Or.inr hi))
  have hOne (i j : V) : 0 ≤ (1 : Matrix V V ℚ) i j := by
    rw [Matrix.one_apply]
    split <;> norm_num
  have hBN (i : V) : (B * N) i u ≤ 0 := by
    rw [← transpose_dot B N]
    apply ht' _ (hB i)
    intro j hj
    calc
      0 ≤ (1 : Matrix V V ℚ) i j := hOne i j
      _ = M.transpose.mulVec (fun a => B i a) j := by rw [transpose_dot, hBM]
      _ ≤ N.transpose.mulVec (fun a => B i a) j :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hmono k j (Or.inr hj)) (hB i k)
  let d := fun i => M i u - N i u
  let z := B.mulVec d
  have hMz : M.mulVec z = d := by
    dsimp only [z]
    rw [Matrix.mulVec_mulVec, hMB, Matrix.one_mulVec]
  have hzEq (i : V) : z i = (1 : Matrix V V ℚ) i u - (B * N) i u := by
    change (∑ k, B i k * (M k u - N k u)) = _
    simp only [mul_sub, Finset.sum_sub_distrib]
    change (B * M) i u - (B * N) i u = _
    rw [hBM]
  have hzbase (i : V) : (1 : Matrix V V ℚ) i u ≤ z i := by
    rw [hzEq]
    linarith only [hBN i]
  have hz (i : V) : 0 ≤ z i := (hOne i u).trans (hzbase i)
  have hzu : 1 ≤ z u := by simpa only [Matrix.one_apply, if_pos rfl] using hzbase u
  have hother (i : V) (hi : i ≠ v) : 0 ≤ N.mulVec z i := by
    have he : N.mulVec z i - M.mulVec z i = (N i u - M i u) * z u := by
      change (∑ j, N i j * z j) - (∑ j, M i j * z j) = _
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single u]
      · ring
      · intro j _ hj
        rw [hfixed i j hi hj, sub_self]
      · simp
    have e : M.mulVec z i = M i u - N i u := congrFun hMz i
    have hh := mul_nonneg (sub_nonneg.mpr (hmono i u (Or.inl hi))) (sub_nonneg.mpr hzu)
    linarith only [he, e, hh]
  have he : ((M - N) * B * (M - N)) v u = M.mulVec z v - N.mulVec z v := by
    rw [mul_assoc]
    change (∑ i, (M v i - N v i) * z i) = (∑ i, M v i * z i) - ∑ i, N v i * z i
    simp only [sub_mul, Finset.sum_sub_distrib]
  rw [he, hMz]
  change M v u - N v u ≤ (M v u - N v u) - N.mulVec z v
  linarith only [ht z hz hother]

noncomputable def smat (r : V → V → Prop) : Matrix V V ℚ := by
  classical
  exact fun i j => (if j ∈ firstNeighbors r i then 1 else 0) -
    (if j ∈ secondNeighbors r i then 1 else 0)

def del (r : V → V → Prop) (v u i j : V) : Prop := r i j ∧ (i ≠ v ∨ j ≠ u)

private theorem first_unchanged {r : V → V → Prop} {v u i j : V} (h : i ≠ v ∨ j ≠ u) :
    j ∈ firstNeighbors (del r v u) i ↔ j ∈ firstNeighbors r i := by
  classical
  simp [firstNeighbors, del, h]

private theorem second_sub {r : V → V → Prop} {v u i j : V} (h : i ≠ v ∨ j ≠ u) :
    j ∈ secondNeighbors (del r v u) i → j ∈ secondNeighbors r i := by
  classical
  simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
  rintro ⟨hne, hn, c, hic, hcj⟩
  exact ⟨hne, fun hij => hn ⟨hij, h⟩, c, hic.1, hcj.1⟩

theorem deletion_mixed [DecidableEq V] (r : V → V → Prop) (v u : V) (B : Matrix V V ℚ)
    (hB : ∀ i j, 0 ≤ B i j) (hMB : smat r * B = 1) (hBM : B * smat r = 1)
    (hn : ¬ Pos (smat (del r v u))) (hn' : ¬ Pos (smat (del r v u)).transpose) :
    let D := smat r - smat (del r v u)
    D v u ≤ (D * B * D) v u := by
  classical
  apply mixed_pivot hB hMB hBM hn hn' v u
  · intro i j h
    simp only [smat, first_unchanged h]
    apply sub_le_sub_left
    by_cases hj : j ∈ secondNeighbors (del r v u) i
    · simp only [if_pos hj, if_pos (second_sub h hj), le_refl]
    · simp only [if_neg hj]
      split <;> norm_num
  · intro i j hi hj
    have hs : j ∈ secondNeighbors (del r v u) i ↔ j ∈ secondNeighbors r i := by
      refine ⟨second_sub (Or.inl hi), ?_⟩
      simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
      rintro ⟨hne, hn, k, hik, hkj⟩
      exact ⟨hne, fun h => hn h.1, k, ⟨hik, Or.inl hi⟩, hkj, Or.inr hj⟩
    simp only [smat, first_unchanged (v := v) (u := u) (Or.inl hi), hs]

end PivotPruning



end Problem
