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

def prune (r : V → V → Prop) (v : V) (U : Finset V) (a b : V) : Prop :=
  r a b ∧ (a = v → b ∈ U)

noncomputable def cover (r : V → V → Prop) (U : Finset V) : Finset V := by
  classical
  exact U ∪ U.biUnion (firstNeighbors r)

private theorem memF {r : V → V → Prop} {a b : V} :
    b ∈ firstNeighbors r a ↔ r a b := by classical simp [firstNeighbors]

private theorem memS {r : V → V → Prop} {a b : V} :
    b ∈ secondNeighbors r a ↔ b ≠ a ∧ ¬ r a b ∧ ∃ c, r a c ∧ r c b := by
  classical simp [secondNeighbors]

private theorem memE {r : V → V → Prop} {p : V × V} :
    p ∈ edges r ↔ r p.1 p.2 := by
  classical
  exact ⟨fun h => (Finset.mem_filter.mp h).2,
    fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩

theorem prune_oriented {r : V → V → Prop} (h : IsOriented r) (v : V) (U : Finset V) :
    IsOriented (prune r v U) :=
  ⟨fun a ha => h.loopless a ha.1, fun {_ _} hab hba => h.asymmetric hab.1 hba.1⟩

theorem prune_lt {r : V → V → Prop} {v : V} {U : Finset V}
    (hu : U ⊆ firstNeighbors r v) (hne : U ≠ firstNeighbors r v) :
    (edges (prune r v U)).card < (edges r).card := by
  classical
  apply Finset.card_lt_card
  apply lt_of_le_of_ne
  · exact fun p hp => memE.mpr (memE.mp hp).1
  · intro he
    apply hne
    apply le_antisymm hu
    intro b hb
    have hh : (v,b) ∈ edges r := memE.mpr (memF.mp hb)
    rw [← he] at hh
    exact (memE.mp hh).2 rfl

theorem prune_first {r : V → V → Prop} {v : V} {U : Finset V}
    (hu : U ⊆ firstNeighbors r v) : firstNeighbors (prune r v U) v = U := by
  ext b
  rw [memF]
  exact ⟨fun h => h.2 rfl, fun hb => ⟨memF.mp (hu hb), fun _ => hb⟩⟩

theorem prune_cover [DecidableEq V] {r : V → V → Prop} (hr : IsOriented r)
    {v : V} {U : Finset V} (hu : U ⊆ firstNeighbors r v) :
    cover r U = U ∪ secondNeighbors (prune r v U) v := by
  classical
  ext b
  simp only [cover, Finset.mem_union, Finset.mem_biUnion, memF, memS]
  constructor
  · rintro (hb | ⟨a, ha, hab⟩)
    · exact Or.inl hb
    · by_cases hb : b ∈ U
      · exact Or.inl hb
      · have hva := memF.mp (hu ha)
        refine Or.inr ⟨?_, fun hp => hb (hp.2 rfl), a, ⟨hva, fun _ => ha⟩, hab, ?_⟩
        · rintro rfl
          exact hr.asymmetric hva hab
        · rintro rfl
          exact (hr.loopless _ hva).elim
  · rintro (hb | ⟨_, _, a, hva, hab⟩)
    · exact Or.inl hb
    · exact Or.inr ⟨a, hva.2 rfl, hab.1⟩

theorem prune_gap {r : V → V → Prop} (hr : IsOriented r) {v : V} {U : Finset V}
    (hu : U ⊆ firstNeighbors r v) (w : V → ℚ) :
    gap (prune r v U) w v = 2 * U.sum w - (cover r U).sum w := by
  classical
  have hd : Disjoint U (secondNeighbors (prune r v U) v) := by
    refine Finset.disjoint_left.mpr fun b hb hs => (memS.mp hs).2.1 ?_
    exact ⟨memF.mp (hu hb), fun _ => hb⟩
  rw [gap, prune_first hu, prune_cover hr hu, Finset.sum_union hd]
  ring

theorem prune_other {r : V → V → Prop} {v a : V} (ha : a ≠ v) (U : Finset V)
    {w : V → ℚ} (hw : ∀ b, 0 ≤ w b) :
    gap r w a ≤ gap (prune r v U) w a := by
  classical
  have hf : firstNeighbors (prune r v U) a = firstNeighbors r a := by
    ext b
    simp [memF, prune, ha]
  have hs : secondNeighbors (prune r v U) a ⊆ secondNeighbors r a := by
    intro b hb
    obtain ⟨hne, hn, c, hac, hcb⟩ := memS.mp hb
    exact memS.mpr ⟨hne, fun hab => hn ⟨hab, fun he => (ha he).elim⟩, c, hac.1, hcb.1⟩
  unfold gap
  rw [hf]
  exact sub_le_sub_left (Finset.sum_le_sum_of_subset_of_nonneg hs (fun b _ _ => hw b)) _

theorem gap_comb (r : V → V → Prop) (p q : ℚ) (x y : V → ℚ) (v : V) :
    gap r (fun i => p * x i + q * y i) v = p * gap r x v + q * gap r y v := by
  simp only [gap, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem cone_cut {r : V → V → Prop} (hr : IsOriented r) (ho : Obstruct r) (hm : ArcMin r)
    {z : V → ℚ} (hz : ∀ i, 0 ≤ z i) (hg : ∀ i, 0 ≤ gap r z i)
    {v : V} {U : Finset V} (hu : U ⊆ firstNeighbors r v) (hne : U ≠ firstNeighbors r v) :
    2 * U.sum z ≤ (cover r U).sum z := by
  classical
  by_contra! h
  obtain ⟨w, hw, hgw⟩ := ho
  let s := prune r v U
  have hp : 0 < gap s z v := by
    change 0 < gap (prune r v U) z v
    rw [prune_gap hr hu]
    linarith
  let q := |gap s w v| + 1
  have hq : 0 ≤ q := by dsimp [q]; positivity
  let x := fun i => gap s z v * w i + q * z i
  have hx (i : V) : 0 < x i :=
    add_pos_of_pos_of_nonneg (mul_pos hp (hw i)) (mul_nonneg hq (hz i))
  apply hm s (prune_oriented hr v U) (prune_lt hu hne)
  refine ⟨x, hx, fun i => ?_⟩
  by_cases he : i = v
  · subst i
    dsimp only [x]
    rw [gap_comb, mul_comm q, ← mul_add]
    apply mul_pos hp
    dsimp only [q]
    linarith [neg_abs_le (gap s w v)]
  · apply lt_of_lt_of_le _ (prune_other he U fun b => (hx b).le)
    dsimp only [x]
    rw [gap_comb]
    exact add_pos_of_pos_of_nonneg (mul_pos hp (hgw i)) (mul_nonneg hq (hg i))

theorem full_gap {r : V → V → Prop} (hr : IsOriented r) (z : V → ℚ) (v : V) :
    gap r z v = 2 * (firstNeighbors r v).sum z - (cover r (firstNeighbors r v)).sum z := by
  have he : prune r v (firstNeighbors r v) = r := by
    funext a b
    apply propext
    refine ⟨fun h => h.1, fun hab => ⟨hab, ?_⟩⟩
    rintro rfl
    exact memF.mpr hab
  simpa only [he] using prune_gap hr (v := v) (U := firstNeighbors r v) (fun _ ha => ha) z

theorem cover_mono (r : V → V → Prop) {s t : Finset V} (hst : s ⊆ t) :
    cover r s ⊆ cover r t := by
  classical
  intro b hb
  simp only [cover, Finset.mem_union, Finset.mem_biUnion] at hb ⊢
  rcases hb with hb | ⟨a, ha, hab⟩
  · exact Or.inl (hst hb)
  · exact Or.inr ⟨a, hst ha, hab⟩

theorem omission [DecidableEq V] {r : V → V → Prop}
    (hr : IsOriented r) (ho : Obstruct r) (hm : ArcMin r)
    {z : V → ℚ} (hz : ∀ i, 0 ≤ z i) (hg : ∀ i, 0 ≤ gap r z i)
    {v u : V} (harc : r v u) :
    gap r z v + (cover r (firstNeighbors r v) \
      cover r ((firstNeighbors r v).erase u)).sum z ≤ 2 * z u := by
  let F := firstNeighbors r v
  have hu : u ∈ F := memF.mpr harc
  have he : F.erase u ≠ F := by
    intro he
    have h' : u ∈ F.erase u := he.symm ▸ hu
    simpa using h'
  have hc := cone_cut hr ho hm hz hg (v := v) (Finset.erase_subset u F) he
  have hs : (F.erase u).sum z + z u = F.sum z := Finset.sum_erase_add F z hu
  have hd : (cover r F \ cover r (F.erase u)).sum z + (cover r (F.erase u)).sum z =
      (cover r F).sum z := Finset.sum_sdiff (cover_mono r (Finset.erase_subset u F))
  have hf : gap r z v = 2 * F.sum z - (cover r F).sum z := full_gap hr z v
  change gap r z v + (cover r F \ cover r (F.erase u)).sum z ≤ 2 * z u
  linarith

noncomputable def mat (r : V → V → Prop) : Matrix V V ℚ := by
  classical
  exact fun i j => (if j ∈ firstNeighbors r i then 1 else 0) -
    (if j ∈ secondNeighbors r i then 1 else 0)

theorem mat_gap (r : V → V → Prop) (z : V → ℚ) (v : V) :
    (mat r).mulVec z v = gap r z v := by
  classical
  have hf (s : Finset V) : Finset.univ.filter (fun j => j ∈ s) = s := by ext; simp
  simp only [Matrix.mulVec, dotProduct, mat, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, ← Finset.sum_filter, hf, gap]

def rev (r : V → V → Prop) (i j : V) : Prop := r j i

theorem rev_mat (r : V → V → Prop) : mat (rev r) = (mat r).transpose := by
  classical
  ext a b
  have hs : b ∈ secondNeighbors (rev r) a ↔ a ∈ secondNeighbors r b := by
    rw [memS, memS]
    constructor <;> rintro ⟨hne, hn, c, h₁, h₂⟩ <;> exact ⟨hne.symm, hn, c, h₂, h₁⟩
  simp only [mat, Matrix.transpose_apply, memF, rev, hs]

theorem rev_arcMin {r : V → V → Prop} (hm : ArcMin r) : ArcMin (rev r) := by
  have hc : (edges (rev r)).card = (edges r).card := by
    apply Finset.card_bij (fun p _ => p.swap)
    · exact fun _ hp => memE.mpr (memE.mp hp)
    · exact fun _ _ _ _ he => congrArg Prod.swap he
    · exact fun p hp => ⟨p.swap, memE.mpr (memE.mp hp), rfl⟩
  intro s hs hlt
  exact hm s hs (hlt.trans_eq hc)

theorem right_obstruct [DecidableEq V] {r : V → V → Prop} {B : Matrix V V ℚ}
    (hB : ∀ i j, 0 ≤ B i j) (hMB : mat r * B = 1) : Obstruct r := by
  classical
  let e : V → ℚ := fun _ => 1
  let f : V → ℚ := fun i => |gap r e i| + 1
  have hf (i : V) : 0 ≤ f i := by dsimp [f]; positivity
  have he : (mat r).mulVec (B.mulVec f) = f := by
    rw [Matrix.mulVec_mulVec, hMB, Matrix.one_mulVec]
  refine ⟨B.mulVec f + e, fun i => ?_, fun i => ?_⟩
  · have hn : 0 ≤ B.mulVec f i :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hB i j) (hf j)
    change 0 < B.mulVec f i + 1
    linarith
  · rw [← mat_gap, Matrix.mulVec_add, he]
    change 0 < |gap r e i| + 1 + (mat r).mulVec e i
    rw [mat_gap]
    linarith [neg_abs_le (gap r e i)]

theorem column_gap [DecidableEq V] {r : V → V → Prop} {B : Matrix V V ℚ}
    (hMB : mat r * B = 1) (v j : V) :
    gap r (fun i => B i j) v = if v = j then 1 else 0 := by
  rw [← mat_gap]
  change (mat r * B) v j = _
  rw [hMB, Matrix.one_apply]

def Cuts (r : V → V → Prop) (B : Matrix V V ℚ) : Prop :=
  ∀ (v j : V) (U : Finset V), U ⊆ firstNeighbors r v → U ≠ firstNeighbors r v →
    2 * U.sum (fun i => B i j) ≤ (cover r U).sum (fun i => B i j)

theorem column_cuts [DecidableEq V] {r : V → V → Prop} (hr : IsOriented r) (hm : ArcMin r)
    {B : Matrix V V ℚ} (hB : ∀ i j, 0 ≤ B i j) (hMB : mat r * B = 1) : Cuts r B := by
  intro v j U hu hn
  apply cone_cut hr (right_obstruct hB hMB) hm (fun i => hB i j) _ hu hn
  intro i
  rw [column_gap hMB]
  split <;> norm_num

theorem two_sided_cuts [DecidableEq V] {r : V → V → Prop} (hr : IsOriented r) (hm : ArcMin r)
    {B : Matrix V V ℚ} (hB : ∀ i j, 0 ≤ B i j)
    (hMB : mat r * B = 1) (hBM : B * mat r = 1) :
    Cuts r B ∧ Cuts (rev r) B.transpose := by
  refine ⟨column_cuts hr hm hB hMB, column_cuts ?_ (rev_arcMin hm) (fun i j => hB j i) ?_⟩
  · exact ⟨hr.loopless, fun {_ _} hij => hr.asymmetric hij⟩
  · rw [rev_mat, ← Matrix.transpose_mul, hBM, Matrix.transpose_one]

theorem arc_half [DecidableEq V] {r : V → V → Prop} (hr : IsOriented r) (hm : ArcMin r)
    {B : Matrix V V ℚ} (hB : ∀ i j, 0 ≤ B i j) (hMB : mat r * B = 1)
    {v u : V} (hvu : r v u) : (1 : ℚ) / 2 ≤ B u v := by
  have hg (i : V) : 0 ≤ gap r (fun a => B a v) i := by
    rw [column_gap hMB]
    split <;> norm_num
  have h := omission hr (right_obstruct hB hMB) hm (fun a => hB a v) hg hvu
  rw [column_gap hMB, if_pos rfl] at h
  have hn (s : Finset V) : 0 ≤ s.sum (fun a => B a v) :=
    Finset.sum_nonneg fun a _ => hB a v
  linarith [hn (cover r (firstNeighbors r v) \ cover r ((firstNeighbors r v).erase u))]

end InversePruning



end Problem
