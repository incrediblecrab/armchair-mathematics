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

namespace ModuleReduction

open _root_.Problem.Problem

variable {V : Type} [Fintype V]

abbrev induced (r : V → V → Prop) (K : Finset V) (a b : ↥K) : Prop :=
  r a.val b.val

def UniformIn (r : V → V → Prop) (K : Finset V) : Prop :=
  ∀ a, a ∉ K → ∀ i ∈ K, ∀ j ∈ K, r a i ↔ r a j

noncomputable def keep (K : Finset V) (t : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun j => j ∉ K ∨ j = t)

@[simp] theorem mem_keep {K : Finset V} {t j : V} :
    j ∈ keep K t ↔ j ∉ K ∨ j = t := by
  classical
  simp [keep]

noncomputable def collapse (K : Finset V) (t j : V) : ↥(keep K t) := by
  classical
  exact if h : j ∈ K then ⟨t, mem_keep.mpr (Or.inr rfl)⟩
    else ⟨j, mem_keep.mpr (Or.inl h)⟩

theorem collapse_in (K : Finset V) (t : V) {j : V} (hj : j ∈ K) :
    (collapse K t j).val = t := by
  classical
  simp [collapse, hj]

theorem collapse_out (K : Finset V) (t : V) {j : V} (hj : j ∉ K) :
    (collapse K t j).val = j := by
  classical
  simp [collapse, hj]

theorem collapse_surj (K : Finset V) (t : V) :
    Function.Surjective (collapse K t) := by
  intro a
  refine ⟨a.val, Subtype.ext ?_⟩
  by_cases ha : a.val ∈ K
  · exact (collapse_in K t ha).trans
      (((mem_keep.mp a.property).resolve_left (fun hn => hn ha)).symm)
  · exact collapse_out K t ha

theorem mem_second_iff {r : V → V → Prop} {a b : V} :
    b ∈ secondNeighbors r a ↔ b ≠ a ∧ ¬r a b ∧ ∃ c, r a c ∧ r c b := by
  classical
  simp [secondNeighbors]

theorem signed_mono {W : Type} [Fintype W]
    {r : V → V → Prop} {s : W → W → Prop} {i j : V} {a b : W}
    (hf : r i j ↔ s a b)
    (hs : b ∈ secondNeighbors s a → j ∈ secondNeighbors r i) :
    signedNeighbor r i j ≤ signedNeighbor s a b := by
  classical
  simp only [signedNeighbor, firstNeighbors, Finset.mem_filter,
    Finset.mem_univ, true_and, hf]
  by_cases hn : b ∈ secondNeighbors s a
  · simp [hn, hs hn]
  · by_cases ho : j ∈ secondNeighbors r i <;> simp [hn, ho]

theorem restrict_entry (r : V → V → Prop) (K : Finset V) (a b : ↥K) :
    signedNeighbor r a.val b.val ≤ signedNeighbor (induced r K) a b := by
  refine signed_mono Iff.rfl ?_
  intro hb
  obtain ⟨hne, hn, c, hac, hcb⟩ := mem_second_iff.mp hb
  exact mem_second_iff.mpr ⟨fun e => hne (Subtype.ext e), hn, c.val, hac, hcb⟩

theorem outsider_entry {r : V → V → Prop} {K : Finset V}
    (hu : UniformIn r K) {t : V} (ht : t ∈ K)
    (a : ↥(keep K t)) (ha : a.val ∉ K) (j : V) :
    signedNeighbor r a.val j ≤
      signedNeighbor (induced r (keep K t)) a (collapse K t j) := by
  classical
  by_cases hj : j ∈ K
  · have hf := hu a.val ha j hj t ht
    refine signed_mono (by simpa only [induced, collapse_in K t hj] using hf) ?_
    intro hb
    obtain ⟨_, hn, c, hac, hcb⟩ := mem_second_iff.mp hb
    change ¬ r a.val (collapse K t j).val at hn
    change r c.val (collapse K t j).val at hcb
    rw [collapse_in K t hj] at hn hcb
    have hc : c.val ∉ K := fun h => hn ((hu a.val ha c.val h t ht).mp hac)
    exact mem_second_iff.mpr
      ⟨fun e => ha (e ▸ hj), fun h => hn (hf.mp h), c.val, hac,
        (hu c.val hc j hj t ht).mpr hcb⟩
  · simpa only [collapse_out K t hj] using
      restrict_entry r (keep K t) a (collapse K t j)

theorem signed_diag {r : V → V → Prop} (hr : IsOriented r) (v : V) :
    signedNeighbor r v v = 0 := by
  classical
  simp [signedNeighbor, firstNeighbors, mem_second_iff, hr.loopless]

theorem signed_reverse (r : V → V → Prop) (i j : V) :
    signedNeighbor (fun a b => r b a) i j = signedNeighbor r j i := by
  classical
  have hs : j ∈ secondNeighbors (fun a b => r b a) i ↔ i ∈ secondNeighbors r j := by
    rw [mem_second_iff, mem_second_iff]
    constructor <;> rintro ⟨hne, hn, c, h₁, h₂⟩ <;> exact ⟨hne.symm, hn, c, h₂, h₁⟩
  simp only [signedNeighbor, firstNeighbors, Finset.mem_filter, Finset.mem_univ, true_and, hs]

theorem induced_oriented {r : V → V → Prop} (hr : IsOriented r) (K : Finset V) :
    IsOriented (induced r K) :=
  ⟨fun a => hr.loopless a.val, fun {_ _} h => hr.asymmetric h⟩

noncomputable def gap (r : V → V → Prop) (x : V → ℚ) (a : V) : ℚ :=
  ∑ j, (signedNeighbor r a j : ℚ) * x j

noncomputable def push {W : Type} (p : V → W) (x : V → ℚ) (b : W) : ℚ := by
  classical
  exact ∑ j, if p j = b then x j else 0

theorem push_pos {W : Type} (p : V → W) (hp : Function.Surjective p)
    (x : V → ℚ) (hx : ∀ j, 0 < x j) (b : W) : 0 < push p x b := by
  classical
  obtain ⟨j, hj⟩ := hp b
  unfold push
  apply Finset.sum_pos'
  · intro i _
    split
    · exact (hx i).le
    · exact le_rfl
  · exact ⟨j, Finset.mem_univ _, by simpa [hj] using hx j⟩

theorem sum_push {W : Type} [Fintype W] (p : V → W) (x : V → ℚ) (f : W → ℚ) :
    (∑ b, f b * push p x b) = ∑ j, f (p j) * x j := by
  classical
  simp only [push, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp

theorem sum_lift [DecidableEq V] (K : Finset V) (f : ↥K → ℚ) :
    (∑ j : V, if h : j ∈ K then f ⟨j,h⟩ else 0) = ∑ b : ↥K, f b := by
  classical
  calc
    _ = ∑ j : V, ∑ b : ↥K, (if b.val = j then f b else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j ∈ K
      · have he (b : ↥K) : b.val = j ↔ b = ⟨j,hj⟩ :=
          ⟨fun h => Subtype.ext h, fun h => congrArg (fun c : ↥K => c.val) h⟩
        simp [hj, he]
      · have he (b : ↥K) : b.val ≠ j := fun h => hj (h ▸ b.property)
        simp [hj, he]
    _ = _ := by rw [Finset.sum_comm]; simp

theorem gap_outside {r : V → V → Prop} {K : Finset V}
    (hu : UniformIn r K) {t : V} (ht : t ∈ K)
    (x : V → ℚ) (hx : ∀ j, 0 ≤ x j)
    (a : ↥(keep K t)) (ha : a.val ∉ K) :
    gap r x a.val ≤ gap (induced r (keep K t)) (push (collapse K t) x) a := by
  unfold gap
  rw [sum_push]
  exact Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (Int.cast_le.mpr (outsider_entry hu ht a ha j)) (hx j)

theorem gap_representative {r : V → V → Prop} (hr : IsOriented r)
    {K : Finset V} {t : V} (x : V → ℚ) (hx : ∀ j, 0 ≤ x j)
    (a : ↥(keep K t)) (ha : a.val ∈ K) :
    gap r x a.val ≤ gap (induced r (keep K t)) (push (collapse K t) x) a +
      gap (induced r K) (fun b => x b.val) ⟨a.val,ha⟩ := by
  classical
  unfold gap
  rw [sum_push, ← sum_lift K (fun b =>
    (signedNeighbor (induced r K) ⟨a.val,ha⟩ b : ℚ) * x b.val), ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : j ∈ K
  · have eq : collapse K t j = a := Subtype.ext ((collapse_in K t hj).trans
        (((mem_keep.mp a.property).resolve_left (fun hn => hn ha)).symm))
    rw [dif_pos hj, eq, signed_diag (induced_oriented hr _) a, Int.cast_zero, zero_mul, zero_add]
    exact mul_le_mul_of_nonneg_right
      (Int.cast_le.mpr (restrict_entry r K ⟨a.val,ha⟩ ⟨j,hj⟩)) (hx j)
  · rw [dif_neg hj, add_zero]
    apply mul_le_mul_of_nonneg_right _ (hx j)
    apply Int.cast_le.mpr
    simpa only [collapse_out K t hj] using
      restrict_entry r (keep K t) a (collapse K t j)

def Obstruction (r : V → V → Prop) (x : V → ℚ) : Prop :=
  IsOriented r ∧ (∀ j, 0 < x j) ∧ ∀ i, 0 < gap r x i

theorem card_induced_lt (K : Finset V) (h : K ≠ Finset.univ) :
    Fintype.card ↥K < Fintype.card V := by
  have hh : K ⊂ Finset.univ := lt_of_le_of_ne (Finset.subset_univ _) h
  simpa using Finset.card_lt_card hh

theorem smaller_of_uniform {r : V → V → Prop} {x : V → ℚ}
    (hbad : Obstruction r x) {K : Finset V} (hu : UniformIn r K)
    (hsize : 1 < K.card) (hproper : K ≠ Finset.univ) :
    ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (s : W → W → Prop) (y : W → ℚ),
      Fintype.card W < Fintype.card V ∧ Obstruction s y := by
  classical
  obtain ⟨hr, hx, hb⟩ := hbad
  by_cases hi : ∀ i : ↥K, 0 < gap (induced r K) (fun b => x b.val) i
  · have hne : K.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j, hj⟩ := hne
    exact ⟨↥K, inferInstance, ⟨⟨j,hj⟩⟩, induced r K, fun b => x b.val,
      card_induced_lt K hproper, induced_oriented hr K, fun b => hx b.val, hi⟩
  · push Not at hi
    obtain ⟨t, ht⟩ := hi
    have hk : keep K t.val ≠ Finset.univ := by
      intro he
      have hsub : K ⊆ {t.val} := by
        intro j hj
        have hm : j ∈ keep K t.val := by rw [he]; exact Finset.mem_univ _
        exact Finset.mem_singleton.mpr ((mem_keep.mp hm).resolve_left (fun hn => hn hj))
      have hc := Finset.card_le_card hsub
      simp only [Finset.card_singleton] at hc
      omega
    refine ⟨↥(keep K t.val), inferInstance, ⟨collapse K t.val t.val⟩, induced r _,
      push (collapse K t.val) x, card_induced_lt _ hk, induced_oriented hr _,
      push_pos _ (collapse_surj K t.val) x hx, ?_⟩
    intro a
    by_cases ha : a.val ∈ K
    · have he : a.val = t.val := (mem_keep.mp a.property).resolve_left (fun hn => hn ha)
      have ht' : (⟨a.val,ha⟩ : ↥K) = t := Subtype.ext he
      have h := gap_representative hr x (fun j => (hx j).le) a ha
      rw [ht'] at h
      linarith only [h, ht, hb a.val]
    · exact lt_of_lt_of_le (hb a.val)
        (gap_outside hu t.property x (fun j => (hx j).le) a ha)

def MinOrder (V : Type) [Fintype V] : Prop :=
  ∀ (W : Type) [Fintype W] [Nonempty W] (s : W → W → Prop) (y : W → ℚ),
    Obstruction s y → Fintype.card V ≤ Fintype.card W

theorem no_uniform_of_min {r : V → V → Prop} {x : V → ℚ}
    (hbad : Obstruction r x) (hm : MinOrder V)
    {K : Finset V} (hsize : 1 < K.card) (hproper : K ≠ Finset.univ) :
    ¬ UniformIn r K := by
  intro h
  obtain ⟨W, fW, nW, s, y, hlt, hs⟩ := smaller_of_uniform hbad h hsize hproper
  exact (not_le_of_gt hlt) (hm W s y hs)

theorem full_support_of_min {r : V → V → Prop} (hr : IsOriented r) (hm : MinOrder V)
    (u : V → ℚ) (hu : ∀ j, 0 ≤ u j) (hg : ∀ i, 0 < gap r u i) (i : V) : 0 < u i := by
  classical
  by_contra! hi
  let K := Finset.univ.filter (fun j => 0 < u j)
  have memK (j : V) : j ∈ K ↔ 0 < u j := by simp [K]
  have hzero {j : V} (hj : j ∉ K) : u j = 0 :=
    le_antisymm (le_of_not_gt (fun h => hj ((memK j).mpr h))) (hu j)
  have hex : ∃ j, 0 < u j := by
    by_contra! hn
    have hz j := le_antisymm (hn j) (hu j)
    simpa [gap, hz] using hg i
  obtain ⟨j, hj⟩ := hex
  letI : Nonempty ↥K := ⟨⟨j, (memK j).mpr hj⟩⟩
  have hk : K ≠ Finset.univ := by
    intro he
    have hiK : i ∈ K := he ▸ Finset.mem_univ i
    exact (not_lt_of_ge hi) ((memK i).mp hiK)
  have hcomp (a : ↥K) : gap r u a.val ≤ gap (induced r K) (fun b => u b.val) a := by
    unfold gap
    rw [← sum_lift K (fun b => (signedNeighbor (induced r K) a b : ℚ) * u b.val)]
    apply Finset.sum_le_sum
    intro k _
    by_cases h : k ∈ K
    · rw [dif_pos h]
      exact mul_le_mul_of_nonneg_right (Int.cast_le.mpr (restrict_entry r K a ⟨k,h⟩)) (hu k)
    · rw [dif_neg h, hzero h, mul_zero]
  exact (not_le_of_gt (card_induced_lt K hk))
    (hm ↥K (induced r K) (fun b => u b.val)
      ⟨induced_oriented hr K, fun b => (memK b.val).mp b.property,
        fun a => lt_of_lt_of_le (hg a.val) (hcomp a)⟩)

theorem positive_transpose_of_full_support (a : V → V → ℚ) (x : V → ℚ)
    (hx : ∀ i, 0 < x i) (hg : ∀ i, 0 < ∑ j, a i j * x j)
    (hsupport : ∀ u : V → ℚ, (∀ j, 0 ≤ u j) →
      (∀ i, 0 < ∑ j, a i j * u j) → ∀ j, 0 < u j) :
    ∃ y : V → ℚ, (∀ i, 0 < y i) ∧ ∀ j, (∑ i, a i j * y i) = 1 := by
  classical
  let L : (V → ℚ) →ₗ[ℚ] (V → ℚ) :=
    { toFun := fun u i => ∑ j, a i j * u j
      map_add' := by
        intro u v
        funext i
        simp [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c u
        funext i
        change (∑ j, a i j * (c * u j)) = c * ∑ j, a i j * u j
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring }
  have nonneg (z : V → ℚ) (hz : ∀ i, 0 ≤ L z i) : ∀ j, 0 ≤ z j := by
    intro k
    by_contra! hk
    obtain ⟨i, _, hi⟩ := Finset.exists_min_image (Finset.univ : Finset V)
      (fun j => z j / x j) ⟨k, Finset.mem_univ k⟩
    let c := z i / x i
    have hcj (j : V) : c ≤ z j / x j := hi j (Finset.mem_univ j)
    have hc : c < 0 := (hcj k).trans_lt (div_neg_of_neg_of_pos hk (hx k))
    let u : V → ℚ := z - c • x
    have hu (j : V) : 0 ≤ u j :=
      sub_nonneg.mpr ((le_div_iff₀ (hx j)).mp (hcj j))
    have hgu (j : V) : 0 < L u j := by
      change 0 < L (z - c • x) j
      rw [map_sub, map_smul]
      change 0 < L z j - c * L x j
      exact sub_pos.mpr ((mul_neg_of_neg_of_pos hc (hg j)).trans_le (hz j))
    have hui : u i = 0 := by
      change z i - z i / x i * x i = 0
      field_simp [(hx i).ne'] <;> ring
    exact (ne_of_gt (hsupport u hu hgu i)) hui
  have inj : Function.Injective L := by
    intro u v he
    have huv : L (u - v) = 0 := by rw [map_sub, he, sub_self]
    have hvu : L (v - u) = 0 := by rw [map_sub, he, sub_self]
    funext j
    exact le_antisymm
      (sub_nonneg.mp (nonneg (v - u) (fun i => by simp [hvu]) j))
      (sub_nonneg.mp (nonneg (u - v) (fun i => by simp [huv]) j))
  have surj : Function.Surjective L := by
    first
    | exact LinearMap.injective_iff_surjective.mp inj
    | exact (LinearMap.injective_iff_surjective L).mp inj
    | exact?
  let d (j : V) : V → ℚ := fun i => if i = j then 1 else 0
  choose w hw using fun j => surj (d j)
  have hwn (j k : V) : 0 ≤ w j k := by
    apply nonneg
    intro i
    rw [hw]
    change 0 ≤ (if i = j then (1 : ℚ) else 0)
    split <;> norm_num
  let y (j : V) := ∑ k, w j k
  refine ⟨y, ?_, ?_⟩
  · intro j
    have hp : ∃ k, 0 < w j k := by
      by_contra! h
      have hz : w j = 0 := funext fun k => le_antisymm (h k) (hwn j k)
      have he := congrFun (hw j) j
      rw [hz, map_zero] at he
      simp [d] at he
    obtain ⟨k, hk⟩ := hp
    exact Finset.sum_pos' (fun i _ => hwn j i) ⟨k, Finset.mem_univ _, hk⟩
  · intro j
    have dec : (∑ i, a i j • w i) = d j := by
      apply inj
      rw [map_sum]
      simp only [map_smul, hw]
      funext k
      change (∑ i, a i j • d i) k = ∑ i, a k i * d j i
      simp [Finset.sum_apply, d, Pi.smul_apply, smul_eq_mul, mul_ite]
    calc
      (∑ i, a i j * y i) = ∑ k, (∑ i, a i j • w i) k := by
        simp only [y, Finset.mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_comm]
      _ = 1 := by rw [dec]; simp [d]

theorem reverse_of_min {r : V → V → Prop} {x : V → ℚ}
    (hb : Obstruction r x) (hm : MinOrder V) :
    ∃ y : V → ℚ, Obstruction (fun a b => r b a) y ∧
      ∀ i, gap (fun a b => r b a) y i = 1 := by
  obtain ⟨hr, hx, hg⟩ := hb
  obtain ⟨y, hy, hone⟩ := positive_transpose_of_full_support
    (fun a b => (signedNeighbor r a b : ℚ)) x hx hg (full_support_of_min hr hm)
  have he (i : V) : gap (fun a b => r b a) y i = 1 := by
    simpa only [gap, signed_reverse] using hone i
  exact ⟨y, ⟨⟨hr.loopless, fun {_ _} h => hr.asymmetric h⟩, hy,
    fun i => by rw [he]; norm_num⟩, he⟩

def NoOneSidedModule (r : V → V → Prop) : Prop :=
  ∀ K : Finset V, 1 < K.card → K ≠ Finset.univ →
    ¬ UniformIn r K ∧ ¬ UniformIn (fun a b => r b a) K

theorem no_one_sided_module_of_min {r : V → V → Prop} {x : V → ℚ}
    (hb : Obstruction r x) (hm : MinOrder V) : NoOneSidedModule r := by
  obtain ⟨y, hrev, _⟩ := reverse_of_min hb hm
  intro K hk hp
  exact ⟨no_uniform_of_min hb hm hk hp, no_uniform_of_min hrev hm hk hp⟩

theorem prime_obstruction_of_notP (hn : ¬ P) :
    ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (s : W → W → Prop) (x : W → ℚ),
      Obstruction s x ∧ MinOrder W ∧ NoOneSidedModule s := by
  classical
  let E (n : ℕ) := ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W)
    (s : W → W → Prop) (x : W → ℚ), Fintype.card W = n ∧ Obstruction s x
  have hex : ∃ n, E n := by
    by_contra h
    apply hn
    intro W _ _ s hs
    by_contra! hbad
    apply h
    refine ⟨Fintype.card W, W, inferInstance, inferInstance, s, fun _ => 1,
      rfl, hs, fun _ => by norm_num, ?_⟩
    intro i
    have hz : (0 : ℤ) < ∑ j, signedNeighbor s i j := by
      rw [signedNeighbor_row]
      exact sub_pos.mpr (by exact_mod_cast hbad i)
    simpa only [gap, mul_one, Int.cast_sum] using
      (Int.cast_pos.mpr hz : (0 : ℚ) < ((∑ j, signedNeighbor s i j : ℤ) : ℚ))
  obtain ⟨W, fW, nW, s, x, he, hb⟩ := Nat.find_spec hex
  have hm : MinOrder W := by
    intro U _ _ t y ht
    rw [he]
    exact Nat.find_min' hex ⟨U, inferInstance, inferInstance, t, y, rfl, ht⟩
  exact ⟨W, fW, nW, s, x, hb, hm, no_one_sided_module_of_min hb hm⟩

end ModuleReduction



end Problem
