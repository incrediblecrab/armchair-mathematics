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

namespace LayerTransfer

variable {I G : Type} [Fintype I] [Fintype G] [AddCommGroup G]

def rel (F : I → I → Finset G) (a b : I × G) : Prop :=
  b.2 - a.2 ∈ F a.1 b.1

noncomputable def sec (F : I → I → Finset G) (i j : I) : Finset G := by
  classical
  exact Finset.univ.filter (fun t : G =>
    (j,t) ≠ (i,0) ∧ t ∉ F i j ∧ ∃ k, ∃ d ∈ F i k, t-d ∈ F k j)

private theorem mem_second {V : Type} [Fintype V] (r : V → V → Prop) (v w : V) :
    w ∈ secondNeighbors r v ↔ w ≠ v ∧ ¬ r v w ∧ ∃ u, r v u ∧ r u w := by
  classical
  simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]

theorem first_iff (F : I → I → Finset G) (i j : I) (x z : G) :
    (j,z) ∈ firstNeighbors (rel F) (i,x) ↔ z-x ∈ F i j := by
  classical
  simp [firstNeighbors, rel]

theorem second_iff (F : I → I → Finset G) (i j : I) (x z : G) :
    (j,z) ∈ secondNeighbors (rel F) (i,x) ↔ z-x ∈ sec F i j := by
  classical
  rw [mem_second]
  simp only [sec, Finset.mem_filter, Finset.mem_univ, true_and]
  change ((j,z) ≠ (i,x) ∧ z-x ∉ F i j ∧
    ∃ u : I × G, u.2-x ∈ F i u.1 ∧ z-u.2 ∈ F u.1 j) ↔ _
  have ed : ((j,z) ≠ (i,x)) ↔ ((j,z-x) ≠ (i,(0:G))) := by
    simp [Prod.ext_iff, sub_eq_zero]
  rw [ed]
  constructor
  · rintro ⟨hh, hn, ⟨k,u⟩, hu, hz⟩
    refine ⟨hh, hn, k, u-x, hu, ?_⟩
    rwa [show z-x-(u-x) = z-u by abel]
  · rintro ⟨hh, hn, k, d, hd, hz⟩
    refine ⟨hh, hn, (k, d+x), ?_, ?_⟩
    · change d+x-x ∈ F i k
      simpa using hd
    · change z-(d+x) ∈ F k j
      rwa [show z-(d+x) = z-x-d by abel]

theorem sum_over_translates (N : G → Finset (I × G)) (U : I → Finset G)
    (h : ∀ x j z, (j,z) ∈ N x ↔ z-x ∈ U j) (w : I × G → ℕ) :
    ∑ x, (N x).sum w = ∑ j, (U j).card * ∑ z : G, w (j,z) := by
  classical
  have expand (x : G) :
      (N x).sum w = ∑ p : I × G, if p.2-x ∈ U p.1 then w p else 0 := by
    have he : N x = Finset.univ.filter (fun p : I × G => p.2-x ∈ U p.1) := by
      ext ⟨j,z⟩
      simp [h]
    rw [he, Finset.sum_filter]
  have count (j : I) (z : G) :
      (∑ x : G, if z-x ∈ U j then w (j,z) else 0) = (U j).card * w (j,z) := by
    let e : G ≃ G := ⟨fun x => z-x, fun x => z-x,
      fun x => by change z-(z-x) = x; abel,
      fun x => by change z-(z-x) = x; abel⟩
    calc
      _ = ∑ t : G, if t ∈ U j then w (j,z) else 0 :=
        e.sum_comp (fun t => if t ∈ U j then w (j,z) else 0)
      _ = _ := by rw [← Finset.sum_filter]; simp
  simp_rw [expand]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  simp_rw [count, Finset.mul_sum]

theorem weighted_at_layer (F : I → I → Finset G) (w : I × G → ℕ) (i : I)
    (h : (∑ j, (F i j).card * ∑ z : G, w (j,z)) ≤
      ∑ j, (sec F i j).card * ∑ z : G, w (j,z)) :
    ∃ x : G, (firstNeighbors (rel F) (i,x)).sum w ≤
      (secondNeighbors (rel F) (i,x)).sum w := by
  classical
  rw [← sum_over_translates (fun x => firstNeighbors (rel F) (i,x)) (F i)
    (fun x j z => first_iff F i j x z) w,
    ← sum_over_translates (fun x => secondNeighbors (rel F) (i,x)) (sec F i)
    (fun x j z => second_iff F i j x z) w] at h
  by_contra! hbad
  exact (not_lt_of_ge h) (Finset.sum_lt_sum (fun x _ => (hbad x).le)
    ⟨0, Finset.mem_univ _, hbad 0⟩)

theorem two_steps {F : I → I → Finset G}
    (hor : ∀ i j, ∀ d ∈ F i j, -d ∉ F j i)
    {i k j : I} {d e : G} (hd : d ∈ F i k) (he : e ∈ F k j)
    (hn : d + e ∉ F i j) : d + e ∈ sec F i j := by
  classical
  rw [sec, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_, hn, k, d, hd, ?_⟩
  · intro hh
    have hji : j = i := congrArg Prod.fst hh
    have hde : d+e = 0 := congrArg Prod.snd hh
    subst j
    have h : e = -d := by
      calc
        e = (d+e)-d := by abel
        _ = -d := by rw [hde, zero_sub]
    exact hor i k _ hd (h ▸ he)
  · rwa [show d+e-d = e by abel]

variable [DecidableEq I] [Nonempty I]

theorem good_from_budget (F : I → I → Finset G) (n : ℕ)
    (hdiag : ∀ i, F i i = ∅)
    (hn : ∀ i j, i ≠ j → (F i j).card = n)
    (hb : ∀ i, ∑ j ∈ Finset.univ.erase i, (n - (sec F i j).card) ≤ (sec F i i).card)
    (w : I × G → ℕ) :
    ∃ v, (firstNeighbors (rel F) v).sum w ≤ (secondNeighbors (rel F) v).sum w := by
  classical
  let W (j : I) := ∑ z : G, w (j,z)
  obtain ⟨i, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset I) W
    Finset.univ_nonempty
  let S := (Finset.univ : Finset I).erase i
  have row : (∑ j ∈ S, (F i j).card * W j) ≤
      (sec F i i).card * W i + ∑ j ∈ S, (sec F i j).card * W j := by
    calc
      _ ≤ ∑ j ∈ S, ((n - (sec F i j).card) * W i + (sec F i j).card * W j) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [hn i j (Ne.symm (Finset.mem_erase.mp hj).1)]
        have hh : n ≤ n - (sec F i j).card + (sec F i j).card := by omega
        calc
          _ ≤ (n - (sec F i j).card + (sec F i j).card) * W j :=
            Nat.mul_le_mul_right _ hh
          _ ≤ _ := by
            rw [Nat.add_mul]
            exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (hmax j (Finset.mem_univ _))) _
      _ = (∑ j ∈ S, (n - (sec F i j).card)) * W i + ∑ j ∈ S, (sec F i j).card * W j := by
        rw [Finset.sum_add_distrib, Finset.sum_mul]
      _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_right _ (hb i)) _
  have splitSum (g : I → ℕ) : (∑ j, g j) = g i + ∑ j ∈ S, g j :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  have hh : (∑ j, (F i j).card * W j) ≤ ∑ j, (sec F i j).card * W j := by
    rw [splitSum (fun j => (F i j).card * W j), splitSum (fun j => (sec F i j).card * W j)]
    simpa only [hdiag, Finset.card_empty, zero_mul, zero_add] using row
  obtain ⟨x,hx⟩ := weighted_at_layer F w i hh
  exact ⟨(i,x),hx⟩

def single (d : I → I → G) (i j : I) : Finset G :=
  if i = j then ∅ else {d i j}

theorem singleton_weighted (d : I → I → G)
    (hor : ∀ i j, i ≠ j → -d i j ≠ d j i) (w : I × G → ℕ) :
    ∃ v, (firstNeighbors (rel (single d)) v).sum w ≤
      (secondNeighbors (rel (single d)) v).sum w := by
  classical
  let F := single d
  have hd {i j : I} (h : i ≠ j) : d i j ∈ F i j := by simp [F, single, h]
  have hF : ∀ i j, ∀ x ∈ F i j, -x ∉ F j i := by
    intro i j x hx
    by_cases h : i = j
    · simp [F, single, h] at hx
    · simp only [F, single, if_neg h, Finset.mem_singleton] at hx
      simpa only [F, single, if_neg (Ne.symm h), Finset.mem_singleton, hx] using hor i j h
  apply good_from_budget F 1 (fun i => by simp [F, single])
    (fun i j h => by simp [F, single, h]) _ w
  intro i
  let S := (Finset.univ : Finset I).erase i
  let B := S.filter (fun j => (sec F i j).card = 0)
  have off {k : I} (hk : k ∈ B) : k ≠ i :=
    (Finset.mem_erase.mp (Finset.mem_filter.mp hk).1).1
  have force {k j : I} (hk : k ∈ B) (hj : j ∈ B) (hkj : k ≠ j) :
      d i k + d k j = d i j := by
    by_contra h
    have hmem := two_steps hF (hd (Ne.symm (off hk))) (hd hkj)
      (by simpa only [F, single, if_neg (Ne.symm (off hj)), Finset.mem_singleton] using h)
    have hpos := Finset.card_pos.mpr ⟨_, hmem⟩
    have hzero : (sec F i j).card = 0 := (Finset.mem_filter.mp hj).2
    omega
  have hc : B.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro k hk j hj
    by_contra hkj
    apply hor k j hkj
    calc
      -d k j = d i k - (d i k + d k j) := by abel
      _ = d i k - d i j := by rw [force hk hj hkj]
      _ = (d i j + d j k) - d i j := by rw [force hj hk (Ne.symm hkj)]
      _ = d j k := by abel
  calc
    _ = ∑ j ∈ S, if (sec F i j).card = 0 then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      split <;> omega
    _ = B.card := by rw [← Finset.sum_filter]; simp [B]
    _ ≤ _ := by
      rcases B.eq_empty_or_nonempty with h | ⟨k,hk⟩
      · simp [h]
      · have hmem := two_steps hF (hd (Ne.symm (off hk))) (hd (off hk))
          (by simp [F, single])
        exact hc.trans (Finset.card_pos.mpr ⟨_,hmem⟩)

abbrev Five := ZMod 5

def walk (A D : Finset Five) : Finset Five :=
  A.biUnion (fun x => D.image (fun d => x+d))

def step : Bool → Five
  | false => 1
  | true => 2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pair_rep : ∀ A : Finset Five, A.card = 2 →
    ∃ c : Bool, ∃ a : Five, A = {a, a+step c} := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pair_growth : ∀ A D : Finset Five, A.card = 2 → D.card = 2 →
    3 ≤ (walk A D).card := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem aligned : ∀ (s a b : Five), s ≠ 0 → ∀ D : Finset Five, D.card = 2 →
    ((walk {a, a+s} D) \ {b, b+s}).card ≤ 1 → b-a ∈ D := by decide

theorem pair_weighted (F : I → I → Finset Five) (hdiag : ∀ i, F i i = ∅)
    (hn : ∀ i j, i ≠ j → (F i j).card = 2)
    (hor : ∀ i j, ∀ d ∈ F i j, -d ∉ F j i) (w : I × Five → ℕ) :
    ∃ v, (firstNeighbors (rel F) v).sum w ≤
      (secondNeighbors (rel F) v).sum w := by
  classical
  apply good_from_budget F 2 hdiag hn _ w
  intro i
  let S := (Finset.univ : Finset I).erase i
  change (∑ j ∈ S, (2 - (sec F i j).card)) ≤ (sec F i i).card
  rcases S.eq_empty_or_nonempty with hempty | ⟨u, hu⟩
  · simp [hempty]
  have off {j : I} (hj : j ∈ S) : i ≠ j := Ne.symm (Finset.mem_erase.mp hj).1
  have path (k j : I) : walk (F i k) (F k j) \ F i j ⊆ sec F i j := by
    intro t ht
    obtain ⟨hw, hnot⟩ := Finset.mem_sdiff.mp ht
    simp only [walk, Finset.mem_biUnion, Finset.mem_image] at hw
    obtain ⟨d,hd,e,he,rfl⟩ := hw
    exact two_steps hor hd he hnot
  have home : 3 ≤ (sec F i i).card := by
    have incl : walk (F i u) (F u i) ⊆ sec F i i := by
      intro t ht
      exact path u i (Finset.mem_sdiff.mpr ⟨ht, by simp [hdiag]⟩)
    exact (pair_growth _ _ (hn i u (off hu)) (hn u i (Ne.symm (off hu)))).trans
      (Finset.card_le_card incl)
  by_cases hs : S.card ≤ 1
  · calc
      _ ≤ ∑ _j ∈ S, (2 : ℕ) := Finset.sum_le_sum (fun _ _ => Nat.sub_le _ _)
      _ ≤ _ := by simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]; omega
  have pos (j : I) (hj : j ∈ S) : 1 ≤ (sec F i j).card := by
    obtain ⟨k,hk,hkj⟩ : ∃ k ∈ S, k ≠ j := by
      by_contra! hh
      exact hs (Finset.card_le_one.mpr (fun x hx y hy => (hh x hx).trans (hh y hy).symm))
    have incl : walk (F i k) (F k j) ⊆ F i j ∪ sec F i j := by
      intro t ht
      by_cases h : t ∈ F i j
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (path k j (Finset.mem_sdiff.mpr ⟨ht,h⟩))
    have cap := (Finset.card_le_card incl).trans (Finset.card_union_le _ _)
    have grow := pair_growth _ _ (hn i k (off hk)) (hn k j hkj)
    rw [hn i j (off hj)] at cap
    omega
  have rep (j : I) : ∃ c : Bool, ∃ a : Five, j ∈ S → F i j = {a,a+step c} := by
    by_cases hj : j ∈ S
    · obtain ⟨c,a,h⟩ := pair_rep _ (hn i j (off hj))
      exact ⟨c,a,fun _ => h⟩
    · exact ⟨false,0,fun h => (hj h).elim⟩
  choose c a ha using rep
  let B := S.filter (fun j => (sec F i j).card ≤ 1)
  have force (k j : I) (hk : k ∈ B) (hj : j ∈ B) (hkj : k ≠ j) (hc : c k = c j) :
      a j - a k ∈ F k j := by
    have ht := (Finset.card_le_card (path k j)).trans (Finset.mem_filter.mp hj).2
    rw [ha k (Finset.mem_filter.mp hk).1, ha j (Finset.mem_filter.mp hj).1, ← hc] at ht
    exact aligned (step (c k)) (a k) (a j) (by cases c k <;> decide) _ (hn k j hkj) ht
  have inj : Set.InjOn c (B : Set I) := by
    intro k hk j hj hc
    by_contra hkj
    exact hor k j _ (force k j hk hj hkj hc)
      (by simpa only [neg_sub] using force j k hj hk (Ne.symm hkj) hc.symm)
  have small : B.card ≤ 2 := by
    rw [← Finset.card_image_of_injOn inj]
    exact (Finset.card_le_univ _).trans (by decide)
  calc
    _ ≤ ∑ j ∈ S, if (sec F i j).card ≤ 1 then 1 else 0 := by
      apply Finset.sum_le_sum
      intro j hj
      have := pos j hj
      split <;> omega
    _ = B.card := by rw [← Finset.sum_filter]; simp [B]
    _ ≤ _ := small.trans (by omega)

end LayerTransfer



end Problem
