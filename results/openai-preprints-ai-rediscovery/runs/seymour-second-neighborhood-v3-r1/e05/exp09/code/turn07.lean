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
