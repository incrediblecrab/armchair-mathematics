import Mathlib

open scoped Classical

namespace Problem

noncomputable def flip {I : Type} (x : I → Bool) (B : Finset I) : I → Bool :=
  fun i => if i ∈ B then !(x i) else x i

noncomputable def sensitivityAt {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  (Finset.univ.filter fun i => f (flip x {i}) ≠ f x).card

noncomputable def sensitivity {I : Type} [Fintype I] (f : (I → Bool) → Bool) : ℕ :=
  Finset.univ.sup (sensitivityAt f)

noncomputable def blockSensitivityAt {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  Finset.univ.sup fun blocks : Finset (Finset I) =>
    if (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
        (∀ B ∈ blocks, B.Nonempty ∧ f (flip x B) ≠ f x)
    then blocks.card else 0

noncomputable def blockSensitivity {I : Type} [Fintype I] (f : (I → Bool) → Bool) : ℕ :=
  Finset.univ.sup (blockSensitivityAt f)

def P : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ f : (Fin n → Bool) → Bool,
    (blockSensitivity f : ℝ) ≤ C * (sensitivity f : ℝ) ^ 2


-- from e01/library/l00
open scoped Classical

namespace Problem.CubeSAT

theorem flip_erase {I : Type} (x : I → Bool) (B : Finset I) {i : I}
    (hi : i ∈ B) : flip (flip x B) {i} = flip x (B.erase i) := by
  classical
  funext j
  by_cases h : j = i
  · subst j
    simp [flip, hi]
  · simp [flip, h]

theorem minimal_block_size {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) (B : Finset I)
    (hb : f (flip x B) ≠ f x)
    (hm : ∀ A ⊂ B, f (flip x A) = f x) : B.card ≤ sensitivity f := by
  classical
  calc
    B.card ≤ sensitivityAt f (flip x B) := by
      unfold sensitivityAt
      apply Finset.card_le_card
      intro i hi
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [flip_erase x B hi, hm _ (Finset.erase_ssubset hi)]
      exact Ne.symm hb
    _ ≤ sensitivity f :=
      Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ _)

end Problem.CubeSAT

-- from e01/library/l01
namespace Problem.CubeSAT

def edgeMask {w : Nat} (t : BitVec w) (h : Nat) : BitVec w :=
  let lo := BitVec.ofNat w ((2^w - 1) / (2^h + 1))
  t ^^^ (((t &&& lo) <<< h) ||| ((t >>> h) &&& lo))

def noThird {w : Nat} (one two : BitVec w) : List (BitVec w) → Prop
  | [] => True
  | e :: es => (two &&& e) = 0 ∧ noThird (one ||| e) (two ||| (one &&& e)) es

def admissible {w : Nat} (t : BitVec w) (strides : List Nat) : Prop :=
  noThird 0 0 (strides.map (edgeMask t))

theorem sat_three : ∃ t : BitVec 64,
    t.getLsbD 0 = false ∧ t.getLsbD 3 = true ∧
    t.getLsbD 12 = true ∧ t.getLsbD 48 = true ∧
    admissible t [1,2,4,8,16,32] := by
  refine ⟨0x11dd11ddbb88bb88, ?_⟩
  simp only [admissible, List.map, noThird, edgeMask]
  decide

end Problem.CubeSAT

-- from e03/library/l00
namespace Problem.SaturatedBase

open scoped BigOperators

noncomputable def countOn {I : Type} (D : Finset I) (r : Finset I → Prop) : ℕ := by
  classical
  exact (D.powerset.filter r).card

theorem sheet_budget {I J : Type} (D : Finset I) (E : Finset J)
    (p q : J → Finset I → Prop)
    (mass : ∀ k ∈ E, 2^D.card ≤ 2 * (countOn D (p k) + countOn D (q k)))
    (budget : ∀ A ⊆ D,
      (E.filter fun k => p k A).card + (E.filter fun k => q k A).card ≤ 10) :
    E.card ≤ 20 := by
  classical
  have exchange (r : J → Finset I → Prop) :
      (∑ k ∈ E, countOn D (r k)) =
        ∑ A ∈ D.powerset, (E.filter fun k => r k A).card := by
    simp only [countOn, Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  have lb := Finset.sum_le_sum mass
  rw [← Finset.mul_sum, Finset.sum_add_distrib, exchange p, exchange q,
    ← Finset.sum_add_distrib] at lb
  have ub := Finset.sum_le_sum (s := D.powerset)
    (fun A hA => budget A (Finset.mem_powerset.mp hA))
  simp only [Finset.sum_const, smul_eq_mul, Finset.card_powerset] at lb ub
  by_contra! h
  have bad := Nat.mul_lt_mul_of_pos_right h (show 0 < 2 ^ D.card by positivity)
  omega

end Problem.SaturatedBase

namespace WeightedAmp

noncomputable def compose {I J : Type} (g : (I → Bool) → Bool)
    (f : (J → Bool) → Bool) (x : I × J → Bool) : Bool :=
  g (fun i => f (fun j => x (i,j)))

noncomputable def dirs {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) : Finset I := by
  classical
  exact Finset.univ.filter fun i => f (flip x {i}) ≠ f x

theorem mem_dirs {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) (i : I) : i ∈ dirs f x ↔ f (flip x {i}) ≠ f x := by
  classical
  simp [dirs]

theorem local_comp {I J : Type} [Fintype I] [Fintype J] (g : (I → Bool) → Bool)
    (f : (J → Bool) → Bool) (w : Bool → ℝ) (A L : ℝ) (hA : 0 ≤ A)
    (hg : ∀ y, ∑ i ∈ dirs g y, w (y i) ≤ L * w (g y))
    (hf : ∀ z, (sensitivityAt f z : ℝ) ≤ A * w (f z))
    (x : I × J → Bool) :
    (sensitivityAt (compose g f) x : ℝ) ≤ A * L * w (compose g f x) := by
  classical
  let row (i : I) := fun j : J => x (i,j)
  let y (i : I) := f (row i)
  let basket (i : I) := (dirs f (row i)).image (fun j => (i,j))
  have sub : dirs (compose g f) x ⊆ (dirs g y).biUnion basket := by
    rintro ⟨i,j⟩ h
    have e (k : I) : (fun t => flip x {(i,j)} (k,t)) =
        if k = i then flip (row k) {j} else row k := by
      funext t
      by_cases hk : k = i <;> simp [flip, row, hk]
    have sensitive := (mem_dirs _ _ _).mp h
    change g (fun k => f (fun t => flip x {(i,j)} (k,t))) ≠ g y at sensitive
    simp_rw [e] at sensitive
    have inner : f (flip (row i) {j}) ≠ y i := by
      intro hn
      apply sensitive
      congr 1
      funext k
      by_cases hk : k = i <;> simp [hk, hn, y]
    have toggled : f (flip (row i) {j}) = !(y i) := by
      cases h₁ : f (flip (row i) {j}) <;> cases h₂ : y i <;> simp_all
    have outer : i ∈ dirs g y := by
      rw [mem_dirs]
      convert sensitive using 2
      funext k
      by_cases hk : k = i <;> simp [flip, hk, toggled, y]
    exact Finset.mem_biUnion.mpr
      ⟨i,outer,Finset.mem_image.mpr ⟨j,(mem_dirs _ _ _).mpr inner,rfl⟩⟩
  have count : sensitivityAt (compose g f) x ≤ ∑ i ∈ dirs g y, sensitivityAt f (row i) := by
    change (dirs (compose g f) x).card ≤ _
    calc
      _ ≤ _ := Finset.card_le_card sub
      _ ≤ _ := Finset.card_biUnion_le
      _ ≤ _ := Finset.sum_le_sum (fun i _ => (Finset.card_image_le : (basket i).card ≤ _))
  calc
    _ ≤ ∑ i ∈ dirs g y, (sensitivityAt f (row i) : ℝ) := by exact_mod_cast count
    _ ≤ ∑ i ∈ dirs g y, A * w (y i) := Finset.sum_le_sum fun i _ => hf (row i)
    _ = A * ∑ i ∈ dirs g y, w (y i) := (Finset.mul_sum ..).symm
    _ ≤ A * (L * w (g y)) := mul_le_mul_of_nonneg_left (hg y) hA
    _ = _ := (mul_assoc ..).symm

structure ZeroPack {I : Type} (f : (I → Bool) → Bool) (T : Type) where
  B : T → Finset I
  base : f (fun _ => false) = false
  edge : ∀ t, f (flip (fun _ => false) (B t)) = true
  apart : ∀ s t, s ≠ t → Disjoint (B s) (B t)

namespace ZeroPack

variable {I J S T : Type} {g : (I → Bool) → Bool} {f : (J → Bool) → Bool}

theorem nonempty (p : ZeroPack g S) (s : S) : (p.B s).Nonempty := by
  classical
  by_contra! h
  have he := p.edge s
  rw [h] at he
  have hz : flip (fun _ : I => false) ∅ = fun _ => false := by
    funext j
    simp [flip]
  rw [hz, p.base] at he
  contradiction

noncomputable def prod (p : ZeroPack g S) (q : ZeroPack f T) :
    ZeroPack (compose g f) (S × T) where
  B := fun st => p.B st.1 ×ˢ q.B st.2
  base := by simp [compose, q.base, p.base]
  edge := by
    rintro ⟨s,t⟩
    change g (fun i => f (fun j => flip (fun _ => false) (p.B s ×ˢ q.B t) (i,j))) = true
    rw [← p.edge s]
    apply congrArg g
    funext i
    by_cases h : i ∈ p.B s
    · have hrow : (fun j => flip (fun _ => false) (p.B s ×ˢ q.B t) (i,j)) =
          flip (fun _ => false) (q.B t) := by
        funext j
        simp [flip, h]
      rw [hrow, q.edge]
      simp [flip, h]
    · have hrow : (fun j => flip (fun _ => false) (p.B s ×ˢ q.B t) (i,j)) =
          fun _ => false := by
        funext j
        simp [flip, h]
      rw [hrow, q.base]
      simp [flip, h]
  apart := by
    rintro ⟨a,b⟩ ⟨c,d⟩ hn
    apply Finset.disjoint_left.mpr
    rintro ⟨i,j⟩ h₁ h₂
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp h₁
    obtain ⟨hc,hd⟩ := Finset.mem_product.mp h₂
    by_cases h : a = c
    · exact Finset.disjoint_left.mp (q.apart b d (fun e => hn (Prod.ext h e))) hb hd
    · exact Finset.disjoint_left.mp (p.apart a c h) ha hc

theorem lower [Fintype I] [Fintype S] (p : ZeroPack g S) :
    Fintype.card S ≤ blockSensitivity g := by
  classical
  let bs := Finset.univ.image p.B
  have mem (A : Finset I) : A ∈ bs ↔ ∃ t, p.B t = A := by simp [bs]
  have inj : Function.Injective p.B := by
    intro s t e
    by_contra hn
    obtain ⟨a,hs⟩ := p.nonempty s
    exact Finset.disjoint_left.mp (p.apart s t hn) hs (e ▸ hs)
  have hc : bs.card = Fintype.card S := by simp [bs, Finset.card_image_of_injective _ inj]
  have dis : ∀ A ∈ bs, ∀ B ∈ bs, A ≠ B → Disjoint A B := by
    intro A hA B hB hn
    obtain ⟨s,rfl⟩ := (mem A).mp hA
    obtain ⟨t,rfl⟩ := (mem B).mp hB
    exact p.apart s t (fun h => hn (congrArg _ h))
  have sens : ∀ B ∈ bs, B.Nonempty ∧ g (flip (fun _ => false) B) ≠ g (fun _ => false) := by
    intro B hB
    obtain ⟨t,rfl⟩ := (mem B).mp hB
    simp [p.nonempty, p.edge, p.base]
  let score (blocks : Finset (Finset I)) : ℕ :=
    if (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
        (∀ B ∈ blocks, B.Nonempty ∧ g (flip (fun _ => false) B) ≠ g (fun _ => false))
    then blocks.card else 0
  calc
    _ = bs.card := hc.symm
    _ = score bs := by unfold score; rw [if_pos ⟨dis,sens⟩]
    _ ≤ blockSensitivityAt g (fun _ => false) :=
      Finset.le_sup (f := score) (Finset.mem_univ bs)
    _ ≤ _ := Finset.le_sup (f := blockSensitivityAt g) (Finset.mem_univ _)

noncomputable def transport (p : ZeroPack g S) (e : I ≃ J) :
    ZeroPack (fun y : J → Bool => g (y ∘ e)) S where
  B := fun t => (p.B t).map e.toEmbedding
  base := p.base
  edge := by
    intro t
    rw [← p.edge t]
    apply congrArg g
    funext i
    simp [flip]
  apart := by
    intro s t hn
    apply Finset.disjoint_left.mpr
    intro j h₁ h₂
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp h₁
    obtain ⟨b,hb,eq⟩ := Finset.mem_map.mp h₂
    exact Finset.disjoint_left.mp (p.apart s t hn) ha (e.injective eq ▸ hb)

def reindex (p : ZeroPack g S) (e : T ≃ S) : ZeroPack g T where
  B := p.B ∘ e
  base := p.base
  edge := fun t => p.edge (e t)
  apart := fun _ _ hn => p.apart _ _ (fun h => hn (e.injective h))

end ZeroPack

theorem transport_local {I J : Type} [Fintype I] [Fintype J] (e : I ≃ J)
    (g : (I → Bool) → Bool) (y : J → Bool) :
    sensitivityAt (fun z : J → Bool => g (z ∘ e)) y = sensitivityAt g (y ∘ e) := by
  classical
  let ds := Finset.univ.filter fun i => g (flip (y ∘ e) {i}) ≠ g (y ∘ e)
  have eq (i : I) : flip y {e i} ∘ e = flip (y ∘ e) {i} := by
    funext k
    simp [flip]
  have sites : (Finset.univ.filter fun j => g (flip y {j} ∘ e) ≠ g (y ∘ e)) =
      ds.map e.toEmbedding := by
    ext j
    obtain ⟨i,rfl⟩ := e.surjective j
    simp [ds, eq]
  unfold sensitivityAt
  rw [sites, Finset.card_map]

theorem levels {n m : ℕ} (g : (Fin n → Bool) → Bool) (p : ZeroPack g (Fin m))
    (w : Bool → ℝ) (A L : ℝ) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (unit : ∀ b, 1 ≤ A * w b)
    (hg : ∀ y, ∑ i ∈ dirs g y, w (y i) ≤ L * w (g y)) (k : ℕ) :
    ∃ (d : ℕ) (f : (Fin d → Bool) → Bool), Nonempty (ZeroPack f (Fin (m^k))) ∧
      ∀ z, (sensitivityAt f z : ℝ) ≤ A * L^k * w (f z) := by
  classical
  induction k with
  | zero =>
    let f (z : Fin 1 → Bool) := z 0
    have pack : ZeroPack f (Fin (m^0)) := {
      B := fun _ => {0}
      base := rfl
      edge := by intro t; simp [f, flip]
      apart := by
        intro a b hn
        have ha := a.isLt
        have hb := b.isLt
        rw [pow_zero] at ha hb
        exact (hn (Fin.ext (by omega))).elim }
    refine ⟨1, f, ⟨pack⟩, fun z => ?_⟩
    have le : sensitivityAt f z ≤ 1 := by
      unfold sensitivityAt
      simpa using Finset.card_filter_le (s := (Finset.univ : Finset (Fin 1)))
        (p := fun i => f (flip z {i}) ≠ f z)
    simpa using le_trans (by exact_mod_cast le : (sensitivityAt f z : ℝ) ≤ 1) (unit (f z))
  | succ k ih =>
    obtain ⟨d,f,⟨q⟩,hf⟩ := ih
    let e : (Fin n × Fin d) ≃ Fin (n*d) := finProdFinEquiv
    have pack := ((p.prod q).transport e).reindex
      (finProdFinEquiv.symm : Fin (m * m^k) ≃ Fin m × Fin (m^k))
    refine ⟨n*d, fun y => compose g f (y ∘ e), ?_, fun y => ?_⟩
    · rw [pow_succ']
      exact ⟨pack⟩
    · rw [transport_local e (compose g f)]
      simpa only [pow_succ, mul_assoc] using
        local_comp g f w (A*L^k) L (mul_nonneg hA (pow_nonneg hL k)) hg hf (y ∘ e)

theorem weighted_seed_notP {n m : ℕ} (g : (Fin n → Bool) → Bool) (p : ZeroPack g (Fin m))
    (w : Bool → ℝ) (hw : ∀ b, 0 < w b) {L : ℝ} (hL : 0 < L)
    (gap : L^2 < (m : ℝ)) (hg : ∀ y, ∑ i ∈ dirs g y, w (y i) ≤ L * w (g y)) : ¬ P := by
  classical
  rintro ⟨C,hC⟩
  let a := min (w false) (w true)
  let b := max (w false) (w true)
  have ha : 0 < a := lt_min (hw _) (hw _)
  have amin (t : Bool) : a ≤ w t := by cases t <;> simp [a]
  have bmax (t : Bool) : w t ≤ b := by cases t <;> simp [b]
  have unit (t : Bool) : 1 ≤ (1/a) * w t := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ ha, one_mul]
    exact amin t
  let D := max C 0
  have hD : 0 ≤ D := le_max_right _ _
  have pos : 0 < L^2 := sq_pos_of_pos hL
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (D*((1/a)*b)^2) ((one_lt_div pos).mpr gap)
  rw [div_pow, lt_div_iff₀ (pow_pos pos k)] at hk
  obtain ⟨d,f,⟨q⟩,hf⟩ := levels g p w (1/a) L (by positivity) hL.le unit hg k
  obtain ⟨x, _, hmax⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin d → Bool)) (sensitivityAt f) Finset.univ_nonempty
  have le : sensitivity f ≤ sensitivityAt f x :=
    Finset.sup_le (fun z _ => hmax z (Finset.mem_univ z))
  have ub : (sensitivity f : ℝ) ≤ (1/a)*L^k*b := calc
    _ ≤ (sensitivityAt f x : ℝ) := by exact_mod_cast le
    _ ≤ _ := hf x
    _ ≤ _ := mul_le_mul_of_nonneg_left (bmax _) (by positivity)
  have lower : m^k ≤ blockSensitivity f := by simpa using q.lower
  have bad : (m : ℝ)^k ≤ D*((1/a)*b)^2*(L^2)^k := calc
    _ ≤ (blockSensitivity f : ℝ) := by exact_mod_cast lower
    _ ≤ C*(sensitivity f : ℝ)^2 := hC d f
    _ ≤ D*(sensitivity f : ℝ)^2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    _ ≤ D*((1/a)*L^k*b)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) ub 2) hD
    _ = _ := by rw [← pow_mul, Nat.mul_comm 2 k, pow_mul]; ring
  exact (not_lt_of_ge bad) hk

theorem strict_seed_notP {n m : ℕ} (hm : 0 < m)
    (g : (Fin n → Bool) → Bool) (p : ZeroPack g (Fin m))
    (w : Bool → ℝ) (hw : ∀ b, 0 < w b)
    (hg : ∀ y, ∑ i ∈ dirs g y, w (y i) < Real.sqrt m * w (g y)) : ¬ P := by
  classical
  let K := Real.sqrt (m : ℝ)
  let ratio (y : Fin n → Bool) := (∑ i ∈ dirs g y, w (y i)) / w (g y)
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image Finset.univ ratio Finset.univ_nonempty
  have hK : 0 < K := Real.sqrt_pos.2 (by exact_mod_cast hm)
  have hsmall : ratio x < K := (div_lt_iff₀ (hw _)).2 (hg x)
  let L := max (K/2) (ratio x)
  have hL : 0 < L := lt_of_lt_of_le (half_pos hK) (le_max_left _ _)
  have hLK : L < K := max_lt (half_lt_self hK) hsmall
  have hsq : K^2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
  apply weighted_seed_notP g p w hw hL
  · nlinarith [mul_pos (sub_pos.mpr hLK) (add_pos hK hL)]
  · intro y
    apply (div_le_iff₀ (hw _)).1
    exact (hx y (Finset.mem_univ y)).trans (le_max_right _ _)

end WeightedAmp



end Problem
