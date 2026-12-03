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


def ampRow {I J : Type} (z : I × J → Bool) (i : I) : J → Bool :=
  fun j => z (i, j)

noncomputable def ampRead {I J : Type} (g : (J → Bool) → Bool)
    (a : I → Bool) (d : Bool) (z : I × J → Bool) : I → Bool :=
  fun i => if g (ampRow z i) = d then a i else !(a i)

theorem ampRow_rect {I J : Type} (z : I × J → Bool)
    (A : Finset I) (B : Finset J) (i : I) :
    ampRow (flip z (A ×ˢ B)) i =
      if i ∈ A then flip (ampRow z i) B else ampRow z i := by
  classical
  funext j
  by_cases hi : i ∈ A <;> simp [ampRow, flip, hi]

theorem ampRead_rect {I J : Type} (g : (J → Bool) → Bool)
    (a : I → Bool) (d : Bool) (z : I × J → Bool)
    (A : Finset I) (B : Finset J) :
    ampRead g a d (flip z (A ×ˢ B)) =
      flip (ampRead g a d z)
        (A.filter fun i => g (flip (ampRow z i) B) ≠ g (ampRow z i)) := by
  classical
  funext i
  change (if g (ampRow (flip z (A ×ˢ B)) i) = d then a i else !(a i)) =
    (if i ∈ A.filter (fun k => g (flip (ampRow z k) B) ≠ g (ampRow z k))
     then !(ampRead g a d z i) else ampRead g a d z i)
  by_cases hi : i ∈ A
  · cases h₁ : g (flip (ampRow z i) B) <;> cases h₀ : g (ampRow z i) <;>
      cases d <;> simp [ampRow_rect, hi, h₁, h₀, ampRead]
  · simp [ampRow_rect, hi, ampRead]

structure AmpPack {I : Type} (f : (I → Bool) → Bool) (K : Type) where
  x : I → Bool
  block : K → Finset I
  nonempty : ∀ k, (block k).Nonempty
  apart : ∀ k l, k ≠ l → Disjoint (block k) (block l)
  active : ∀ k, f (flip x (block k)) ≠ f x

noncomputable def ampJoin {I J K L : Type}
    {f : (I → Bool) → Bool} {g : (J → Bool) → Bool}
    (u : AmpPack f K) (v : AmpPack g L) :
    AmpPack (fun z => f (ampRead g u.x (g v.x) z)) (K × L) where
  x := fun p => v.x p.2
  block := fun p => u.block p.1 ×ˢ v.block p.2
  nonempty := by
    rintro ⟨k, l⟩
    obtain ⟨i, hi⟩ := u.nonempty k
    obtain ⟨j, hj⟩ := v.nonempty l
    exact ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩⟩
  apart := by
    rintro ⟨k, l⟩ ⟨k', l'⟩ h
    apply Finset.disjoint_left.mpr
    rintro ⟨i, j⟩ hp hq
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp
    obtain ⟨hi', hj'⟩ := Finset.mem_product.mp hq
    by_cases hk : k = k'
    · have hl : l ≠ l' := fun he => h (Prod.ext hk he)
      exact Finset.disjoint_left.mp (v.apart l l' hl) hj hj'
    · exact Finset.disjoint_left.mp (u.apart k k' hk) hi hi'
  active := by
    classical
    rintro ⟨k, l⟩
    let z : I × J → Bool := fun p => v.x p.2
    have hr : ampRead g u.x (g v.x) z = u.x := by
      funext i
      change (if g v.x = g v.x then u.x i else !(u.x i)) = u.x i
      simp
    have hf : ((u.block k).filter fun _ : I => g (flip v.x (v.block l)) ≠ g v.x) =
        u.block k := by
      ext i
      simp [v.active l]
    change f (ampRead g u.x (g v.x) (flip z (u.block k ×ˢ v.block l))) ≠
      f (ampRead g u.x (g v.x) z)
    rw [ampRead_rect, hr]
    change f (flip u.x ((u.block k).filter fun _ : I =>
      g (flip v.x (v.block l)) ≠ g v.x)) ≠ f u.x
    rw [hf]
    exact u.active k

theorem ampRead_one {I J : Type} (g : (J → Bool) → Bool)
    (a : I → Bool) (d : Bool) (z : I × J → Bool) (i : I) (j : J) :
    ampRead g a d (flip z {(i, j)}) =
      if g (flip (ampRow z i) {j}) = g (ampRow z i)
      then ampRead g a d z else flip (ampRead g a d z) {i} := by
  classical
  have hp : ({i} : Finset I) ×ˢ ({j} : Finset J) = {(i, j)} := by
    ext p
    simp [Prod.ext_iff]
  have hf : ({i} : Finset I).filter
        (fun k => g (flip (ampRow z k) {j}) ≠ g (ampRow z k)) =
      (if g (flip (ampRow z i) {j}) = g (ampRow z i) then ∅ else {i}) := by
    ext k
    by_cases e : g (flip (ampRow z i) {j}) = g (ampRow z i) <;>
      by_cases hk : k = i <;> simp [hk, e]
  rw [← hp, ampRead_rect, hf]
  by_cases e : g (flip (ampRow z i) {j}) = g (ampRow z i)
  · simp only [e, ite_true]
    funext k
    simp [flip]
  · simp [e]

theorem ampSensitivity {I J : Type} [Fintype I] [Fintype J]
    (f : (I → Bool) → Bool) (g : (J → Bool) → Bool)
    (a : I → Bool) (d : Bool) :
    sensitivity (fun z => f (ampRead g a d z)) ≤ sensitivity f * sensitivity g := by
  classical
  apply Finset.sup_le
  intro z _
  let O := Finset.univ.filter fun i =>
    f (flip (ampRead g a d z) {i}) ≠ f (ampRead g a d z)
  let D := fun i : I => Finset.univ.filter fun j =>
    g (flip (ampRow z i) {j}) ≠ g (ampRow z i)
  let T := (Finset.univ : Finset (I × J)).filter fun p =>
    f (ampRead g a d (flip z {p})) ≠ f (ampRead g a d z)
  have sub : T ⊆ O.biUnion (fun i => (D i).image (Prod.mk i)) := by
    rintro ⟨i, j⟩ hp
    have hn := (Finset.mem_filter.mp hp).2
    change f (ampRead g a d (flip z {(i, j)})) ≠ f (ampRead g a d z) at hn
    rw [ampRead_one] at hn
    by_cases hj : g (flip (ampRow z i) {j}) = g (ampRow z i)
    · exact (hn (by simp [hj])).elim
    · simp only [hj, ite_false] at hn
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩,
        Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩⟩
  have hO : O.card ≤ sensitivity f :=
    Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ (ampRead g a d z))
  have hD (i : I) : (D i).card ≤ sensitivity g :=
    Finset.le_sup (f := sensitivityAt g) (Finset.mem_univ (ampRow z i))
  change T.card ≤ _
  calc
    T.card ≤ (O.biUnion (fun i => (D i).image (Prod.mk i))).card :=
      Finset.card_le_card sub
    _ ≤ ∑ i ∈ O, ((D i).image (Prod.mk i)).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ O, sensitivity g :=
      Finset.sum_le_sum fun i _ => Finset.card_image_le.trans (hD i)
    _ = O.card * sensitivity g := by simp
    _ ≤ sensitivity f * sensitivity g := Nat.mul_le_mul_right _ hO

theorem ampPackBound {I K : Type} [Fintype I] [Fintype K]
    {f : (I → Bool) → Bool} (u : AmpPack f K) :
    Fintype.card K ≤ blockSensitivity f := by
  classical
  have inj : Function.Injective u.block := by
    intro k l he
    by_contra hn
    obtain ⟨i, hi⟩ := u.nonempty k
    exact Finset.disjoint_left.mp (u.apart k l hn) hi (he ▸ hi)
  let B := Finset.univ.image u.block
  have good : (∀ A ∈ B, ∀ D ∈ B, A ≠ D → Disjoint A D) ∧
      (∀ D ∈ B, D.Nonempty ∧ f (flip u.x D) ≠ f u.x) := by
    constructor
    · intro A hA D hD hn
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hD
      exact u.apart k l (fun e => hn (congrArg u.block e))
    · intro D hD
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hD
      exact ⟨u.nonempty k, u.active k⟩
  calc
    Fintype.card K = B.card := by simp [B, Finset.card_image_of_injective _ inj]
    _ ≤ blockSensitivityAt f u.x := by
      unfold blockSensitivityAt
      refine le_trans ?_ (Finset.le_sup (Finset.mem_univ B))
      split
      · exact le_rfl
      · rename_i h
        exact (h good).elim
    _ ≤ blockSensitivity f :=
      Finset.le_sup (f := blockSensitivityAt f) (Finset.mem_univ u.x)

theorem ampFlip_map {I J : Type} (e : I ≃ J) (z : J → Bool) (B : Finset I) :
    (fun i => flip z (B.map e.toEmbedding) (e i)) =
      flip (fun i => z (e i)) B := by
  classical
  funext i
  simp [flip]

noncomputable def ampPackMap {I J K : Type} (e : I ≃ J)
    {f : (I → Bool) → Bool} (u : AmpPack f K) :
    AmpPack (fun z : J → Bool => f (fun i => z (e i))) K where
  x := fun j => u.x (e.symm j)
  block := fun k => (u.block k).map e.toEmbedding
  nonempty := by
    intro k
    obtain ⟨i, hi⟩ := u.nonempty k
    exact ⟨e i, Finset.mem_map.mpr ⟨i, hi, rfl⟩⟩
  apart := by
    intro k l hn
    apply Finset.disjoint_left.mpr
    intro j hj hj'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    obtain ⟨i', hi', he⟩ := Finset.mem_map.mp hj'
    exact Finset.disjoint_left.mp (u.apart k l hn) hi (e.injective he ▸ hi')
  active := by
    intro k
    change f (fun i => flip (fun j => u.x (e.symm j))
      ((u.block k).map e.toEmbedding) (e i)) ≠ f (fun i => u.x (e.symm (e i)))
    rw [ampFlip_map]
    simpa only [e.symm_apply_apply] using u.active k

theorem ampSensitivity_map {I J : Type} [Fintype I] [Fintype J]
    (e : I ≃ J) (f : (I → Bool) → Bool) :
    sensitivity (fun z : J → Bool => f (fun i => z (e i))) ≤ sensitivity f := by
  classical
  apply Finset.sup_le
  intro z _
  let X := Finset.univ.filter fun i =>
    f (flip (fun t => z (e t)) {i}) ≠ f (fun t => z (e t))
  let Y := Finset.univ.filter fun j =>
    f (fun t => flip z {j} (e t)) ≠ f (fun t => z (e t))
  have sub : Y ⊆ X.map e.toEmbedding := by
    intro j hj
    obtain ⟨i, rfl⟩ := e.surjective j
    have hn := (Finset.mem_filter.mp hj).2
    change f (fun t => flip z {e i} (e t)) ≠ f (fun t => z (e t)) at hn
    have hs : (fun t => flip z {e i} (e t)) = flip (fun t => z (e t)) {i} := by
      simpa using ampFlip_map e z {i}
    rw [hs] at hn
    exact Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩, rfl⟩
  change Y.card ≤ _
  calc
    Y.card ≤ (X.map e.toEmbedding).card := Finset.card_le_card sub
    _ = X.card := Finset.card_map _
    _ ≤ sensitivity f :=
      Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ (fun t => z (e t)))

theorem ampIter {I K : Type} [Fintype I] [Fintype K]
    {f : (I → Bool) → Bool} (u : AmpPack f K) (k : ℕ) :
    ∃ (J L : Type) (hJ : Fintype J) (hL : Fintype L) (g : (J → Bool) → Bool)
      (_ : AmpPack g L), @Fintype.card L hL = Fintype.card K ^ (k + 1) ∧
      @sensitivity J hJ g ≤ sensitivity f ^ (k + 1) := by
  classical
  induction k with
  | zero =>
    exact ⟨I, K, inferInstance, inferInstance, f, u, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨J, L, hJ, hL, g, v, hc, hs⟩ := ih
    letI : Fintype J := hJ
    letI : Fintype L := hL
    refine ⟨I × J, K × L, inferInstance, inferInstance, _, ampJoin u v, ?_, ?_⟩
    · rw [Fintype.card_prod, hc, pow_succ' _ (k + 1)]
    · exact (ampSensitivity f g u.x (g v.x)).trans (by
        rw [pow_succ' _ (k + 1)]
        exact Nat.mul_le_mul_left _ hs)

theorem ampNatBound {b s : ℕ} {C : ℝ}
    (h : ∀ k : ℕ, (b : ℝ) ^ (k + 1) ≤ C * ((s : ℝ) ^ 2) ^ (k + 1)) :
    b ≤ s ^ 2 := by
  by_contra! hn
  have hb : (s : ℝ) ^ 2 < (b : ℝ) := by exact_mod_cast hn
  by_cases hs : s = 0
  · subst s
    have h₀ := h 0
    norm_num at hb h₀
    linarith
  have hpos : 0 < (s : ℝ) ^ 2 :=
    pow_pos (by exact_mod_cast Nat.pos_of_ne_zero hs) _
  have hd : 1 < (b : ℝ) / (s : ℝ) ^ 2 := (lt_div_iff₀ hpos).mpr (by simpa using hb)
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (max C 1) hd
  cases m with
  | zero =>
    exact (not_lt_of_ge (le_max_right C 1)) (by simpa using hm)
  | succ k =>
    rw [div_pow] at hm
    have hz := (lt_div_iff₀ (pow_pos hpos (k + 1))).mp hm
    exact (not_lt_of_ge ((h k).trans
      (mul_le_mul_of_nonneg_right (le_max_left C 1) (pow_pos hpos _).le))) hz

theorem amp_of_P {I K : Type} [Fintype I] [Fintype K] {f : (I → Bool) → Bool}
    (hP : P) (u : AmpPack f K) : Fintype.card K ≤ sensitivity f ^ 2 := by
  classical
  obtain ⟨C, hC⟩ := hP
  apply ampNatBound (C := max C 0)
  intro k
  obtain ⟨J, L, hJ, hL, g, v, hc, hs⟩ := ampIter u k
  letI : Fintype J := hJ
  letI : Fintype L := hL
  let e := Fintype.equivFin J
  let F : (Fin (Fintype.card J) → Bool) → Bool := fun z => g (fun j => z (e j))
  have ht : (sensitivity F : ℝ) ≤ (sensitivity f : ℝ) ^ (k + 1) := by
    exact_mod_cast (ampSensitivity_map e g).trans hs
  calc
    (Fintype.card K : ℝ) ^ (k + 1) = (Fintype.card L : ℝ) := by exact_mod_cast hc.symm
    _ ≤ (blockSensitivity F : ℝ) := by exact_mod_cast ampPackBound (ampPackMap e v)
    _ ≤ C * (sensitivity F : ℝ) ^ 2 := hC _ F
    _ ≤ max C 0 * (sensitivity F : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    _ ≤ max C 0 * ((sensitivity f : ℝ) ^ (k + 1)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht 2) (le_max_right _ _)
    _ = _ := by simp only [← pow_mul, Nat.mul_comm (k + 1) 2]

theorem amp_P_iff_square : P ↔ ∀ n : ℕ, ∀ f : (Fin n → Bool) → Bool,
    blockSensitivity f ≤ sensitivity f ^ 2 := by
  classical
  constructor
  · intro hP n f
    apply Finset.sup_le
    intro x _
    apply Finset.sup_le
    intro B _
    split_ifs with h
    · let u : AmpPack f B := {
        x := x
        block := fun b => b.val
        nonempty := fun b => (h.2 b.val b.property).1
        apart := fun k l hn => h.1 k.val k.property l.val l.property (fun e => hn (Subtype.ext e))
        active := fun b => (h.2 b.val b.property).2 }
      simpa only [Fintype.card_coe] using amp_of_P hP u
    · exact Nat.zero_le _
  · intro h
    refine ⟨1, fun n f => ?_⟩
    rw [one_mul]
    exact_mod_cast h n f

theorem amp_P_iff_slack : P ↔ ∀ n : ℕ, ∀ f : (Fin n → Bool) → Bool,
    blockSensitivity f ≤ sensitivity f ^ 2 + 2 * sensitivity f := by
  constructor
  · intro h n f
    exact (amp_P_iff_square.mp h n f).trans (Nat.le_add_right _ _)
  · intro h
    have hs (s : ℕ) : s ^ 2 + 2 * s ≤ 3 * s ^ 2 := by
      cases s with
      | zero => decide
      | succ s =>
        change (s + 1) ^ 2 + 2 * (s + 1) ≤ 3 * (s + 1) ^ 2
        nlinarith [Nat.zero_le (s * s)]
    refine ⟨3, fun n f => ?_⟩
    exact_mod_cast (h n f).trans (hs _)

theorem amp_notP_iff_witness : ¬ P ↔ ∃ n : ℕ, ∃ f : (Fin n → Bool) → Bool,
    sensitivity f ^ 2 < blockSensitivity f := by
  classical
  simp only [amp_P_iff_square, not_forall, not_le]



end Problem
