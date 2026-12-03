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
abbrev S2Star := ℕ × ℕ × ℕ × ℕ

def s2Edge (v w : ℕ) : Bool :=
  [1, 2, 4, 8, 16, 32].contains (v ^^^ w)

def s2Star (p : S2Star) : Bool :=
  let (v,a,b,c) := p
  decide (v < 64) && s2Edge v a && s2Edge v b && s2Edge v c &&
    (a != b) && (a != c) && (b != c)

def s2Agree (f : ℕ → Bool) (p : S2Star) : Bool :=
  let (v,a,b,c) := p
  (f v == f a) || (f v == f b) || (f v == f c)

private def s2Core : List S2Star := [
  (3,2,1,7), (3,2,1,11), (3,2,1,19), (3,2,1,35),
  (6,7,14,38), (6,4,2,22), (10,11,14,42), (10,8,2,26),
  (12,13,8,4), (12,14,8,4), (12,8,4,28), (12,8,4,44),
  (14,10,6,30), (14,10,6,46), (16,18,20,48), (17,16,21,1),
  (17,19,25,49), (18,19,22,50), (18,19,26,50), (18,16,22,2),
  (20,21,28,52), (20,22,16,4), (20,22,28,52), (21,23,29,53),
  (23,19,31,7), (24,26,16,8), (25,27,29,57), (27,31,19,11),
  (28,29,24,20), (30,31,26,22), (36,37,44,52), (36,38,32,4),
  (37,39,33,45), (39,35,47,7), (45,44,47,13), (46,47,42,38),
  (48,49,32,16), (48,50,32,16), (48,52,32,16), (49,53,57,33)
]

theorem s2_noThreePairs (f : ℕ → Bool)
    (hs : ∀ p : S2Star, s2Star p = true → s2Agree f p = true)
    (hp : f 3 = true ∧ f 12 = true ∧ f 48 = true ∧
          f 1 = false ∧ f 2 = false ∧ f 4 = false ∧
          f 8 = false ∧ f 16 = false ∧ f 32 = false) : False := by
  have valid : s2Core.all s2Star = true := by decide
  have cover : s2Core.all (s2Agree f) = true := by
    exact List.all_eq_true.mpr fun p hp' => hs p (List.all_eq_true.mp valid p hp')
  clear hs valid
  simp only [s2Core, List.all_cons, List.all_nil, s2Agree] at cover
  bv_decide

-- from e02/library/l00
namespace Problem

noncomputable def orbitQueryCell {I : Type} [Fintype I]
    (x : I → Bool) (T : Finset I) (c : Bool) :
    Finset ((I → Bool) → Bool) := by
  classical
  exact Finset.univ.filter fun g =>
    g x = c ∧ ∀ i ∈ T, g (flip x {i}) ≠ g x

theorem orbitQuery_cutoff {I : Type} [Fintype I]
    (s : ℕ) (w : ((I → Bool) → Bool) → ℝ)
    (hw : ∀ g, 0 ≤ w g)
    (budget : ∀ (x : I → Bool) (T : Finset I), T.card = s → ∀ c : Bool,
      (∑ g ∈ orbitQueryCell x T c,
        w g * ((sensitivityAt g x : ℝ) - (s : ℝ))) ≤ 0) :
    ∀ f, 0 < w f → sensitivity f ≤ s := by
  classical
  intro f hf
  unfold sensitivity
  apply Finset.sup_le
  intro x _
  by_contra! hbad
  let U : Finset I := Finset.univ.filter fun i => f (flip x {i}) ≠ f x
  have hsize : s ≤ U.card := by
    change s ≤ sensitivityAt f x
    exact hbad.le
  obtain ⟨T, hTU, hcard⟩ := Finset.exists_subset_card_eq hsize
  have mem_cell (g : (I → Bool) → Bool) :
      g ∈ orbitQueryCell x T (f x) ↔
        g x = f x ∧ ∀ i ∈ T, g (flip x {i}) ≠ g x := by
    simp only [orbitQueryCell, Finset.mem_filter, Finset.mem_univ, true_and]
  have hfc : f ∈ orbitQueryCell x T (f x) := by
    refine (mem_cell f).mpr ⟨rfl, ?_⟩
    intro i hi
    have hu : i ∈ U := hTU hi
    exact (Finset.mem_filter.mp hu).2
  have hmin (g : (I → Bool) → Bool) (hg : g ∈ orbitQueryCell x T (f x)) :
      s ≤ sensitivityAt g x := by
    rw [← hcard]
    unfold sensitivityAt
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((mem_cell g).mp hg).2 i hi⟩
  have hnon (g : (I → Bool) → Bool) (hg : g ∈ orbitQueryCell x T (f x)) :
      0 ≤ w g * ((sensitivityAt g x : ℝ) - (s : ℝ)) := by
    apply mul_nonneg (hw g) (sub_nonneg.mpr ?_)
    exact_mod_cast hmin g hg
  have hpos : 0 < w f * ((sensitivityAt f x : ℝ) - (s : ℝ)) := by
    apply mul_pos hf (sub_pos.mpr ?_)
    exact_mod_cast hbad
  exact (not_lt_of_ge (budget x T hcard (f x)))
    (lt_of_lt_of_le hpos (Finset.single_le_sum hnon hfc))

end Problem

namespace FracPack

def AtZero {I : Type} (f : (I → Bool) → Bool) (m : ℕ) : Prop :=
  ∃ B : Fin m → Finset I,
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    ∀ i, f (flip (fun _ => false) (B i)) ≠ f (fun _ => false)

def Ach (v m : ℕ) : Prop :=
  ∃ n : ℕ, ∃ f : (Fin n → Bool) → Bool,
    f (fun _ => false) = false ∧ sensitivity f ≤ v ∧ AtZero f m

theorem atZero_le {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    {m : ℕ} (h : AtZero f m) : m ≤ blockSensitivity f := by
  classical
  obtain ⟨B, sep, hit⟩ := h
  have ne (i : Fin m) : (B i).Nonempty := by
    by_contra! hh
    have hh' : B i = ∅ := by simpa using hh
    apply hit i
    congr 1
    funext a
    simp [hh', flip]
  have inj : Function.Injective B := by
    intro i j he
    by_contra hne
    obtain ⟨a,ha⟩ := ne i
    exact Finset.disjoint_left.mp (sep i j hne) ha (he ▸ ha)
  let T := Finset.univ.image B
  have ok : (∀ A ∈ T, ∀ D ∈ T, A ≠ D → Disjoint A D) ∧
      (∀ D ∈ T, D.Nonempty ∧ f (flip (fun _ => false) D) ≠ f (fun _ => false)) := by
    constructor
    · intro A hA D hD hn
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hD
      exact sep i j (fun e => hn (congrArg B e))
    · intro D hD
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hD
      exact ⟨ne i, hit i⟩
  have card : T.card = m := by simp [T,Finset.card_image_of_injective _ inj]
  apply le_trans _ (Finset.le_sup (f := blockSensitivityAt f)
    (Finset.mem_univ (fun _ => false)))
  unfold blockSensitivityAt
  have aux := Finset.le_sup (s := Finset.univ)
    (f := fun blocks : Finset (Finset I) =>
      if (∀ A ∈ blocks, ∀ D ∈ blocks, A ≠ D → Disjoint A D) ∧
          (∀ D ∈ blocks, D.Nonempty ∧ f (flip (fun _ => false) D) ≠ f (fun _ => false))
      then blocks.card else 0) (Finset.mem_univ T)
  simpa only [if_pos ok,card] using aux

theorem ach_of_finite {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    {v m : ℕ} (h0 : f (fun _ => false) = false)
    (hv : sensitivity f ≤ v) (hm : AtZero f m) : Ach v m := by
  classical
  let e := Fintype.equivFin I
  let g (z : Fin (Fintype.card I) → Bool) := f (z ∘ e)
  have transport (z : Fin (Fintype.card I) → Bool) (D : Finset I) :
      flip z (D.map e.toEmbedding) ∘ e = flip (z ∘ e) D := by
    funext a
    simp [flip,Function.comp_def]
  refine ⟨Fintype.card I,g,h0,?_,?_⟩
  · unfold sensitivity
    apply Finset.sup_le
    intro z _
    let U := Finset.univ.filter fun i => f (flip (z ∘ e) {i}) ≠ f (z ∘ e)
    have inc : (Finset.univ.filter fun j => g (flip z {j}) ≠ g z) ⊆
        U.map e.toEmbedding := by
      intro j hj
      obtain ⟨i,rfl⟩ := e.surjective j
      apply Finset.mem_map.mpr
      refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
      have hh := (Finset.mem_filter.mp hj).2
      have tr := transport z {i}
      simp only [Finset.map_singleton,Equiv.toEmbedding_apply] at tr
      change f (flip z {e i} ∘ e) ≠ f (z ∘ e) at hh
      rwa [tr] at hh
    exact (Finset.card_le_card inc).trans (by
      rw [Finset.card_map]
      exact (Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ (z ∘ e))).trans hv)
  · obtain ⟨B,sep,hit⟩ := hm
    refine ⟨fun i => (B i).map e.toEmbedding,?_,?_⟩
    · intro i j hn
      apply Finset.disjoint_left.mpr
      intro a ha hb
      obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨q,hq,eq⟩ := Finset.mem_map.mp hb
      exact Finset.disjoint_left.mp (sep i j hn) hp (e.injective eq ▸ hq)
    · intro i
      unfold g
      rw [transport]
      exact hit i

theorem ach_start (m : ℕ) : Ach m m := by
  classical
  let f (z : Fin m → Bool) := decide (∃ i, z i = true)
  refine ⟨m,f,by simp [f],?_,fun i => {i},?_,?_⟩
  · unfold sensitivity
    apply Finset.sup_le
    intro z _
    unfold sensitivityAt
    simpa using Finset.card_le_univ
      (Finset.univ.filter fun i => f (flip z {i}) ≠ f z)
  · intro i j hn
    simpa using hn
  · intro i
    have hh : ∃ j, flip (fun _ : Fin m => false) {i} j = true :=
      ⟨i,by simp [flip]⟩
    simp [f,hh]

end FracPack



end Problem
