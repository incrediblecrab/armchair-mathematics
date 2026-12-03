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

def comp {I K : Type} (f : (I → Bool) → Bool)
    (g : (K → Bool) → Bool) (z : I × K → Bool) : Bool :=
  f (fun i => g (fun k => z (i,k)))

def AtZero {I : Type} (f : (I → Bool) → Bool) (m : ℕ) : Prop :=
  ∃ B : Fin m → Finset I,
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    ∀ i, f (flip (fun _ => false) (B i)) ≠ f (fun _ => false)

def Ach (v m : ℕ) : Prop :=
  ∃ n : ℕ, ∃ f : (Fin n → Bool) → Bool,
    f (fun _ => false) = false ∧ sensitivity f ≤ v ∧ AtZero f m

theorem indexed_multiset_lift {I K : Type} [Fintype I] [Fintype K]
    (f : (I → Bool) → Bool) (g : (K → Bool) → Bool) (y : K → Bool)
    {b m : ℕ} (A : Fin b → Finset I) (B : Fin m → Finset K)
    (cap : ∀ i, Fintype.card {j : Fin b // i ∈ A j} ≤ m)
    (hitA : ∀ j, f (flip (fun _ => g y) (A j)) ≠ f (fun _ => g y))
    (hitB : ∀ r, g (flip y (B r)) ≠ g y)
    (sepB : ∀ r t, r ≠ t → Disjoint (B r) (B t)) :
    ∃ C : Fin b → Finset (I × K),
      (∀ j l, j ≠ l → Disjoint (C j) (C l)) ∧
      (∀ j, comp f g (flip (fun p => y p.2) (C j)) ≠
        comp f g (fun p => y p.2)) := by
  classical
  let slot (i : I) : {j : Fin b // i ∈ A j} ↪ Fin m :=
    { toFun := fun j =>
        ⟨(Fintype.equivFin _ j).val,
          lt_of_lt_of_le (Fintype.equivFin _ j).isLt (cap i)⟩
      inj' := by
        intro j l h
        apply (Fintype.equivFin _).injective
        exact Fin.ext (congrArg (fun v : Fin m => v.val) h) }
  let R (j : Fin b) (i : I) : Finset K :=
    if h : i ∈ A j then B (slot i ⟨j,h⟩) else ∅
  let C (j : Fin b) : Finset (I × K) :=
    Finset.univ.filter fun p => p.2 ∈ R j p.1
  have memC (j : Fin b) (i : I) (k : K) :
      (i,k) ∈ C j ↔ k ∈ R j i := by simp [C]
  refine ⟨C, ?_, ?_⟩
  · intro j l hne
    apply Finset.disjoint_left.mpr
    rintro ⟨i,k⟩ hj hl
    have hj' := (memC j i k).mp hj
    have hl' := (memC l i k).mp hl
    by_cases ha : i ∈ A j
    · by_cases hd : i ∈ A l
      · simp only [R, dif_pos ha] at hj'
        simp only [R, dif_pos hd] at hl'
        have hidx : slot i ⟨j,ha⟩ ≠ slot i ⟨l,hd⟩ :=
          fun h => hne (congrArg Subtype.val ((slot i).injective h))
        exact Finset.disjoint_left.mp (sepB _ _ hidx) hj' hl'
      · simp [R,hd] at hl'
    · simp [R,ha] at hj'
  · intro j
    have row (i : I) :
        (fun k => flip (fun p : I × K => y p.2) (C j) (i,k)) =
          flip y (R j i) := by
      funext k
      simp only [flip, memC]
    have emptyFlip : flip y (∅ : Finset K) = y := by
      funext k
      simp [flip]
    have out :
        (fun i => g (fun k => flip (fun p : I × K => y p.2) (C j) (i,k))) =
          flip (fun _ => g y) (A j) := by
      funext i
      rw [row]
      by_cases ha : i ∈ A j
      · have opp : ∀ a b : Bool, a ≠ b → a = !b := by decide
        simpa only [R, dif_pos ha, flip, if_pos ha] using
          opp _ _ (hitB (slot i ⟨j,ha⟩))
      · rw [show R j i = ∅ by simp [R,ha], emptyFlip]
        simp [flip,ha]
    change f _ ≠ f _
    rw [out]
    exact hitA j

theorem sens_comp_le {I K : Type} [Fintype I] [Fintype K]
    (f : (I → Bool) → Bool) (g : (K → Bool) → Bool) :
    sensitivity (comp f g) ≤ sensitivity f * sensitivity g := by
  classical
  unfold sensitivity at ⊢
  apply Finset.sup_le
  intro z _
  let Y (i : I) := fun k : K => z (i,k)
  let X := fun i => g (Y i)
  let U := Finset.univ.filter fun i => f (flip X {i}) ≠ f X
  let V := fun i => Finset.univ.filter fun k => g (flip (Y i) {k}) ≠ g (Y i)
  let T := fun i => (V i).image (Prod.mk i)
  have incl : (Finset.univ.filter fun p => comp f g (flip z {p}) ≠ comp f g z)
      ⊆ U.biUnion T := by
    rintro ⟨i,k⟩ hp
    have hc := (Finset.mem_filter.mp hp).2
    change f (fun a => g (fun t => flip z {(i,k)} (a,t))) ≠ f X at hc
    have row (a : I) :
        (fun t => flip z {(i,k)} (a,t)) =
        if a = i then flip (Y a) {k} else Y a := by
      by_cases ha : a = i
      · subst a
        funext t
        simp [flip,Y]
      · funext t
        simp [flip,Y,ha]
    have inner : g (flip (Y i) {k}) ≠ g (Y i) := by
      intro he
      apply hc
      apply congrArg f
      funext a
      rw [row]
      by_cases ha : a = i
      · subst a
        simpa [X] using he
      · simp [ha,X]
    have opp : ∀ a b : Bool, a ≠ b → a = !b := by decide
    have outer : (fun a => g (fun t => flip z {(i,k)} (a,t))) =
        flip X {i} := by
      funext a
      rw [row]
      by_cases ha : a = i
      · subst a
        simpa only [if_true, flip, Finset.mem_singleton_self, X] using
          opp _ _ inner
      · simp [flip,ha,X]
    rw [outer] at hc
    apply Finset.mem_biUnion.mpr
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩, ?_⟩
    exact Finset.mem_image.mpr
      ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _,inner⟩,rfl⟩
  have hU : U.card ≤ sensitivity f :=
    Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ X)
  have hV (i : I) : (V i).card ≤ sensitivity g :=
    Finset.le_sup (f := sensitivityAt g) (Finset.mem_univ (Y i))
  change _ ≤ sensitivity f * sensitivity g
  calc
    sensitivityAt (comp f g) z ≤ (U.biUnion T).card := Finset.card_le_card incl
    _ ≤ ∑ i ∈ U, (T i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ U, sensitivity g :=
      Finset.sum_le_sum fun i _ => Finset.card_image_le.trans (hV i)
    _ = U.card * sensitivity g := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hU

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
    simp [flip]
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

theorem repeated_load {I : Type} {b : ℕ} (A : Fin b → Finset I)
    (t : ℕ) (i : I) :
    Fintype.card {j : Fin (b*t) // i ∈ A (finProdFinEquiv.symm j).1} =
      Fintype.card {j : Fin b // i ∈ A j} * t := by
  classical
  let e : Fin b × Fin t ≃ Fin (b*t) := finProdFinEquiv
  let E : {j : Fin (b*t) // i ∈ A (e.symm j).1} ≃
      {j : Fin b // i ∈ A j} × Fin t :=
    { toFun := fun j => (⟨(e.symm j.val).1,j.property⟩,(e.symm j.val).2)
      invFun := fun p => ⟨e (p.1.val,p.2),by simpa using p.1.property⟩
      left_inv := by
        intro j
        apply Subtype.ext
        simp
      right_inv := by
        rintro ⟨⟨j,hj⟩,l⟩
        apply Prod.ext
        · apply Subtype.ext
          simp
        · simp }
  simpa only [Fintype.card_prod,Fintype.card_fin] using Fintype.card_congr E

theorem integer_amplification {b d s : ℕ} (hd : 0 < d) (hb : d*s^2 < b)
    (reach : ℕ → ℕ → Prop) (start : ∀ m, reach m m)
    (step : ∀ v m, reach v m → reach (s*v) (b*(m/d))) (C : ℝ) :
    ∃ v m : ℕ, reach v m ∧ C*(v:ℝ)^2 < (m:ℝ) := by
  by_cases hs : s = 0
  · subst s
    have hb' : 0 < b := by simpa using hb
    have h := step d d (start d)
    refine ⟨0,b,by simpa [Nat.div_self hd] using h,?_⟩
    simpa using (show (0:ℝ) < (b:ℝ) by exact_mod_cast hb')
  have hs' : 0 < s := Nat.pos_of_ne_zero hs
  let R := s^2
  let A := d*R+1
  let M := d*A
  have hb' : d*R+1 ≤ b := hb
  have growth (k : ℕ) :
      d * (R^(k+1) * (A+(k+1))) ≤ b * (R^k * (A+k)) := by
    have hk : d*R ≤ A+k := by dsimp [A]; omega
    calc
      _ = R^k * ((d*R)*(A+k) + d*R) := by rw [pow_succ]; ring
      _ ≤ R^k * ((d*R)*(A+k) + (A+k)) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left hk _)
      _ = (d*R+1) * (R^k * (A+k)) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hb'
  have iter (k : ℕ) : ∃ m, reach (s^k*M) m ∧ d*(R^k*(A+k)) ≤ m := by
    induction k with
    | zero =>
      exact ⟨M,by simpa using start M,by simp [M]⟩
    | succ k ih =>
      obtain ⟨m,hr,hm⟩ := ih
      have hq : R^k*(A+k) ≤ m/d :=
        (Nat.le_div_iff_mul_le hd).mpr (by simpa [Nat.mul_comm d] using hm)
      refine ⟨b*(m/d),?_,(growth k).trans (Nat.mul_le_mul_left b hq)⟩
      simpa only [pow_succ,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using
        step _ _ hr
  obtain ⟨k,hk⟩ := exists_nat_gt (C*(M:ℝ)^2)
  obtain ⟨m,hr,hm⟩ := iter k
  have small : R^k*k ≤ m := by
    apply le_trans _ hm
    calc
      R^k*k ≤ R^k*(A+k) := Nat.mul_le_mul_left _ (by omega)
      _ = 1*(R^k*(A+k)) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hd
  refine ⟨s^k*M,m,hr,?_⟩
  have hpos : 0 < (s:ℝ) := by exact_mod_cast hs'
  have hpow : ((s:ℝ)^k)^2 = ((s:ℝ)^2)^k := by
    rw [← pow_mul, Nat.mul_comm k 2, pow_mul]
  calc
    C * ((s^k*M:ℕ):ℝ)^2 = ((s:ℝ)^2)^k * (C*(M:ℝ)^2) := by
      push_cast
      rw [mul_pow,hpow]
      ring
    _ < ((s:ℝ)^2)^k * (k:ℝ) := mul_lt_mul_of_pos_left hk (by positivity)
    _ ≤ (m:ℝ) := by dsimp [R] at small; exact_mod_cast small

theorem notP_of_multiset {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) {b d s : ℕ} (A : Fin b → Finset I)
    (base : f (fun _ => false) = false)
    (hit : ∀ j, f (flip (fun _ => false) (A j)) ≠ f (fun _ => false))
    (load : ∀ i, Fintype.card {j : Fin b // i ∈ A j} ≤ d)
    (sens : sensitivity f ≤ s) (hd : 0 < d) (win : d*s^2 < b) : ¬ P := by
  classical
  rintro ⟨C,hC⟩
  have step (v m : ℕ) (hr : Ach v m) : Ach (s*v) (b*(m/d)) := by
    obtain ⟨n,g,hg,sg,B,sepB,hitB⟩ := hr
    let A' (j : Fin (b*(m/d))) := A (finProdFinEquiv.symm j).1
    have cap (i : I) : Fintype.card {j // i ∈ A' j} ≤ m := by
      change Fintype.card {j : Fin (b*(m/d)) // i ∈ A (finProdFinEquiv.symm j).1} ≤ m
      rw [repeated_load]
      exact (Nat.mul_le_mul_right _ (load i)).trans
        (by simpa [Nat.mul_comm] using Nat.div_mul_le_self m d)
    have hit' (j : Fin (b*(m/d))) :
        f (flip (fun _ => g (fun _ => false)) (A' j)) ≠
          f (fun _ => g (fun _ => false)) := by
      rw [hg]
      exact hit _
    obtain ⟨D,sepD,hitD⟩ := indexed_multiset_lift f g (fun _ => false)
      A' B cap hit' hitB sepB
    apply ach_of_finite (comp f g)
    · simpa only [comp,hg] using base
    · exact (sens_comp_le f g).trans (Nat.mul_le_mul sens sg)
    · exact ⟨D,sepD,hitD⟩
  obtain ⟨v,m,⟨n,g,_,sg,bg⟩,bad⟩ :=
    integer_amplification hd win Ach ach_start step (max C 0)
  apply bad.not_ge
  calc
    (m:ℝ) ≤ (blockSensitivity g:ℝ) := by exact_mod_cast atZero_le g bg
    _ ≤ C*(sensitivity g:ℝ)^2 := hC n g
    _ ≤ max C 0*(v:ℝ)^2 :=
      mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast sg) 2) (by positivity) (le_max_right _ _)

end FracPack



end Problem
