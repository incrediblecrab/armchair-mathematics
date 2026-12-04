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

-- library carried over from sensitivity-block-sensitivity-v3-r1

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

-- from e04/library/l00
namespace Problem

theorem seven_cycle_budget_contra (p q u v : ℝ)
    (hs : 18 * p ≤ 2) (hp : 18 * (1 - q) ≤ 2)
    (hss : 4 * (q - p) + 15 * (u - p) ≤ 4 * (1 - p))
    (hps : 2 * (q - p) + 15 * (q - v) ≤ 4 * q)
    (hsss : 6 * (v - u) ≤ 4 * (1 - u)) : False := by
  linarith only [hs, hp, hss, hps, hsss]

end Problem

namespace GuardGraph

private def deg {J : Type*} (c : J → J → ℕ) (a : J) (S : Finset J) : ℕ :=
  ∑ b ∈ S, c a b

private def mass {J : Type*} (c : J → J → ℕ) (S : Finset J) : ℕ :=
  ∑ a ∈ S, deg c a S

private theorem deg_mono {J : Type*} (c : J → J → ℕ) (a : J)
    {T S : Finset J} (h : T ⊆ S) : deg c a T ≤ deg c a S := by
  classical
  exact Finset.sum_le_sum_of_subset_of_nonneg h (by intros; omega)

private theorem edge_le {J : Type*} (c : J → J → ℕ) (a : J)
    {b : J} {S : Finset J} (hb : b ∈ S) : c a b ≤ deg c a S := by
  classical
  exact Finset.single_le_sum (f := c a) (by intros; omega) hb

private theorem deg_insert {J : Type*} [DecidableEq J] (c : J → J → ℕ)
    (i a : J) (S : Finset J) (ha : a ∉ S) :
    deg c i (insert a S) = c i a + deg c i S := by
  simp [deg, ha]

private theorem deg_erase {J : Type*} [DecidableEq J] (c : J → J → ℕ)
    (i a : J) (S : Finset J) (ha : a ∈ S) :
    deg c i S = c i a + deg c i (S.erase a) := by
  simpa only [Finset.insert_erase ha] using
    deg_insert c i a (S.erase a) (Finset.notMem_erase a S)

private theorem mass_insert {J : Type*} [DecidableEq J] (c : J → J → ℕ)
    (sym : ∀ a b, c a b = c b a) (diag : ∀ a, c a a = 0)
    (a : J) (S : Finset J) (ha : a ∉ S) :
    mass c (insert a S) = mass c S + 2 * deg c a S := by
  have swap : (∑ i ∈ S, c i a) = deg c a S :=
    Finset.sum_congr rfl fun i _ => sym i a
  simp only [mass, Finset.sum_insert ha, deg_insert c _ a S ha,
    diag, zero_add, Finset.sum_add_distrib, swap]
  omega

private theorem mass_erase {J : Type*} [DecidableEq J] (c : J → J → ℕ)
    (sym : ∀ a b, c a b = c b a) (diag : ∀ a, c a a = 0)
    (a : J) (S : Finset J) (ha : a ∈ S) :
    mass c S = mass c (S.erase a) + 2 * deg c a S := by
  have hd := deg_erase c a a S ha
  rw [diag, zero_add] at hd
  simpa only [Finset.insert_erase ha, hd] using
    mass_insert c sym diag a (S.erase a) (Finset.notMem_erase a S)

private theorem subcubic {J : Type*} [DecidableEq J] (c : J → J → ℕ)
    (sym : ∀ a b, c a b = c b a) (diag : ∀ a, c a a = 0)
    (S : Finset J) (hcap : ∀ a ∈ S, deg c a S ≤ 3) :
    ∃ T ⊆ S, (∀ a ∈ T, deg c a T ≤ 1) ∧ S.card ≤ 2 * T.card := by
  classical
  obtain ⟨A, hAS, hopt⟩ := Finset.exists_min_image S.powerset
    (fun U => mass c U + mass c (S \ U)) ⟨∅, by simp⟩
  let B := S \ A
  have hA := Finset.mem_powerset.mp hAS
  have hB : B ⊆ S := Finset.sdiff_subset
  have hab : Disjoint A B := Finset.disjoint_left.mpr
    fun _ ha hb => (Finset.mem_sdiff.mp hb).2 ha
  have hu : A ∪ B = S := by
    ext i
    simp only [B, Finset.mem_union, Finset.mem_sdiff]
    by_cases h : i ∈ A <;> aesop
  have side (U V : Finset J) (hd : Disjoint U V) (huv : U ∪ V = S)
      (hv : mass c U + mass c V = mass c A + mass c B) :
      ∀ a ∈ U, deg c a U ≤ 1 := by
    intro a ha
    have haS : a ∈ S := huv ▸ Finset.mem_union.mpr (Or.inl ha)
    have haV : a ∉ V := Finset.disjoint_left.mp hd ha
    have hdel : U.erase a ⊆ S := by
      intro i hi
      rw [← huv]
      exact Finset.mem_union_left _ (Finset.mem_of_mem_erase hi)
    have hcomp : S \ U.erase a = insert a V := by
      ext i
      rw [← huv]
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
      have hdis : i ∈ U → i ∉ V := fun hi => Finset.disjoint_left.mp hd hi
      by_cases e : i = a
      · subst i
        tauto
      · tauto
    have hmin := hopt (U.erase a) (Finset.mem_powerset.mpr hdel)
    change mass c A + mass c B ≤ mass c (U.erase a) + mass c (S \ U.erase a) at hmin
    rw [← hv, hcomp, mass_insert c sym diag a V haV,
      mass_erase c sym diag a U ha] at hmin
    have hsum : deg c a S = deg c a U + deg c a V := by
      rw [← huv]
      exact Finset.sum_union hd
    have := hcap a haS
    omega
  have ga := side A B hab hu rfl
  have gb := side B A hab.symm (by rwa [Finset.union_comm]) (Nat.add_comm _ _)
  have hc := Finset.card_union_of_disjoint hab
  rw [hu] at hc
  by_cases h : A.card ≤ B.card
  · exact ⟨B, hB, gb, by omega⟩
  · exact ⟨A, hA, ga, by omega⟩

theorem dissociation_bound {J : Type*} (c : J → J → ℕ)
    (sym : ∀ a b, c a b = c b a) (diag : ∀ a, c a a = 0)
    (S : Finset J) :
    ∃ T ⊆ S, (∀ a ∈ T, (∑ b ∈ T, c a b) ≤ 1) ∧
      8 * S.card ≤ 12 * T.card + ∑ a ∈ S, ∑ b ∈ S, c a b := by
  classical
  let R (U : Finset J) := ∃ T ⊆ U, (∀ i ∈ T, deg c i T ≤ 1) ∧
    8 * U.card ≤ 12 * T.card + mass c U
  suffices all : ∀ n, ∀ U : Finset J, U.card = n → R U from all _ S rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U hn
    have recur (V : Finset J) (hlt : V.card < U.card) : R V :=
      ih V.card (by omega) V rfl
    by_cases big : ∃ a ∈ U, 4 ≤ deg c a U
    · obtain ⟨a, ha, hdeg⟩ := big
      have hcard := Finset.card_erase_add_one ha
      obtain ⟨T, ht, hg, hcount⟩ := recur (U.erase a) (by omega)
      have hm := mass_erase c sym diag a U ha
      exact ⟨T, ht.trans (Finset.erase_subset _ _), hg, by omega⟩
    have cap (a : J) (ha : a ∈ U) : deg c a U ≤ 3 := by
      by_contra! h
      exact big ⟨a, ha, h⟩
    by_cases leaf : ∃ a ∈ U, deg c a U ≤ 1
    · obtain ⟨a, ha, hda⟩ := leaf
      let V := U.erase a
      have hv : V ⊆ U := Finset.erase_subset _ _
      have haV : a ∉ V := Finset.notMem_erase _ _
      have hvn : V.card + 1 = U.card := Finset.card_erase_add_one ha
      have hm : mass c U = mass c V + 2 * deg c a U := mass_erase c sym diag a U ha
      by_cases nbr : ∃ b ∈ V, 0 < c a b ∧ 2 ≤ deg c b U
      · obtain ⟨b, hb, hab, hdb⟩ := nbr
        let W := V.erase b
        have hw : W ⊆ V := Finset.erase_subset _ _
        have hwn : W.card + 1 = V.card := Finset.card_erase_add_one hb
        obtain ⟨T, ht, hg, hc⟩ := recur W (by omega)
        have hTa : a ∉ T := fun h => haV (hw (ht h))
        have hTb : T ⊆ U := ht.trans (hw.trans hv)
        have hTU : insert a T ⊆ U := Finset.insert_subset ha hTb
        have hdV : deg c a U = c a a + deg c a V := deg_erase c a a U ha
        have hdW : deg c a V = c a b + deg c a W := deg_erase c a b V hb
        have hzero : deg c a W = 0 := by omega
        have hTzero := deg_mono c a ht
        have hgood : ∀ i ∈ insert a T, deg c i (insert a T) ≤ 1 := by
          intro i hi
          rcases Finset.mem_insert.mp hi with he | hi
          · subst i
            exact (deg_mono c a hTU).trans hda
          · have hia := edge_le c a hi
            rw [deg_insert c i a T hTa, sym i a]
            have := hg i hi
            omega
        have hmass : mass c V = mass c W + 2 * deg c b V := mass_erase c sym diag b V hb
        have hdB : deg c b U = c b a + deg c b V := deg_erase c b a U ha
        rw [sym b a] at hdB
        have hcard := Finset.card_insert_of_notMem hTa
        exact ⟨insert a T, hTU, hgood, by omega⟩
      · obtain ⟨T, ht, hg, hc⟩ := recur V (by omega)
        have hTa : a ∉ T := fun h => haV (ht h)
        have hTU : insert a T ⊆ U := Finset.insert_subset ha (ht.trans hv)
        have hgood : ∀ i ∈ insert a T, deg c i (insert a T) ≤ 1 := by
          intro i hi
          rcases Finset.mem_insert.mp hi with he | hi
          · subst i
            exact (deg_mono c a hTU).trans hda
          · by_cases h : c a i = 0
            · simpa only [deg_insert c i a T hTa, sym i a, h, zero_add] using hg i hi
            · have hsmall : deg c i U ≤ 1 := by
                by_contra! hh
                exact nbr ⟨i, ht hi, by omega, hh⟩
              exact (deg_mono c i hTU).trans hsmall
        have hcard := Finset.card_insert_of_notMem hTa
        exact ⟨insert a T, hTU, hgood, by omega⟩
    · obtain ⟨T, ht, hg, hc⟩ := subcubic c sym diag U cap
      have hsum : (∑ _i ∈ U, 2 : ℕ) ≤ mass c U := by
        apply Finset.sum_le_sum
        intro i hi
        by_contra! h
        exact leaf ⟨i, hi, by omega⟩
      simp only [Finset.sum_const, nsmul_eq_mul] at hsum
      exact ⟨T, ht, hg, by omega⟩

/-- Only guards on another packed block count. In particular average guard
cost at most two gives at most `3*k` blocks. No condition is imposed on
accepting inputs outside the exhibited certificate faces. -/
theorem guarded_packing {I J : Type*} [Fintype I] [DecidableEq I]
    (g : Finset I → Bool) (k : ℕ) (hz : g ∅ = false)
    (budget : ∀ X, g X = false →
      (Finset.univ.filter fun i => g (insert i X) = true).card +
      (X.filter fun i => g (X.erase i) = true).card ≤ k)
    (S : Finset J) (A N : J → Finset I)
    (sep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (A a) (A b))
    (self : ∀ a, Disjoint (N a) (A a))
    (cert : ∀ a ∈ S, ∀ X, A a ⊆ X → Disjoint (N a) X → g X = true) :
    4 * S.card ≤ 6 * k + ∑ a ∈ S, (N a ∩ S.biUnion A).card := by
  classical
  let e (a b : J) := (N a ∩ A b).card
  let c (a b : J) := e a b + e b a
  have sym (a b : J) : c a b = c b a := Nat.add_comm _ _
  have diag (a : J) : c a a = 0 := by
    simp [c, e, Finset.disjoint_iff_inter_eq_empty.mp (self a)]
  have row (T : Finset J) (ht : T ⊆ S) (a : J) :
      (∑ b ∈ T, e a b) = (N a ∩ T.biUnion A).card := by
    have heq : T.biUnion (fun b => N a ∩ A b) = N a ∩ T.biUnion A := by
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_inter]
      aesop
    rw [← heq, Finset.card_biUnion]
    intro b hb b' hb' hn
    exact (sep b (ht hb) b' (ht hb') hn).mono Finset.inter_subset_right Finset.inter_subset_right
  obtain ⟨T, ht, hdeg, hcount⟩ := dissociation_bound c sym diag S
  have hmass : (∑ a ∈ S, ∑ b ∈ S, c a b) =
      2 * ∑ a ∈ S, (N a ∩ S.biUnion A).card := by
    simp only [c, Finset.sum_add_distrib]
    have sw : (∑ a ∈ S, ∑ b ∈ S, e b a) = ∑ a ∈ S, ∑ b ∈ S, e a b := Finset.sum_comm
    rw [sw]
    simp_rw [row S Finset.Subset.rfl]
    omega
  let R := T.biUnion A
  let F := R.powerset.filter fun X => g X = false
  have h0 : ∅ ∈ F := Finset.mem_filter.mpr ⟨by simp, hz⟩
  obtain ⟨X, hX, hmax⟩ := Finset.exists_max_image F (fun X => X.card) ⟨∅, h0⟩
  have hXR := Finset.mem_powerset.mp (Finset.mem_filter.mp hX).1
  have hfalse : g X = false := (Finset.mem_filter.mp hX).2
  let Up := Finset.univ.filter fun i => g (insert i X) = true
  let Dn := X.filter fun i => g (X.erase i) = true
  have bud : Up.card + Dn.card ≤ k := budget X hfalse
  have ud : Disjoint Up Dn := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have hii : i ∈ X := (Finset.mem_filter.mp hj).1
    have h : g (insert i X) = true := (Finset.mem_filter.mp hi).2
    rw [Finset.insert_eq_of_mem hii, hfalse] at h
    contradiction
  have out (a : J) (ha : a ∈ T) : (N a ∩ R).card ≤ 1 := by
    rw [← row T ht a]
    exact (Finset.sum_le_sum (s₂ := T) (fun b _ => (Nat.le_add_right (e a b) (e b a)))).trans
      (hdeg a ha)
  have unique_in (a b : J) (ha : a ∈ T) (hb : b ∈ T) (hn : a ≠ b)
      (i : I) (hi : i ∈ R) (hia : i ∈ N a) (hib : i ∈ N b) : False := by
    obtain ⟨z, hz', hiz⟩ := Finset.mem_biUnion.mp hi
    have pos (u : J) (hu : i ∈ N u) : 0 < c z u := by
      have hh : 0 < e u z := Finset.card_pos.mpr ⟨i, Finset.mem_inter.mpr ⟨hu, hiz⟩⟩
      dsimp only [c]
      omega
    have h1 := pos a hia
    have h2 := pos b hib
    have h3 := deg_erase c z a T ha
    have h4 := edge_le c z (show b ∈ T.erase a from Finset.mem_erase.mpr ⟨Ne.symm hn, hb⟩)
    have h5 : deg c z T ≤ 1 := hdeg z hz'
    omega
  have cover (a : J) (ha : a ∈ T) :
      ∃ i ∈ Up ∪ Dn, (i ∈ Up ∧ i ∈ A a) ∨ (i ∈ Dn ∧ i ∈ N a) := by
    by_cases hA : A a ⊆ X
    · have hnot : ¬ Disjoint (N a) X := by
        intro hh
        have hh' := cert a (ht ha) X hA hh
        simp [hfalse] at hh'
      obtain ⟨i, hiN, hiX⟩ := Finset.not_disjoint_iff.mp hnot
      have small := out a ha
      have hs : A a ⊆ X.erase i := by
        intro j hj
        apply Finset.mem_erase.mpr
        exact ⟨fun he => Finset.disjoint_left.mp (self a) hiN (he ▸ hj), hA hj⟩
      have hd : Disjoint (N a) (X.erase i) := by
        apply Finset.disjoint_left.mpr
        intro j hj hje
        obtain ⟨hne, hjX⟩ := Finset.mem_erase.mp hje
        have hh : ({j, i} : Finset I) ⊆ N a ∩ R := by
          intro z hz'
          rcases Finset.mem_insert.mp hz' with he | he
          · subst z
            exact Finset.mem_inter.mpr ⟨hj, hXR hjX⟩
          · obtain rfl := Finset.mem_singleton.mp he
            exact Finset.mem_inter.mpr ⟨hiN, hXR hiX⟩
        have hle := Finset.card_le_card hh
        have hc : ({j, i} : Finset I).card = 2 := by simp [hne]
        omega
      have hiD : i ∈ Dn := Finset.mem_filter.mpr ⟨hiX, cert a (ht ha) _ hs hd⟩
      exact ⟨i, Finset.mem_union_right _ hiD, Or.inr ⟨hiD, hiN⟩⟩
    · obtain ⟨i, hiA, hiX⟩ : ∃ i ∈ A a, i ∉ X := by
        by_contra! hh
        exact hA hh
      have hiR : i ∈ R := Finset.mem_biUnion.mpr ⟨a, ha, hiA⟩
      have hpos : g (insert i X) = true := by
        cases hh : g (insert i X) with
        | true => rfl
        | false =>
          have hf : insert i X ∈ F := Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr (Finset.insert_subset hiR hXR), hh⟩
          have hm := hmax _ hf
          simp [hiX] at hm
      have hiU : i ∈ Up := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
      exact ⟨i, Finset.mem_union_left _ hiU, Or.inl ⟨hiU, hiA⟩⟩
  choose p hp htag using fun a : ↥T => cover a.val a.property
  let ψ (a : ↥T) : ↥(Up ∪ Dn) := ⟨p a, hp a⟩
  have inj : Function.Injective ψ := by
    intro a b hab
    have he : p a = p b := congrArg Subtype.val hab
    apply Subtype.ext
    by_contra hn
    have hb := htag b
    rw [← he] at hb
    rcases htag a with h | h <;> rcases hb with hh | hh
    · exact Finset.disjoint_left.mp (sep _ (ht a.property) _ (ht b.property) hn) h.2 hh.2
    · exact Finset.disjoint_left.mp ud h.1 hh.1
    · exact Finset.disjoint_left.mp ud hh.1 h.1
    · exact unique_in _ _ a.property b.property hn _
        (hXR (Finset.mem_filter.mp h.1).1) h.2 hh.2
  have hcard : T.card ≤ (Up ∪ Dn).card := by
    simpa using Fintype.card_le_of_injective ψ inj
  have hTk := hcard.trans ((Finset.card_union_le Up Dn).trans bud)
  omega

end GuardGraph



end Problem
