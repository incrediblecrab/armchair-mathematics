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
theorem independent_certificates_le_sensitivityAt
    {I : Type} [Fintype I] (f : (I → Bool) → Bool) (x : I → Bool)
    (J : Finset (Finset I)) (cert : Finset I → Finset I)
    (hd : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → Disjoint A B)
    (hc : ∀ B ∈ J, ∀ y : I → Bool,
      (∀ i ∈ cert B, y i = flip x B i) → f y ≠ f x)
    (hind : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → Disjoint (cert A) B) :
    ∃ y : I → Bool, f y = f x ∧ J.card ≤ sensitivityAt f y := by
  classical
  let U := J.biUnion id
  let Z := U.powerset.filter fun S => f (flip x S) = f x
  have hflip0 : flip x ∅ = x := by
    funext i
    simp [flip]
  have hZ : (∅ : Finset I) ∈ Z :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by rw [hflip0]⟩
  obtain ⟨S, hSZ, hmax⟩ := Z.exists_max_image Finset.card ⟨∅, hZ⟩
  have hs : S ⊆ U ∧ f (flip x S) = f x := by simpa [Z] using hSZ
  have hmiss (B : {B // B ∈ J}) : ∃ i, i ∈ B.val ∧ i ∉ S := by
    by_contra! h
    apply hc B.val B.property (flip x S) ?_ hs.2
    intro i hi
    by_cases hib : i ∈ B.val
    · simp [flip, hib, h i hib]
    · have his : i ∉ S := by
        intro his
        have hiU : i ∈ J.biUnion id := hs.1 his
        obtain ⟨A, hA, hiA⟩ := Finset.mem_biUnion.mp hiU
        have hne : B.val ≠ A := by
          intro he
          exact hib (he.symm ▸ hiA)
        exact Finset.disjoint_left.mp (hind B.val B.property A hA hne) hi hiA
      simp [flip, hib, his]
  choose g hg hn using hmiss
  have hsing (i : I) (hiU : i ∈ U) (his : i ∉ S) :
      f (flip (flip x S) {i}) ≠ f (flip x S) := by
    have hiZ : insert i S ∉ Z := by
      intro hm
      have hle := hmax (insert i S) hm
      simp [his] at hle
    have hne : f (flip x (insert i S)) ≠ f x := by
      intro he
      exact hiZ (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset hiU hs.1), he⟩)
    have hflip : flip (flip x S) {i} = flip x (insert i S) := by
      funext k
      by_cases hk : k = i
      · subst k
        simp [flip, his]
      · simp [flip, hk]
    rwa [hflip, hs.2]
  let D : Finset I :=
    Finset.univ.filter fun i => f (flip (flip x S) {i}) ≠ f (flip x S)
  let F : ↥J → ↥D :=
    fun B => ⟨g B, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hsing _ (Finset.mem_biUnion.mpr ⟨B.val, B.property, hg B⟩) (hn B)⟩⟩
  have hF : Function.Injective F := by
    intro A B hab
    have he : g A = g B := congrArg Subtype.val hab
    by_contra hAB
    have hne : A.val ≠ B.val := fun h => hAB (Subtype.ext h)
    exact Finset.disjoint_left.mp (hd A.val A.property B.val B.property hne)
      (hg A) (he.symm ▸ hg B)
  refine ⟨flip x S, hs.2, ?_⟩
  change J.card ≤ D.card
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective F hF

open scoped BigOperators

theorem sc_sum_indicator {α : Type} (s : Finset α) (Q : α → Prop)
    [DecidablePred Q] :
    (∑ i ∈ s, if Q i then (1 : ℕ) else 0) = (s.filter Q).card := by
  rw [← Finset.sum_filter]
  simp

theorem sc_rejecting_charge {K T J : Type} [Fintype K] [DecidableEq J]
    (c : K → T) (B N : T → Finset J) (a b : J → ℕ) (p q : ℕ)
    (hpos : ∀ k, (B (c k)).Nonempty)
    (hsep : ∀ k l, c k ≠ c l →
      2 ≤ (N (c k) ∩ B (c l)).card + (N (c l) ∩ B (c k)).card)
    (hload : ∀ j, (Finset.univ.filter (fun k => j ∈ B (c k))).card ≤ a j * b j)
    (ha : ∀ k, ∀ j ∈ B (c k), a j ≤ p)
    (hb : ∀ k, ∀ j ∈ N (c k), b j ≤ p)
    (hrow : ∀ k, (∑ j ∈ B (c k), b j) + (∑ j ∈ N (c k), a j) ≤ q) :
    Fintype.card K ≤ p * q := by
  classical
  let e (k l : K) : ℕ := if c k = c l then 1 else 0
  let d (k l : K) : ℕ := (N (c k) ∩ B (c l)).card
  let R (k l : K) : ℕ := e k l + d k l
  have hp (k l : K) : 2 ≤ R k l + R l k := by
    by_cases h : c k = c l
    · simp only [R, e, if_pos h, if_pos h.symm]
      omega
    · have h' := hsep k l h
      change 2 ≤ d k l + d l k at h'
      simpa only [R, e, if_neg h, if_neg (Ne.symm h), zero_add] using h'
  have he (k : K) : (∑ l : K, e k l) ≤ p * ∑ j ∈ B (c k), b j := by
    obtain ⟨i, hi⟩ := hpos k
    calc
      (∑ l : K, e k l) = (Finset.univ.filter (fun l : K => c k = c l)).card :=
        sc_sum_indicator _ _
      _ ≤ (Finset.univ.filter (fun l : K => i ∈ B (c l))).card := by
        apply Finset.card_le_card
        intro l hl
        have hkl := (Finset.mem_filter.mp hl).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkl ▸ hi⟩
      _ ≤ a i * b i := hload i
      _ ≤ p * ∑ j ∈ B (c k), b j :=
        Nat.mul_le_mul (ha k i hi) (Finset.single_le_sum (fun j _ => Nat.zero_le (b j)) hi)
  have hd (k l : K) :
      d k l = ∑ j ∈ N (c k), if j ∈ B (c l) then 1 else 0 := by
    rw [sc_sum_indicator]
    apply congrArg Finset.card
    ext j
    simp
  have hc (k : K) : (∑ l : K, d k l) ≤ p * ∑ j ∈ N (c k), a j := by
    calc
      (∑ l : K, d k l) =
          ∑ l : K, ∑ j ∈ N (c k), if j ∈ B (c l) then 1 else 0 :=
        Finset.sum_congr rfl fun l _ => hd k l
      _ = ∑ j ∈ N (c k), ∑ l : K, if j ∈ B (c l) then 1 else 0 :=
        Finset.sum_comm
      _ ≤ ∑ j ∈ N (c k), a j * p := by
        apply Finset.sum_le_sum
        intro j hj
        rw [sc_sum_indicator]
        exact (hload j).trans (Nat.mul_le_mul_left _ (hb k j hj))
      _ = p * ∑ j ∈ N (c k), a j := by rw [← Finset.sum_mul, Nat.mul_comm]
  have hr (k : K) : (∑ l : K, R k l) ≤ p * q := by
    change (∑ l : K, (e k l + d k l)) ≤ _
    rw [Finset.sum_add_distrib]
    exact (add_le_add (he k) (hc k)).trans
      (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left p (hrow k))
  have htotal :
      (∑ k : K, ∑ l : K, (2 : ℕ)) ≤ ∑ k : K, ∑ l : K, (R k l + R l k) :=
    Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hp k l
  have hswap : (∑ k : K, ∑ l : K, R l k) = ∑ k : K, ∑ l : K, R k l :=
    Finset.sum_comm
  simp only [Finset.sum_add_distrib] at htotal
  rw [hswap] at htotal
  have hu : (∑ k : K, ∑ l : K, R k l) ≤ ∑ _k : K, p * q :=
    Finset.sum_le_sum fun k _ => hr k
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at htotal hu
  by_contra! h
  have hlt := Nat.mul_lt_mul_of_pos_left h (by omega : 0 < Fintype.card K)
  nlinarith only [htotal, hu, hlt]

theorem sc_accepting_charge {K J : Type} [Fintype K] [DecidableEq J]
    (C : K → Finset J) (A : Finset J) (w v : J → ℕ) (p q : ℕ)
    (hit : ∀ k, ∃ j ∈ A, j ∈ C k)
    (load : ∀ j ∈ A, (Finset.univ.filter (fun k => j ∈ C k)).card ≤ w j * v j)
    (neighbor : ∀ j ∈ A, v j ≤ p) (row : (∑ j ∈ A, w j) ≤ q) :
    Fintype.card K ≤ p * q := by
  classical
  let cost (k : K) (j : J) : ℕ := if j ∈ C k then 1 else 0
  have hone (k : K) : 1 ≤ ∑ j ∈ A, cost k j := by
    obtain ⟨i, hi, hci⟩ := hit k
    calc
      1 = cost k i := by simp [cost, hci]
      _ ≤ ∑ j ∈ A, cost k j := Finset.single_le_sum (fun j _ => Nat.zero_le _) hi
  calc
    Fintype.card K = ∑ _k : K, 1 := by simp
    _ ≤ ∑ k : K, ∑ j ∈ A, cost k j := Finset.sum_le_sum fun k _ => hone k
    _ = ∑ j ∈ A, ∑ k : K, cost k j := Finset.sum_comm
    _ ≤ ∑ j ∈ A, w j * p := by
      apply Finset.sum_le_sum
      intro j hj
      have hc : (∑ k : K, cost k j) = (Finset.univ.filter (fun k => j ∈ C k)).card :=
        sc_sum_indicator _ _
      rw [hc]
      exact (load j hj).trans (Nat.mul_le_mul_left _ (neighbor j hj))
    _ = p * ∑ j ∈ A, w j := by rw [← Finset.sum_mul, Nat.mul_comm]
    _ ≤ p * q := Nat.mul_le_mul_left _ row

noncomputable def scFiber {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (b : Bool) : ℕ :=
  (Finset.univ.filter fun x => f x = b).sup (sensitivityAt f)

theorem sc_le_fiber {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) :
    sensitivityAt f x ≤ scFiber f (f x) := by
  classical
  exact Finset.le_sup (f := sensitivityAt f) (Finset.mem_filter.mpr
    ⟨Finset.mem_univ x, rfl⟩)

theorem sc_fiber_attain {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (b : Bool) (hb : ∃ x, f x = b) :
    ∃ y, f y = b ∧ scFiber f b ≤ sensitivityAt f y := by
  classical
  let S := Finset.univ.filter fun x => f x = b
  obtain ⟨x, hx⟩ := hb
  have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
  obtain ⟨y, hy, hm⟩ := S.exists_max_image (sensitivityAt f) ⟨x, hxS⟩
  exact ⟨y, (Finset.mem_filter.mp hy).2, Finset.sup_le hm⟩

def scWord {J : Type} {I : J → Type}
    (child : (j : J) → (I j → Bool) → Bool) (x : Sigma I → Bool) : J → Bool :=
  fun j => child j (fun i => x ⟨j, i⟩)

def scComp {J : Type} {I : J → Type} (g : (J → Bool) → Bool)
    (child : (j : J) → (I j → Bool) → Bool) (x : Sigma I → Bool) : Bool :=
  g (scWord child x)

theorem sc_bool {x y : Bool} (h : x ≠ y) : x = !y := by
  cases x <;> cases y <;> simp_all

theorem sc_flip_word {J : Type} {I : J → Type}
    (child : (j : J) → (I j → Bool) → Bool) (x : Sigma I → Bool)
    (j : J) (i : I j)
    (h : child j (flip (fun k => x ⟨j,k⟩) {i}) ≠ child j (fun k => x ⟨j,k⟩)) :
    scWord child (flip x {⟨j,i⟩}) = flip (scWord child x) {j} := by
  classical
  funext l
  by_cases he : l = j
  · subst l
    have hr : (fun k : I j => flip x {⟨j,i⟩} ⟨j,k⟩) =
        flip (fun k => x ⟨j,k⟩) {i} := by
      funext k
      simp [flip]
    change child j _ = _
    rw [hr]
    simpa [flip, scWord] using sc_bool h
  · have hr : (fun k : I l => flip x {⟨j,i⟩} ⟨l,k⟩) =
        (fun k => x ⟨l,k⟩) := by
      funext k
      have hh : (Sigma.mk l k : Sigma I) ≠ ⟨j,i⟩ :=
        fun e => he (congrArg Sigma.fst e)
      simp [flip, hh]
    change child l _ = _
    rw [hr]
    simp [flip, he, scWord]

noncomputable def scDirs {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : Finset I :=
  Finset.univ.filter fun i => f (flip x {i}) ≠ f x

theorem sc_row {J : Type} [Fintype J] {I : J → Type} [∀ j, Fintype (I j)]
    (g : (J → Bool) → Bool) (child : (j : J) → (I j → Bool) → Bool)
    (u : J → Bool) (hu : ∀ j, ∃ z, child j z = u j)
    (A : Finset J) (hA : ∀ j ∈ A, g (flip u {j}) ≠ g u) :
    (∑ j ∈ A, scFiber (child j) (u j)) ≤ scFiber (scComp g child) (g u) := by
  classical
  choose y hy hm using fun j => sc_fiber_attain (child j) (u j) (hu j)
  let X : Sigma I → Bool := fun p => y p.1 p.2
  have hX : scWord child X = u := funext hy
  have hFX : scComp g child X = g u := congrArg g hX
  calc
    (∑ j ∈ A, scFiber (child j) (u j)) ≤
        ∑ j ∈ A, (scDirs (child j) (y j)).card :=
      Finset.sum_le_sum fun j _ => hm j
    _ = (A.sigma fun j => scDirs (child j) (y j)).card := by rw [Finset.card_sigma]
    _ ≤ (scDirs (scComp g child) X).card := by
      apply Finset.card_le_card
      rintro ⟨j,i⟩ hji
      obtain ⟨hj, hi⟩ := Finset.mem_sigma.mp hji
      have hi' : child j (flip (y j) {i}) ≠ child j (y j) :=
        (Finset.mem_filter.mp hi).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      change g (scWord child (flip X {⟨j,i⟩})) ≠ g (scWord child X)
      simpa only [sc_flip_word child X j i hi', hX] using
        (show g (flip u {j}) ≠ g u from hA j hj)
    _ ≤ scFiber (scComp g child) (g u) := by
      rw [← hFX]
      exact sc_le_fiber _ _

theorem sc_projection_load {K J : Type} {I : J → Type} [∀ j, Fintype (I j)]
    (D : K → Finset (Sigma I)) (hd : ∀ k l, k ≠ l → Disjoint (D k) (D l))
    (x : Sigma I → Bool) (j : J) (f : (I j → Bool) → Bool) (S : Finset K)
    (hs : ∀ k ∈ S, f (fun i => flip x (D k) ⟨j,i⟩) ≠ f (fun i => x ⟨j,i⟩)) :
    S.card ≤ blockSensitivityAt f (fun i => x ⟨j,i⟩) := by
  classical
  let row : I j → Bool := fun i => x ⟨j,i⟩
  let proj (k : K) : Finset (I j) :=
    Finset.univ.filter fun i => (Sigma.mk j i) ∈ D k
  have hflip (k : K) :
      flip row (proj k) = (fun i => flip x (D k) ⟨j,i⟩) := by
    funext i
    simp [flip, row, proj]
  have hchg (k : K) (hk : k ∈ S) : f (flip row (proj k)) ≠ f row := by
    rw [hflip]
    exact hs k hk
  have hne (k : K) (hk : k ∈ S) : (proj k).Nonempty := by
    by_contra hn
    have hz : proj k = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    have he : flip row (proj k) = row := by
      funext i
      simp [hz, flip]
    exact hchg k hk (congrArg f he)
  have hdis (k l : K) (hn : k ≠ l) : Disjoint (proj k) (proj l) := by
    apply Finset.disjoint_left.mpr
    intro i hi hi'
    exact Finset.disjoint_left.mp (hd k l hn) (Finset.mem_filter.mp hi).2
      (Finset.mem_filter.mp hi').2
  have hinj : Set.InjOn proj (↑S : Set K) := by
    intro k hk l _ he
    by_contra hn
    obtain ⟨i, hi⟩ := hne k hk
    exact Finset.disjoint_left.mp (hdis k l hn) hi (he ▸ hi)
  let A := S.image proj
  have hA : (∀ U ∈ A, ∀ V ∈ A, U ≠ V → Disjoint U V) ∧
      (∀ U ∈ A, U.Nonempty ∧ f (flip row U) ≠ f row) := by
    constructor
    · intro U hU V hV hUV
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hU
      obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hV
      exact hdis k l (fun e => hUV (congrArg proj e))
    · intro U hU
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hU
      exact ⟨hne k hk, hchg k hk⟩
  change S.card ≤ blockSensitivityAt f row
  have hcard : A.card = S.card := Finset.card_image_of_injOn hinj
  rw [← hcard]
  unfold blockSensitivityAt
  exact le_trans (by simp only [if_pos hA]; exact le_rfl)
    (Finset.le_sup (b := A) (Finset.mem_univ _))

structure ScCubes {J : Type} (T : Type) (g : (J → Bool) → Bool) (v : Bool) where
  fixed : T → Finset J
  val : T → J → Bool
  cover : ∀ z, g z = v ↔ ∃ t, ∀ j ∈ fixed t, z j = val t j
  separated : ∀ t s, t ≠ s →
    2 ≤ ((fixed t ∩ fixed s).filter fun j => val t j ≠ val s j).card

def ScReach {J : Type} (u : J → Bool) (V : Finset J) (z : J → Bool) : Prop :=
  ∀ j, j ∉ V → z j = u j

theorem sc_cube_boundary {J T : Type} {g : (J → Bool) → Bool} {v : Bool}
    (c : ScCubes T g v) (t : T) (z : J → Bool)
    (hz : ∀ j ∈ c.fixed t, z j = c.val t j) (i : J) (hi : i ∈ c.fixed t) :
    g (flip z {i}) ≠ v := by
  classical
  intro he
  obtain ⟨s, hs⟩ := (c.cover _).mp he
  by_cases h : t = s
  · subst s
    have hh := hs i hi
    simp [flip, ← hz i hi] at hh
  · have hsub :
        ((c.fixed t ∩ c.fixed s).filter fun j => c.val t j ≠ c.val s j) ⊆ {i} := by
      intro j hj
      obtain ⟨hm, hne⟩ := Finset.mem_filter.mp hj
      obtain ⟨hjt, hjs⟩ := Finset.mem_inter.mp hm
      by_cases hji : j = i
      · simpa using hji
      · have hh : z j = c.val s j := by simpa [flip, hji] using hs j hjs
        exact False.elim (hne ((hz j hjt).symm.trans hh))
    have hle := Finset.card_le_card hsub
    have hge := c.separated t s h
    simp only [Finset.card_singleton] at hle
    omega

theorem sc_cube_budget {J T : Type} {g : (J → Bool) → Bool} {v : Bool}
    (c : ScCubes T g v) (u : J → Bool) (V : Finset J)
    (w : J → Bool → ℕ) (p : Bool → ℕ)
    (budget : ∀ z, ScReach u V z → ∀ A : Finset J,
      (∀ j ∈ A, g (flip z {j}) ≠ g z) → (∑ j ∈ A, w j (z j)) ≤ p (g z))
    (t : T) (z : J → Bool) (hz : ScReach u V z)
    (ht : ∀ j ∈ c.fixed t, z j = c.val t j) :
    (∑ j ∈ c.fixed t ∩ V, w j (c.val t j)) ≤ p v ∧
      ∀ i ∈ c.fixed t ∩ V, w i (!(c.val t i)) ≤ p (!v) := by
  classical
  have hgz : g z = v := (c.cover z).mpr ⟨t, ht⟩
  have hdir (i : J) (hi : i ∈ c.fixed t) : g (flip z {i}) ≠ g z := by
    rw [hgz]
    exact sc_cube_boundary c t z ht i hi
  constructor
  · calc
      (∑ j ∈ c.fixed t ∩ V, w j (c.val t j)) =
          ∑ j ∈ c.fixed t ∩ V, w j (z j) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [ht j (Finset.mem_inter.mp hj).1]
      _ ≤ p (g z) := budget z hz _ fun i hi => hdir i (Finset.mem_inter.mp hi).1
      _ = p v := congrArg p hgz
  · intro i hi
    obtain ⟨hif, hiV⟩ := Finset.mem_inter.mp hi
    have hy : ScReach u V (flip z {i}) := by
      intro j hj
      have hji : j ≠ i := fun e => hj (e ▸ hiV)
      simpa [flip, hji] using hz j hj
    have hback : flip (flip z {i}) {i} = z := by
      funext j
      by_cases h : j = i <;> simp [flip, h]
    have hval := sc_bool (sc_cube_boundary c t z ht i hif)
    have hb := budget (flip z {i}) hy {i} (by
      intro j hj
      have hji : j = i := Finset.mem_singleton.mp hj
      subst j
      rw [hback]
      exact (hdir i hif).symm)
    simpa [flip, ht i hif, hval] using hb

set_option maxHeartbeats 1500000 in
theorem sc_cube_count {K J T : Type} [Fintype K] [Fintype J]
    {g : (J → Bool) → Bool} {v : Bool} (c : ScCubes T g v)
    (u : J → Bool) (V : Finset J) (z : K → J → Bool)
    (hz : ∀ k, ScReach u V (z k)) (he : ∀ k, g (z k) ≠ g u)
    (w : J → Bool → ℕ) (p : Bool → ℕ)
    (budget : ∀ y, ScReach u V y → ∀ A : Finset J,
      (∀ j ∈ A, g (flip y {j}) ≠ g y) → (∑ j ∈ A, w j (y j)) ≤ p (g y))
    (load : ∀ j, (Finset.univ.filter fun k => z k j ≠ u j).card ≤
      w j (u j) * w j (!(u j))) :
    Fintype.card K ≤ p (!v) * p v := by
  classical
  by_cases hu : g u = v
  · obtain ⟨t, ht⟩ := (c.cover u).mp hu
    have hb := sc_cube_budget c u V w p budget t u (fun _ _ => rfl) ht
    let C (k : K) := Finset.univ.filter fun j => z k j ≠ u j
    apply sc_accepting_charge C (c.fixed t ∩ V) (fun j => w j (u j))
      (fun j => w j (!(u j))) (p (!v)) (p v)
    · intro k
      by_contra h
      apply he k
      rw [hu]
      apply (c.cover _).mpr
      refine ⟨t, ?_⟩
      intro j hj
      by_cases hV : j ∈ V
      · have hnot : j ∉ C k := fun e => h ⟨j, Finset.mem_inter.mpr ⟨hj,hV⟩, e⟩
        have heq : z k j = u j := by simpa [C] using hnot
        exact heq.trans (ht j hj)
      · exact (hz k j hV).trans (ht j hj)
    · intro j _
      simpa [C] using load j
    · intro j hj
      rw [ht j (Finset.mem_inter.mp hj).1]
      exact hb.2 j hj
    · calc
        _ = ∑ j ∈ c.fixed t ∩ V, w j (c.val t j) :=
          Finset.sum_congr rfl fun j hj => congrArg (w j) (ht j (Finset.mem_inter.mp hj).1)
        _ ≤ _ := hb.1
  · have hval (k : K) : g (z k) = v := by
      simpa [sc_bool hu] using sc_bool (he k)
    choose t ht using fun k => (c.cover (z k)).mp (hval k)
    let F (s : T) := c.fixed s ∩ V
    let B (s : T) := (F s).filter fun j => c.val s j ≠ u j
    let N (s : T) := (F s).filter fun j => c.val s j = u j
    have hbud (k : K) := sc_cube_budget c u V w p budget (t k) (z k) (hz k) (ht k)
    apply sc_rejecting_charge t B N (fun j => w j (u j)) (fun j => w j (!(u j)))
      (p (!v)) (p v)
    · intro k
      by_contra h
      apply hu
      apply (c.cover u).mpr
      refine ⟨t k, ?_⟩
      intro j hj
      by_cases hV : j ∈ V
      · by_contra hn
        exact h ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hj,hV⟩, Ne.symm hn⟩⟩
      · exact (hz k j hV).symm.trans (ht k j hj)
    · intro k l hkl
      have hs :
          ((c.fixed (t k) ∩ c.fixed (t l)).filter fun j => c.val (t k) j ≠ c.val (t l) j) ⊆
            (N (t k) ∩ B (t l)) ∪ (N (t l) ∩ B (t k)) := by
        intro j hj
        obtain ⟨hfix, hn⟩ := Finset.mem_filter.mp hj
        obtain ⟨hk, hl⟩ := Finset.mem_inter.mp hfix
        have hvj : j ∈ V := by
          by_contra h
          exact hn (((ht k j hk).symm.trans (hz k j h)).trans
            ((hz l j h).symm.trans (ht l j hl)))
        have hkF : j ∈ F (t k) := Finset.mem_inter.mpr ⟨hk,hvj⟩
        have hlF : j ∈ F (t l) := Finset.mem_inter.mpr ⟨hl,hvj⟩
        by_cases h : c.val (t k) j = u j
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
            ⟨Finset.mem_filter.mpr ⟨hkF,h⟩,
             Finset.mem_filter.mpr ⟨hlF,fun e => hn (h.trans e.symm)⟩⟩)
        · have hlv : c.val (t l) j = u j := by
            by_contra hlv
            exact hn ((sc_bool h).trans (sc_bool hlv).symm)
          exact Finset.mem_union_right _ (Finset.mem_inter.mpr
            ⟨Finset.mem_filter.mpr ⟨hlF,hlv⟩, Finset.mem_filter.mpr ⟨hkF,h⟩⟩)
      exact (c.separated _ _ hkl).trans
        ((Finset.card_le_card hs).trans (Finset.card_union_le _ _))
    · intro j
      refine le_trans (Finset.card_le_card ?_) (load j)
      intro k hk
      have hb : j ∈ B (t k) := (Finset.mem_filter.mp hk).2
      obtain ⟨hf,hn⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e =>
        hn ((ht k j (Finset.mem_inter.mp hf).1).symm.trans e)⟩
    · intro k j hj
      obtain ⟨hf,hn⟩ := Finset.mem_filter.mp hj
      simpa [sc_bool hn] using (hbud k).2 j hf
    · intro k j hj
      obtain ⟨hf,heq⟩ := Finset.mem_filter.mp hj
      simpa [heq] using (hbud k).2 j hf
    · intro k
      have hd : Disjoint (B (t k)) (N (t k)) := Finset.disjoint_left.mpr
        fun _ h₁ h₂ => (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
      have hU : B (t k) ∪ N (t k) = F (t k) := by
        ext j
        simp only [B, N, Finset.mem_union, Finset.mem_filter]
        tauto
      calc
        _ = (∑ j ∈ B (t k), w j (c.val (t k) j)) +
              ∑ j ∈ N (t k), w j (c.val (t k) j) := by
          apply congrArg₂ (· + ·)
          · apply Finset.sum_congr rfl
            intro j hj
            rw [sc_bool (Finset.mem_filter.mp hj).2]
          · apply Finset.sum_congr rfl
            intro j hj
            rw [(Finset.mem_filter.mp hj).2]
        _ = ∑ j ∈ F (t k), w j (c.val (t k) j) := by
          rw [← Finset.sum_union hd, hU]
        _ ≤ _ := (hbud k).1

def ScProduct {I : Type} [Fintype I] (f : (I → Bool) → Bool) : Prop :=
  ∀ x, blockSensitivityAt f x ≤ scFiber f false * scFiber f true

set_option maxHeartbeats 1500000 in
theorem sc_cube_closed {J T : Type} [Fintype J] {I : J → Type} [∀ j, Fintype (I j)]
    (g : (J → Bool) → Bool) (v : Bool) (c : ScCubes T g v)
    (child : (j : J) → (I j → Bool) → Bool) (hc : ∀ j, ScProduct (child j)) :
    ScProduct (scComp g child) := by
  classical
  intro x
  let u := scWord child x
  let V := Finset.univ.filter fun j => ∃ y, child j y ≠ u j
  let w (j : J) := scFiber (child j)
  let p := scFiber (scComp g child)
  have bu (y : J → Bool) (hy : ScReach u V y) (A : Finset J)
      (hA : ∀ j ∈ A, g (flip y {j}) ≠ g y) :
      (∑ j ∈ A, w j (y j)) ≤ p (g y) := by
    apply sc_row g child y ?_ A hA
    intro j
    by_cases hj : y j = u j
    · exact ⟨fun i => x ⟨j,i⟩, hj.symm⟩
    · have hV : j ∈ V := by
        by_contra hn
        exact hj (hy j hn)
      obtain ⟨r,hr⟩ := (Finset.mem_filter.mp hV).2
      exact ⟨r,(sc_bool hr).trans (sc_bool hj).symm⟩
  unfold blockSensitivityAt
  apply Finset.sup_le
  intro D _
  split_ifs with h
  · let z (k : ↥D) := scWord child (flip x k.val)
    have hz (k : ↥D) : ScReach u V (z k) := by
      intro j hj
      by_contra hn
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨fun i => flip x k.val ⟨j,i⟩, hn⟩⟩)
    have he (k : ↥D) : g (z k) ≠ g u := (h.2 k.val k.property).2
    have load (j : J) : (Finset.univ.filter fun k : ↥D => z k j ≠ u j).card ≤
        w j (u j) * w j (!(u j)) := by
      let S := Finset.univ.filter fun k : ↥D => z k j ≠ u j
      have hp := sc_projection_load (fun k : ↥D => k.val)
        (fun k l hkl => h.1 _ k.property _ l.property (fun e => hkl (Subtype.ext e)))
        x j (child j) S (fun k hk => (Finset.mem_filter.mp hk).2)
      refine hp.trans ((hc j (fun i => x ⟨j,i⟩)).trans_eq ?_)
      cases hbit : u j <;> simp [w, Nat.mul_comm]
    calc
      D.card = Fintype.card ↥D := (Fintype.card_coe _).symm
      _ ≤ p (!v) * p v := sc_cube_count c u V z hz he w p bu load
      _ = p false * p true := by cases v <;> simp [Nat.mul_comm]
  · exact Nat.zero_le _

theorem sc_product_square {I : Type} [Fintype I]
    {f : (I → Bool) → Bool} (h : ScProduct f) :
    blockSensitivity f ≤ sensitivity f ^ 2 := by
  classical
  have hb (b : Bool) : scFiber f b ≤ sensitivity f := by
    apply Finset.sup_le
    intro x _
    exact Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ x)
  apply Finset.sup_le
  intro x _
  simpa only [pow_two] using (h x).trans (Nat.mul_le_mul (hb false) (hb true))

theorem sc_leaf_product {I : Type} [Fintype I] (i : I) :
    ScProduct (fun x : I → Bool => x i) := by
  classical
  let f := fun x : I → Bool => x i
  have hb (b : Bool) : 1 ≤ scFiber f b := by
    let x : I → Bool := fun _ => b
    have hi : i ∈ scDirs f x := by simp [scDirs, f, flip, x]
    exact (Finset.card_pos.mpr ⟨i,hi⟩).trans (sc_le_fiber f x)
  change ScProduct f
  intro x
  apply Finset.sup_le
  intro D _
  split_ifs with h
  · have hi (B : Finset I) (hB : B ∈ D) : i ∈ B := by
      by_contra hn
      have hh := (h.2 B hB).2
      simp [f, flip, hn] at hh
    have hs : D.card ≤ 1 := Finset.card_le_one.mpr (by
      intro A hA B hB
      by_contra hn
      exact Finset.disjoint_left.mp (h.1 A hA B hB hn) (hi A hA) (hi B hB))
    exact hs.trans (by simpa using Nat.mul_le_mul (hb false) (hb true))
  · exact Nat.zero_le _

inductive ScFormula : {I : Type} → [Fintype I] → ((I → Bool) → Bool) → Prop where
  | leaf {I : Type} [Fintype I] (i : I) : ScFormula (fun x : I → Bool => x i)
  | node {J T : Type} [Fintype J] {I : J → Type} [∀ j, Fintype (I j)]
      (g : (J → Bool) → Bool) (v : Bool) (c : ScCubes T g v)
      (child : (j : J) → (I j → Bool) → Bool) (children : ∀ j, ScFormula (child j)) :
      ScFormula (scComp g child)

theorem sc_formula_product {I : Type} [Fintype I] {f : (I → Bool) → Bool}
    (h : ScFormula f) : ScProduct f := by
  induction h with
  | leaf i => exact sc_leaf_product i
  | node g v c child children ih => exact sc_cube_closed g v c child ih

theorem sc_formula_square {I : Type} [Fintype I] {f : (I → Bool) → Bool}
    (h : ScFormula f) : blockSensitivity f ≤ sensitivity f ^ 2 :=
  sc_product_square (sc_formula_product h)



end Problem
