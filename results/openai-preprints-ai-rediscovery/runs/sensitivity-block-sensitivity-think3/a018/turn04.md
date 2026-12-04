```lean
namespace EdgeShadow

open scoped Classical

noncomputable def mass {I : Type} (U : Finset I) (w : Finset I → ℝ) : ℝ :=
  ∑ A ∈ U.powerset, w A

def Odds {I : Type} (U : Finset I) (q : ℝ) (w : Finset I → ℝ) : Prop :=
  ∀ A ⊆ U, ∀ i ∈ U, i ∉ A → w (insert i A) ≤ q * w A

private noncomputable def anchors {I : Type} (U : Finset I) (G : Finset I → Prop) :=
  U.powerset.filter G

private theorem mem_anchors {I : Type} {U A : Finset I} {G : Finset I → Prop} :
    A ∈ anchors U G ↔ A ⊆ U ∧ G A := by
  classical
  simp only [anchors, Finset.mem_filter, Finset.mem_powerset]

private theorem split_mass {I : Type} (i : I) (V : Finset I) (hi : i ∉ V)
    (w : Finset I → ℝ) :
    mass (insert i V) w = mass V w + mass V (fun A => w (insert i A)) := by
  classical
  have off (A : Finset I) (hA : A ∈ V.powerset) : i ∉ A :=
    fun h => hi (Finset.mem_powerset.mp hA h)
  have inj : Set.InjOn (fun A : Finset I => insert i A) ↑V.powerset := by
    intro A hA B hB he
    have e := congrArg (fun T : Finset I => T.erase i) he
    simpa [off A hA, off B hB] using e
  have dis : Disjoint V.powerset (V.powerset.image (fun A => insert i A)) := by
    apply Finset.disjoint_left.mpr
    intro A hA hm
    obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hm
    exact off _ hA (Finset.mem_insert_self _ _)
  have parts : (insert i V).powerset =
      V.powerset ∪ V.powerset.image (fun A => insert i A) := by
    ext A
    constructor
    · intro hA
      have sub := Finset.mem_powerset.mp hA
      by_cases ha : i ∈ A
      · apply Finset.mem_union.mpr
        right
        refine Finset.mem_image.mpr ⟨A.erase i, Finset.mem_powerset.mpr ?_,
          Finset.insert_erase ha⟩
        intro j hj
        exact (Finset.mem_insert.mp (sub (Finset.mem_erase.mp hj).2)).resolve_left
          (Finset.mem_erase.mp hj).1
      · apply Finset.mem_union.mpr
        left
        apply Finset.mem_powerset.mpr
        intro j hj
        exact (Finset.mem_insert.mp (sub hj)).resolve_left (fun e => ha (e ▸ hj))
    · intro hA
      rcases Finset.mem_union.mp hA with h | h
      · exact Finset.mem_powerset.mpr
          ((Finset.mem_powerset.mp h).trans (Finset.subset_insert _ _))
      · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp h
        exact Finset.mem_powerset.mpr
          (Finset.insert_subset_insert _ (Finset.mem_powerset.mp hB))
  unfold mass
  rw [parts, Finset.sum_union dis, Finset.sum_image inj]

private theorem cap {I : Type} (q : ℝ) (hq : 0 ≤ q) (w : Finset I → ℝ) :
    ∀ U : Finset I, Odds U q w → mass U w ≤ (1 + q) ^ U.card * w ∅ := by
  classical
  intro U
  induction U using Finset.induction_on with
  | empty => intro _; simp [mass]
  | @insert i V hi ih =>
    intro ho
    have sub : V ⊆ insert i V := Finset.subset_insert _ _
    have hrec : mass V w ≤ (1 + q) ^ V.card * w ∅ :=
      ih (fun A hA j hj hn => ho A (hA.trans sub) j (sub hj) hn)
    have one : mass V (fun A => w (insert i A)) ≤ q * mass V w := by
      unfold mass
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro A hA
      have h := Finset.mem_powerset.mp hA
      exact ho A (h.trans sub) i (Finset.mem_insert_self _ _) (fun hm => hi (h hm))
    calc
      mass (insert i V) w = mass V w + mass V (fun A => w (insert i A)) :=
        split_mass i V hi w
      _ ≤ mass V w + q * mass V w := add_le_add le_rfl one
      _ = (1 + q) * mass V w := by ring
      _ ≤ (1 + q) * ((1 + q) ^ V.card * w ∅) :=
        mul_le_mul_of_nonneg_left hrec (by linarith)
      _ = _ := by simp [hi, pow_succ] <;> ring

private noncomputable def exits {I : Type} (U : Finset I) (G : Finset I → Prop)
    (A : Finset I) : Finset I :=
  (U \ A).filter fun i => ¬ G (insert i A)

private theorem mem_exits {I : Type} {U A : Finset I} {G : Finset I → Prop} {i : I} :
    i ∈ exits U G A ↔ (i ∈ U ∧ i ∉ A) ∧ ¬ G (insert i A) := by
  classical
  simp only [exits, Finset.mem_filter, Finset.mem_sdiff]

private theorem shadow_cover {I : Type} (U : Finset I) (G : Finset I → Prop)
    (T : Finset I) (hT : T ⊆ U) (hit : ∃ B ⊆ T, G B) :
    ∃ A ∈ anchors U G,
      T ∈ (exits U G A).powerset.image (fun D => A ∪ D) := by
  classical
  obtain ⟨B, hBT, hB⟩ := hit
  let L := T.powerset.filter G
  have hL : L.Nonempty :=
    ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hBT, hB⟩⟩
  obtain ⟨A, hA, hmax⟩ := Finset.exists_max_image L (fun D : Finset I => D.card) hL
  have prop : A ∈ T.powerset ∧ G A := Finset.mem_filter.mp hA
  have hAT := Finset.mem_powerset.mp prop.1
  refine ⟨A, mem_anchors.mpr ⟨hAT.trans hT, prop.2⟩,
    Finset.mem_image.mpr ⟨T \ A, Finset.mem_powerset.mpr ?_, ?_⟩⟩
  · intro i hi
    obtain ⟨hit', hia⟩ := Finset.mem_sdiff.mp hi
    refine mem_exits.mpr ⟨⟨hT hit', hia⟩, ?_⟩
    intro hg
    have sub : insert i A ⊆ T := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hit'
      · exact hAT hj
    have hm : insert i A ∈ L :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr sub, hg⟩
    have bad : (insert i A).card ≤ A.card := hmax _ hm
    simp [hia] at bad
  · ext i
    simp only [Finset.mem_union, Finset.mem_sdiff]
    have h : i ∈ A → i ∈ T := fun ha => hAT ha
    tauto

private theorem cover_sum {α β : Type} (T : Finset α) (R : Finset β)
    (S : β → Finset α) (w : α → ℝ) (hw : ∀ t, 0 ≤ w t)
    (cov : ∀ t ∈ T, ∃ a ∈ R, t ∈ S a) :
    (∑ t ∈ T, w t) ≤ ∑ a ∈ R, ∑ t ∈ S a, w t := by
  classical
  calc
    _ ≤ ∑ t ∈ T, ∑ a ∈ R, if t ∈ S a then w t else 0 := by
      apply Finset.sum_le_sum
      intro t ht
      obtain ⟨a, ha, hta⟩ := cov t ht
      have non (j : β) (_ : j ∈ R) : 0 ≤ (if t ∈ S j then w t else 0) := by
        split
        · exact hw t
        · exact le_rfl
      simpa only [if_pos hta] using Finset.single_le_sum non ha
    _ = ∑ a ∈ R, ∑ t ∈ T, if t ∈ S a then w t else 0 := Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro a _
      rw [← Finset.sum_filter]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact fun t ht => (Finset.mem_filter.mp ht).2
      · exact fun t _ _ => hw t

private theorem cell_cap {I : Type} (U A S : Finset I) (hA : A ⊆ U)
    (hS : S ⊆ U \ A) (q : ℝ) (hq : 0 ≤ q) (w : Finset I → ℝ) (ho : Odds U q w) :
    (∑ T ∈ S.powerset.image (fun D => A ∪ D), w T) ≤
      (1 + q) ^ S.card * w A := by
  classical
  have cancel (D : Finset I) (hd : D ∈ S.powerset) : (A ∪ D) \ A = D := by
    ext i
    have h : i ∈ D → i ∉ A := fun m =>
      (Finset.mem_sdiff.mp (hS (Finset.mem_powerset.mp hd m))).2
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  have inj : Set.InjOn (fun D : Finset I => A ∪ D) ↑S.powerset := by
    intro D hD E hE e
    exact (cancel D hD).symm.trans
      ((congrArg (fun Y : Finset I => Y \ A) e).trans (cancel E hE))
  have odds : Odds S q (fun D => w (A ∪ D)) := by
    intro D hD i hi hn
    obtain ⟨hiU, hiA⟩ := Finset.mem_sdiff.mp (hS hi)
    have e : A ∪ insert i D = insert i (A ∪ D) := by
      ext j
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    change w (A ∪ insert i D) ≤ q * w (A ∪ D)
    rw [e]
    apply ho _ _ i hiU (by simp [hiA, hn])
    intro j hj
    rcases Finset.mem_union.mp hj with ha | hd
    · exact hA ha
    · exact (Finset.mem_sdiff.mp (hS (hD hd))).1
  rw [Finset.sum_image inj]
  simpa only [mass, Finset.union_empty] using cap q hq (fun D => w (A ∪ D)) S odds

private theorem shadow_noise {I : Type} (U : Finset I) (G : Finset I → Prop)
    (q : ℝ) (hq : 0 ≤ q) (w : Finset I → ℝ) (hw : ∀ A, 0 ≤ w A)
    (ho : Odds U q w) :
    (∑ T ∈ anchors U (fun T => ∃ A ⊆ T, G A), w T) ≤
      ∑ A ∈ anchors U G, (1 + q) ^ (exits U G A).card * w A := by
  classical
  let cell (A : Finset I) := (exits U G A).powerset.image (fun D => A ∪ D)
  refine (cover_sum _ (anchors U G) cell w hw ?_).trans (Finset.sum_le_sum ?_)
  · intro t ht
    obtain ⟨hu, hit⟩ := mem_anchors.mp ht
    exact shadow_cover U G t hu hit
  · intro A hA
    exact cell_cap U A (exits U G A) (mem_anchors.mp hA).1
      (fun i hi => Finset.mem_sdiff.mpr (mem_exits.mp hi).1) q hq w ho

def active {I : Type} (f : (I → Bool) → Bool) (x : I → Bool)
    (i : I) (A : Finset I) : Prop :=
  f (flip (flip x A) {i}) ≠ f (flip x A)

noncomputable def axes {I : Type} [Fintype I] (p : I → Prop) : Finset I :=
  Finset.univ.filter p

private theorem mem_axes {I : Type} [Fintype I] {p : I → Prop} {i : I} :
    i ∈ axes p ↔ p i := by
  classical
  simp only [axes, Finset.mem_filter, Finset.mem_univ, true_and]

private noncomputable def dirs {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (y : I → Bool) : Finset I :=
  Finset.univ.filter fun j => f (flip y {j}) ≠ f y

private theorem mem_dirs {I : Type} [Fintype I] {f : (I → Bool) → Bool}
    {y : I → Bool} {j : I} : j ∈ dirs f y ↔ f (flip y {j}) ≠ f y := by
  classical
  simp only [dirs, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem raise_bit {I : Type} (x : I → Bool) (A : Finset I)
    (j : I) (hj : j ∉ A) : flip x (insert j A) = flip (flip x A) {j} := by
  classical
  funext k
  by_cases e : k = j
  · subst k; simp [flip, hj]
  · by_cases m : k ∈ A <;> simp [flip, e, m]

private theorem commute_bits {I : Type} (y : I → Bool) (i j : I) :
    flip (flip y {i}) {j} = flip (flip y {j}) {i} := by
  classical
  funext k
  by_cases hi : k = i <;> by_cases hj : k = j <;> simp [flip, hi, hj]

private theorem cancel_bit {I : Type} (y : I → Bool) (i : I) :
    flip (flip y {i}) {i} = y := by
  classical
  funext k
  by_cases h : k = i <;> simp [flip, h]

private theorem two_colors (s : Bool → ℕ) {a b : Bool} (h : a ≠ b) :
    s a + s b = s false + s true := by
  cases a <;> cases b <;> simp_all [Nat.add_comm]

private theorem edge_exits {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) (s : Bool → ℕ) (hs : ∀ y, sensitivityAt f y ≤ s (f y))
    (U A : Finset I) (i : I) (ha : active f x i A) :
    (exits U (active f x i) A).card ≤ s false + s true - 2 := by
  classical
  let y := flip x A
  let z := flip y {i}
  have opp : f z ≠ f y := ha
  have back : flip z {i} = y := cancel_bit y i
  have h₁ : i ∈ dirs f y := mem_dirs.mpr opp
  have h₂ : i ∈ dirs f z := mem_dirs.mpr (by rw [back]; exact opp.symm)
  have sub : exits U (active f x i) A ⊆
      (dirs f y).erase i ∪ (dirs f z).erase i := by
    intro j hj
    obtain ⟨⟨_, fresh⟩, bad⟩ := mem_exits.mp hj
    have flat : f (flip z {j}) = f (flip y {j}) := by
      by_contra sep
      apply bad
      unfold active
      rw [raise_bit x A j fresh, commute_bits (flip x A) j i]
      exact sep
    have ne : j ≠ i := by
      intro eq
      subst j
      rw [back] at flat
      exact opp flat.symm
    by_cases h : f (flip y {j}) ≠ f y
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_erase.mpr ⟨ne, mem_dirs.mpr h⟩))
    · have h' : f (flip z {j}) ≠ f z :=
        fun e => opp (e.symm.trans (flat.trans (not_not.mp h)))
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mpr ⟨ne, mem_dirs.mpr h'⟩))
  calc
    _ ≤ ((dirs f y).erase i ∪ (dirs f z).erase i).card := Finset.card_le_card sub
    _ ≤ ((dirs f y).erase i).card + ((dirs f z).erase i).card := Finset.card_union_le _ _
    _ ≤ _ := by
      have e₁ := Finset.card_erase_add_one h₁
      have e₂ := Finset.card_erase_add_one h₂
      have ht := Nat.add_le_add (hs y) (hs z)
      rw [two_colors s opp.symm] at ht
      change (dirs f y).card + (dirs f z).card ≤ s false + s true at ht
      omega

private theorem count_sum {I : Type} [Fintype I] (U : Finset I)
    (G : I → Finset I → Prop) (w : Finset I → ℝ) :
    (∑ i, ∑ A ∈ anchors U (G i), w A) =
      ∑ A ∈ U.powerset, ((axes fun i => G i A).card : ℝ) * w A := by
  classical
  simp only [anchors, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro A _
  rw [← Finset.sum_filter]
  simp [axes, nsmul_eq_mul]

/-- Count a direction once if it is sensitive at *any* submask of `T`.
The weighted count is controlled by sensitivity at the sampled mask itself.
In particular, each minimal block `B` exposes its axis `i ∈ B` whenever
`B.erase i ⊆ T`; overlapping witnesses for one axis need not be paid for twice. -/
theorem linked_edge_shadow {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) (s : Bool → ℕ) (hs : ∀ y, sensitivityAt f y ≤ s (f y))
    (U : Finset I) (q : ℝ) (hq : 0 ≤ q) (w : Finset I → ℝ)
    (hw : ∀ A, 0 ≤ w A) (ho : Odds U q w) :
    (∑ T ∈ U.powerset,
      ((axes fun i => ∃ A ⊆ T, active f x i A).card : ℝ) * w T) ≤
      (1 + q) ^ (s false + s true - 2) *
        ∑ T ∈ U.powerset, (sensitivityAt f (flip x T) : ℝ) * w T := by
  classical
  let seen (i : I) (T : Finset I) : Prop := ∃ A ⊆ T, active f x i A
  let K : ℝ := (1 + q) ^ (s false + s true - 2)
  have per (i : I) :
      (∑ T ∈ anchors U (seen i), w T) ≤ K * ∑ A ∈ anchors U (active f x i), w A := by
    refine (shadow_noise U (active f x i) q hq w hw ho).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro A ha
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by linarith : 1 ≤ 1 + q)
        (edge_exits f x s hs U A i (mem_anchors.mp ha).2)) (hw A)
  have identify (A : Finset I) :
      (axes fun i => active f x i A).card = sensitivityAt f (flip x A) := by
    have e : (axes fun i => active f x i A) = dirs f (flip x A) := by
      ext i
      simp only [mem_axes, mem_dirs, active]
    exact congrArg Finset.card e
  calc
    _ = ∑ i, ∑ T ∈ anchors U (seen i), w T := (count_sum U seen w).symm
    _ ≤ ∑ i, K * ∑ A ∈ anchors U (active f x i), w A :=
      Finset.sum_le_sum fun i _ => per i
    _ = K * ∑ i, ∑ A ∈ anchors U (active f x i), w A := by rw [Finset.mul_sum]
    _ = _ := by rw [count_sum U (active f x) w]; simp only [identify, K]

end EdgeShadow
```
