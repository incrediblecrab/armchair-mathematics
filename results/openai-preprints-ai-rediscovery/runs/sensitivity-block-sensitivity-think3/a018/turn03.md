```lean
namespace HereditaryNoise

open scoped Classical

noncomputable def mass {I : Type} (U : Finset I) (w : Finset I → ℝ) : ℝ :=
  ∑ A ∈ U.powerset, w A

def Odds {I : Type} (U : Finset I) (q : ℝ) (w : Finset I → ℝ) : Prop :=
  ∀ A ⊆ U, ∀ i ∈ U, i ∉ A → w (insert i A) ≤ q * w A

noncomputable def kept {I : Type} (f : (I → Bool) → Bool) (c : Bool)
    (x : I → Bool) (w : Finset I → ℝ) (A : Finset I) : ℝ :=
  if f (flip x A) = c then w A else 0

noncomputable def anchors {I : Type} (U : Finset I) (G : Finset I → Prop) :
    Finset (Finset I) :=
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

noncomputable def exits {I : Type} (U : Finset I) (G : Finset I → Prop)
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

theorem shadow_noise {I : Type} (U : Finset I) (G : Finset I → Prop)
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

/-- An upward event generated by masks of color `c` retains a fraction
`(1+q)⁻ˢ` of its own mass in that color. In particular the generators can
be any family of sensitive blocks, without paying for overlap of their cones. -/
theorem witnessed_noise {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (c : Bool) (s : ℕ) (hs : ∀ y, f y = c → sensitivityAt f y ≤ s)
    (q : ℝ) (hq : 0 ≤ q) (U : Finset I) (x : I → Bool)
    (w : Finset I → ℝ) (hw : ∀ A, 0 ≤ w A) (ho : Odds U q w)
    (H : Finset I → Prop) (upward : ∀ A i, H A → H (insert i A))
    (seeds : ∀ T ⊆ U, H T → ∃ A ⊆ T, H A ∧ f (flip x A) = c) :
    (∑ T ∈ anchors U H, w T) ≤
      (1 + q) ^ s * ∑ A ∈ anchors U (fun A => H A ∧ f (flip x A) = c), w A := by
  classical
  let G (A : Finset I) : Prop := H A ∧ f (flip x A) = c
  have sub : anchors U H ⊆ anchors U (fun T => ∃ A ⊆ T, G A) := by
    intro T ht
    obtain ⟨hTU, hH⟩ := mem_anchors.mp ht
    exact mem_anchors.mpr ⟨hTU, seeds T hTU hH⟩
  have bound (A : Finset I) (hA : A ∈ anchors U G) : (exits U G A).card ≤ s := by
    obtain ⟨hH, hc⟩ : H A ∧ f (flip x A) = c := (mem_anchors.mp hA).2
    refine le_trans ?_ (hs (flip x A) hc)
    unfold sensitivityAt
    apply Finset.card_le_card
    intro i hi
    obtain ⟨⟨_, hn⟩, bad⟩ := mem_exits.mp hi
    have e : flip (flip x A) {i} = flip x (insert i A) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [flip, hn]
      · by_cases hm : j ∈ A <;> simp [flip, hj, hm]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [e]
    exact fun he => bad ⟨upward A i hH, he.trans hc⟩
  calc
    _ ≤ ∑ T ∈ anchors U (fun T => ∃ A ⊆ T, G A), w T :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun t _ _ => hw t)
    _ ≤ ∑ A ∈ anchors U G, (1 + q) ^ (exits U G A).card * w A :=
      shadow_noise U G q hq w hw ho
    _ ≤ ∑ A ∈ anchors U G, (1 + q) ^ s * w A := by
      apply Finset.sum_le_sum
      intro A hA
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by linarith : 1 ≤ 1 + q) (bound A hA)) (hw A)
    _ = _ := by rw [Finset.mul_sum]

theorem hereditary_noise {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (c : Bool) (s : ℕ) (hs : ∀ y, f y = c → sensitivityAt f y ≤ s)
    (q : ℝ) (hq : 0 ≤ q) (U : Finset I) (x : I → Bool) (hx : f x = c)
    (w : Finset I → ℝ) (hw : ∀ A, 0 ≤ w A) (ho : Odds U q w) :
    mass U w ≤ (1 + q) ^ s * mass U (kept f c x w) := by
  classical
  let H : Finset I → Prop := fun _ => True
  have fe : flip x (∅ : Finset I) = x := by
    funext j
    simp [flip]
  have g0 : f (flip x (∅ : Finset I)) = c := fe ▸ hx
  have b := witnessed_noise f c s hs q hq U x w hw ho H (fun _ _ _ => trivial)
    (fun _ _ _ => ⟨∅, Finset.empty_subset _, trivial, g0⟩)
  have eL : anchors U H = U.powerset := by
    ext A
    rw [mem_anchors, Finset.mem_powerset]
    exact ⟨And.left, fun h => ⟨h, trivial⟩⟩
  have eR : (∑ A ∈ anchors U (fun A => H A ∧ f (flip x A) = c), w A) =
      mass U (kept f c x w) := by
    unfold anchors mass
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro A _
    by_cases h : f (flip x A) = c <;> simp [H, kept, h]
  rw [eL, eR] at b
  exact b

end HereditaryNoise
```
