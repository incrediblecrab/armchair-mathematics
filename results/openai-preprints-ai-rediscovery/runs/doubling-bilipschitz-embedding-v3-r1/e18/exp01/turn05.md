```lean
namespace ClusterChart

variable {E : Type*} [MetricSpace E]

def Gap (L : ℝ) (X A : Finset E) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ z ∈ X, z ∉ A →
    L * dist a b ≤ dist c z

def ProperCluster (X A : Finset E) : Prop :=
  A.Nonempty ∧ A ⊆ X ∧ A ≠ X ∧ Gap 8 X A

def Child (X A : Finset E) : Prop :=
  ProperCluster X A ∧ ∀ B, ProperCluster X B → A ⊆ B → B = A

theorem gap_nested {X A B : Finset E} (hA : A ⊆ X) (hB : B ⊆ X)
    (ga : Gap 8 X A) (gb : Gap 8 X B) {p : E} (pa : p ∈ A) (pb : p ∈ B) :
    A ⊆ B ∨ B ⊆ A := by
  classical
  by_contra! h
  obtain ⟨a, ha, hab⟩ : ∃ a ∈ A, a ∉ B := by
    by_contra! hn
    exact h.1 hn
  obtain ⟨b, hb, hba⟩ : ∃ b ∈ B, b ∉ A := by
    by_contra! hn
    exact h.2 hn
  have H := ga p pa a ha p pa b (hB hb) hba
  have K := gb p pb b hb p pb a (hA ha) hab
  have pos : 0 < dist p a := dist_pos.mpr (fun e => hab (e ▸ pb))
  linarith

theorem child_unique {X A B : Finset E} (ha : Child X A) (hb : Child X B)
    {p : E} (pa : p ∈ A) (pb : p ∈ B) : A = B := by
  rcases gap_nested ha.1.2.1 hb.1.2.1 ha.1.2.2.2 hb.1.2.2.2 pa pb with h | h
  · exact (ha.2 B hb.1 h).symm
  · exact hb.2 A ha.1 h

theorem exists_child {X : Finset E} {x : E} (hx : x ∈ X) (hne : X ≠ {x}) :
    ∃ A, Child X A ∧ x ∈ A := by
  classical
  let F := X.powerset.filter (fun A => ProperCluster X A ∧ x ∈ A)
  have memF {A : Finset E} : A ∈ F ↔ ProperCluster X A ∧ x ∈ A := by
    change A ∈ X.powerset.filter _ ↔ _
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨And.right, fun h => ⟨h.1.2.1, h⟩⟩
  have one : ({x} : Finset E) ∈ F := by
    apply memF.mpr
    refine ⟨⟨⟨x, by simp⟩, Finset.singleton_subset_iff.mpr hx, Ne.symm hne, ?_⟩, by simp⟩
    intro a ha b hb c hc z _ _
    simp only [Finset.mem_singleton] at ha hb
    simp [ha, hb]
  obtain ⟨A, hA, hmax⟩ := F.exists_max_image Finset.card ⟨_, one⟩
  obtain ⟨hproper, hxA⟩ := memF.mp hA
  refine ⟨A, ⟨hproper, ?_⟩, hxA⟩
  intro B hB hAB
  exact (Finset.eq_of_subset_of_card_le hAB (hmax B (memF.mpr ⟨hB, hAB hxA⟩))).symm

theorem cluster_partition (X : Finset E) (hX : 1 < X.card) :
    ∃ (R : Finset E) (p : E → E) (K : E → Finset E),
      (∀ x ∈ X, p x ∈ R) ∧
      (∀ u ∈ R, u ∈ X ∧ p u = u) ∧
      (∀ u ∈ R, Child X (K u)) ∧
      (∀ u ∈ R, ∀ x, x ∈ K u ↔ x ∈ X ∧ p x = u) := by
  classical
  obtain ⟨o, _⟩ := Finset.card_pos.mp (show 0 < X.card by omega)
  have H (x : E) (hx : x ∈ X) : ∃ A, Child X A ∧ x ∈ A :=
    exists_child hx (fun e => by simp [e] at hX)
  let K (x : E) : Finset E := if hx : x ∈ X then (H x hx).choose else {x}
  have good {x : E} (hx : x ∈ X) : Child X (K x) ∧ x ∈ K x := by
    simpa only [K, dif_pos hx] using (H x hx).choose_spec
  have stable {x y : E} (hx : x ∈ X) (hy : y ∈ K x) : K y = K x := by
    have hyX := (good hx).1.1.2.1 hy
    exact child_unique (good hyX).1 (good hx).1 (good hyX).2 hy
  let sel (A : Finset E) : E := if h : A.Nonempty then h.choose else o
  let p (x : E) := sel (K x)
  have pick_mem {x : E} (hx : x ∈ X) : p x ∈ K x := by
    have h := (good hx).1.1.1
    simpa only [p, sel, dif_pos h] using h.choose_spec
  have fix {x : E} (hx : x ∈ X) : p (p x) = p x :=
    congrArg sel (stable hx (pick_mem hx))
  have hr {u : E} (hu : u ∈ X.image p) : u ∈ X ∧ p u = u := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    exact ⟨(good hx).1.1.2.1 (pick_mem hx), fix hx⟩
  refine ⟨X.image p, p, K, fun x hx => Finset.mem_image_of_mem p hx,
    fun _ hu => hr hu, fun _ hu => (good (hr hu).1).1, ?_⟩
  intro u hu x
  obtain ⟨huX, hfix⟩ := hr hu
  constructor
  · intro hx
    exact ⟨(good huX).1.1.2.1 hx, (congrArg sel (stable huX hx)).trans hfix⟩
  · rintro ⟨hx, hpx⟩
    rw [← hpx, stable hx (pick_mem hx)]
    exact (good hx).2

end ClusterChart
```
