```lean
namespace ClusterChart

variable {E : Type*} [MetricSpace E]

theorem rep_walk (a b u v : E) :
    dist a b ≤ dist a u + dist u v + dist b v := by
  have H := dist_triangle a u b
  have K := dist_triangle u v b
  rw [dist_comm v b] at K
  linarith

theorem rep_split_comparison (x y u v : E)
    (hx : 8 * dist x u ≤ dist x y) (hy : 8 * dist y v ≤ dist x y) :
    3 / 4 * dist x y ≤ dist u v ∧ dist u v ≤ 5 / 4 * dist x y := by
  have H := rep_walk x y u v
  have K := rep_walk u v x y
  rw [dist_comm u x, dist_comm v y] at K
  constructor <;> linarith

-- Definitionally the predicates of turn 1; keep this block independently runnable.
private abbrev LiftGap (L : ℝ) (X A : Finset E) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ z ∈ X, z ∉ A →
    L * dist a b ≤ dist c z

private abbrev LiftProper (X A : Finset E) : Prop :=
  A.Nonempty ∧ A ⊆ X ∧ A ≠ X ∧ LiftGap 8 X A

private abbrev LiftChild (X A : Finset E) : Prop :=
  LiftProper X A ∧ ∀ B, LiftProper X B → A ⊆ B → B = A

theorem no_gap_on_representatives
    (X R : Finset E) (p : E → E) (K : E → Finset E)
    (hp : ∀ x ∈ X, p x ∈ R)
    (hr : ∀ u ∈ R, u ∈ X ∧ p u = u)
    (hK : ∀ u ∈ R, LiftChild X (K u))
    (hf : ∀ u ∈ R, ∀ x, x ∈ K u ↔ x ∈ X ∧ p x = u)
    {B : Finset E} (hB : B ⊆ R) (hproper : B ≠ R)
    {i j : E} (hi : i ∈ B) (hj : j ∈ B) (hij : i ≠ j)
    {L : ℝ} (hL : 25 / 2 ≤ L) : ¬ LiftGap L R B := by
  classical
  intro hg
  have g : LiftGap (25 / 2) R B := by
    intro a ha b hb c hc z hz hzo
    exact (mul_le_mul_of_nonneg_right hL dist_nonneg).trans (hg a ha b hb c hc z hz hzo)
  have near {x t z : E} (hx : x ∈ X) (ht : t ∈ X) (hz : z ∈ X)
      (htp : p t = p x) (hne : p z ≠ p x) :
      8 * dist x (p x) ≤ dist t z := by
    have hu := hp x hx
    have H := hf (p x) hu
    exact (hK _ hu).1.2.2.2 x ((H x).mpr ⟨hx, rfl⟩)
      (p x) ((H _).mpr (hr _ hu)) t ((H _).mpr ⟨ht, htp⟩)
      z hz (fun h => hne ((H z).mp h).2)
  let U := X.filter (fun x => p x ∈ B)
  have memU (x : E) : x ∈ U ↔ x ∈ X ∧ p x ∈ B := Finset.mem_filter
  have Uproper : U ≠ X := by
    intro he
    apply hproper
    apply Finset.ext
    intro u
    refine ⟨fun hu => hB hu, fun hu => ?_⟩
    have hux : u ∈ U := by rw [he]; exact (hr u hu).1
    simpa only [(hr u hu).2] using ((memU u).mp hux).2
  have gU : LiftGap 8 X U := by
    intro a ha b hb c hc z hz hzo
    obtain ⟨hax, haB⟩ := (memU a).mp ha
    obtain ⟨hbx, hbB⟩ := (memU b).mp hb
    obtain ⟨hcx, hcB⟩ := (memU c).mp hc
    have hzB : p z ∉ B := fun h => hzo ((memU z).mpr ⟨hz, h⟩)
    have hne : p z ≠ p c := fun e => hzB (by rwa [e])
    have NC := near hcx hcx hz rfl hne
    have NZ := near hz hz hcx rfl hne.symm
    rw [dist_comm z c] at NZ
    have exterior := (rep_split_comparison c z (p c) (p z) NC NZ).2
    have dev (x : E) (hx : x ∈ X) (hxB : p x ∈ B) :
        100 * dist x (p x) ≤ dist (p c) (p z) := by
      obtain ⟨v, hv, hvne⟩ : ∃ v ∈ B, v ≠ p x := by
        by_cases e : i = p x
        · exact ⟨j, hj, fun h => hij (e.trans h.symm)⟩
        · exact ⟨i, hi, e⟩
      have hvx := hr v (hB hv)
      have hpx := hr (p x) (hp x hx)
      have N := near hx hpx.1 hvx.1 hpx.2 (by rwa [hvx.2])
      have T := g (p x) hxB v hv (p c) hcB (p z) (hp z hz) hzB
      linarith only [N, T]
    have chord := g (p a) haB (p b) hbB (p c) hcB (p z) (hp z hz) hzB
    linarith only [rep_walk a b (p a) (p b), dev a hax haB, dev b hbx hbB,
      chord, exterior]
  have hru := hr j (hB hj)
  have hjU : j ∈ U := (memU j).mpr ⟨hru.1, by rwa [hru.2]⟩
  have hinc : K i ⊆ U := by
    intro x hx
    obtain ⟨hxX, he⟩ := (hf i (hB hi) x).mp hx
    exact (memU x).mpr ⟨hxX, by rwa [he]⟩
  have he := (hK i (hB hi)).2 U
    ⟨⟨j, hjU⟩, fun x hx => ((memU x).mp hx).1, Uproper, gU⟩ hinc
  rw [he] at hjU
  have hji := ((hf i (hB hi) j).mp hjU).2
  exact hij (hji.symm.trans hru.2)

end ClusterChart
```
