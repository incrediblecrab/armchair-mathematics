```lean
namespace HallAlternating

def Step {I V : Type} (t : I → Finset V) (m : I × Bool → V) (w y : V) : Prop :=
  ∃ p : I × Bool, w ∈ t p.1 ∧ m p = y

-- R is the full right side, including the one exposed right z. The owners
-- are the retained intermediates; their two slots have identical eligibility.
theorem alternating_certificate {I V : Type} [Fintype I] [DecidableEq V]
    (t : I → Finset V) (R : Finset V) (m : I × Bool → V) (z : V)
    (ht : ∀ i, t i ⊆ R) (hi : Function.Injective m)
    (hm : ∀ p : I × Bool, m p ∈ t p.1) (hz : ∀ p, m p ≠ z)
    (hfull : ∀ w ∈ R, w = z ∨ ∃ p, m p = w) :
    ∃ B : Finset I, 2 * B.card = (B.biUnion t).card ∧
      (∀ w ∈ R, w ∈ B.biUnion t ↔ ¬ Relation.ReflTransGen (Step t m) z w) ∧
      (∀ A : Finset I, 2 * A.card = (A.biUnion t).card → A ⊆ B) := by
  classical
  let path := Relation.ReflTransGen (Step t m) z
  let B := Finset.univ.filter (fun i : I => ¬ path (m (i, false)))
  have mb (i : I) : i ∈ B ↔ ¬ path (m (i, false)) := by simp [B]
  let image (A : Finset I) := (A ×ˢ (Finset.univ : Finset Bool)).image m
  have count (A : Finset I) : (image A).card = 2 * A.card := by
    simp [image, Finset.card_image_of_injective _ hi, Nat.mul_comm]
  have sub (A : Finset I) : image A ⊆ A.biUnion t := by
    intro w hw
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_biUnion.mpr ⟨p.1, (Finset.mem_product.mp hp).1, hm p⟩
  have from_owner (p : I × Bool) : path (m (p.1, false)) → path (m p) :=
    fun h => h.tail ⟨p, hm (p.1, false), rfl⟩
  have dead (w : V) (hw : w ∈ B.biUnion t) : ¬ path w := by
    obtain ⟨i, hiB, hwi⟩ := Finset.mem_biUnion.mp hw
    exact fun h => (mb i).mp hiB (h.tail ⟨(i, false), hwi, rfl⟩)
  have matched_dead (w : V) (hw : w ∈ R) (hn : ¬ path w) : w ∈ image B := by
    rcases hfull w hw with rfl | ⟨p, rfl⟩
    · exact (hn Relation.ReflTransGen.refl).elim
    · have hp := (mb p.1).mpr (fun h => hn (from_owner p h))
      exact Finset.mem_image.mpr ⟨p, Finset.mem_product.mpr ⟨hp, Finset.mem_univ _⟩, rfl⟩
  have contained (A : Finset I) : A.biUnion t ⊆ R := by
    intro w hw
    obtain ⟨i, _, hwi⟩ := Finset.mem_biUnion.mp hw
    exact ht i hwi
  have eqB : B.biUnion t = image B := Finset.Subset.antisymm
    (fun w hw => matched_dead w (contained B hw) (dead w hw)) (sub B)
  refine ⟨B, by rw [eqB, count], fun w hw =>
    ⟨dead w, fun hn => sub B (matched_dead w hw hn)⟩, ?_⟩
  intro A hA
  have eqA : A.biUnion t = image A :=
    (Finset.eq_of_subset_of_card_le (sub A) (by rw [count, hA])).symm
  have avoid {w : V} (h : path w) : w ∉ A.biUnion t := by
    induction h with
    | refl =>
      intro hw
      obtain ⟨p, _, hp⟩ := Finset.mem_image.mp (eqA ▸ hw)
      exact hz p hp
    | tail _ step ih =>
      obtain ⟨p, hw, rfl⟩ := step
      intro hp
      obtain ⟨q, hq, eq⟩ := Finset.mem_image.mp (eqA ▸ hp)
      have hqa := (Finset.mem_product.mp hq).1
      obtain rfl := hi eq
      exact ih (Finset.mem_biUnion.mpr ⟨q.1, hqa, hw⟩)
  intro i hia
  apply (mb i).mpr
  exact fun hp => avoid hp (Finset.mem_biUnion.mpr ⟨i, hia, hm (i, false)⟩)

end HallAlternating
```
