```lean
namespace PairExchange

theorem reversible {I K : Type} [Fintype K]
    (f : (I → Bool) → Bool) (x : I → Bool) (W : K → Finset I)
    (pack : _root_.Problem.Problem.N60Repair.Fits f x W)
    (minimal : _root_.Problem.Problem.N60Repair.Floor K f (∑ k, (W k).card))
    (d l : K) (hdl : d ≠ l) (i p j : I) (hip : i ≠ p)
    (hd : W d = {i, p}) (hl : W l = {j})
    (neutral : f (flip x {i}) = f x)
    (rest : ∀ k, k ≠ d → k ≠ l →
      ∃ A ⊆ W k, f (flip (flip x {i}) A) ≠ f (flip x {i})) :
    ∃ V : K → Finset I,
      V d = {i, j} ∧ V l = {p} ∧
      (∀ k, k ≠ d → k ≠ l → V k = W k) ∧
      (∀ k, (V k).card = (W k).card) ∧
      _root_.Problem.Problem.N60Repair.Fits f (flip x {i}) V ∧
      (∀ k A, A ⊆ V k →
        (f (flip (flip x {i}) A) ≠ f (flip x {i}) ↔ A = V k)) ∧
      (∀ A ⊆ V l, f (flip x A) = f x) ∧
      (∀ k, k ≠ l → ∃ A ⊆ V k, f (flip x A) ≠ f x) := by
  classical
  have hid : i ∈ W d := by simp [hd]
  have hpd : p ∈ W d := by simp [hd]
  have hjl : j ∈ W l := by simp [hl]
  have hij : i ≠ j := by
    intro e
    exact Finset.disjoint_left.mp (pack.1 hdl) hid (e.symm ▸ hjl)
  let τ : I ≃ I := Equiv.swap p j
  let V (k : K) := (W k).map τ.toEmbedding
  have vd : V d = {i, j} := by
    simp [V, τ, hd, Equiv.swap_apply_of_ne_of_ne hip hij]
  have vl : V l = {p} := by simp [V, τ, hl]
  have vr (k : K) (hkd : k ≠ d) (hkl : k ≠ l) : V k = W k := by
    have fixed {a : I} (ha : a ∈ W k) : τ a = a := by
      apply Equiv.swap_apply_of_ne_of_ne
      · intro e
        exact Finset.disjoint_left.mp (pack.1 hkd) ha (e.symm ▸ hpd)
      · intro e
        exact Finset.disjoint_left.mp (pack.1 hkl) ha (e.symm ▸ hjl)
    ext z
    constructor
    · intro hz
      obtain ⟨a, ha, ea⟩ := Finset.mem_map.mp hz
      have ez : a = z := (fixed ha).symm.trans ea
      exact ez ▸ ha
    · intro hz
      exact Finset.mem_map.mpr ⟨z, hz, fixed hz⟩
  have disj : Pairwise fun a b => Disjoint (V a) (V b) := by
    intro a b hab
    apply Finset.disjoint_left.mpr
    intro z hza hzb
    obtain ⟨u, hu, eu⟩ := Finset.mem_map.mp hza
    obtain ⟨v, hv, ev⟩ := Finset.mem_map.mp hzb
    have eq : u = v := τ.injective (eu.trans ev.symm)
    exact Finset.disjoint_left.mp (pack.1 hab) (eq ▸ hu) hv
  have vc (k : K) : (V k).card = (W k).card := by simp [V]
  have size : (∑ k, (V k).card) = ∑ k, (W k).card :=
    Finset.sum_congr rfl fun k _ => vc k
  have toSingle : flip (flip x {i}) {i, j} = flip x (W l) := by
    rw [hl]
    funext z
    by_cases hz : z = i
    · subst z; simp [flip, hij]
    · simp [flip, hz]
  have toPair : flip (flip x {i}) {p} = flip x (W d) := by
    rw [hd]
    funext z
    by_cases hz : z = i
    · subst z; simp [flip, hip]
    · simp [flip, hz]
  have alive (k : K) :
      ∃ A ⊆ V k, f (flip (flip x {i}) A) ≠ f (flip x {i}) := by
    by_cases hkd : k = d
    · subst k
      exact ⟨V d, Finset.Subset.rfl, by rw [vd, toSingle, neutral]; exact pack.2 l⟩
    by_cases hkl : k = l
    · subst k
      exact ⟨V l, Finset.Subset.rfl, by rw [vl, toPair, neutral]; exact pack.2 d⟩
    rw [vr k hkd hkl]
    exact rest k hkd hkl
  have tight := _root_.Problem.Problem.N60Repair.squeeze minimal (flip x {i}) V disj size alive
  have old := _root_.Problem.Problem.N60Repair.squeeze minimal x W pack.1 rfl
    (fun k => ⟨W k, Finset.Subset.rfl, pack.2 k⟩)
  refine ⟨V, vd, vl, vr, vc, ⟨disj, fun k =>
    (tight k (V k) Finset.Subset.rfl).2 rfl⟩, tight, ?_, ?_⟩
  · intro A hA
    have sub : A ⊆ W d := hA.trans (by simp [vl, hd])
    by_contra hit
    have eq := (old d A sub).1 hit
    have hiA : i ∈ A := eq.symm ▸ hid
    have hiV := hA hiA
    simpa [vl, hip] using hiV
  · intro k hkl
    by_cases hkd : k = d
    · subst k
      exact ⟨W l, by simp [hl, vd], pack.2 l⟩
    exact ⟨W k, by simp [vr k hkd hkl], pack.2 k⟩

end PairExchange
```
