```lean
namespace TriplePorts

noncomputable def guards {I K : Type} [Fintype K]
    (f : (I → Bool) → Bool) (x : I → Bool) (W : K → Finset I)
    (d : K) (i : I) : Finset K := by
  classical
  exact Finset.univ.filter fun k =>
    k ≠ d ∧ f (flip (flip x (W k)) {i}) = false

private theorem mem_guards {I K : Type} [Fintype K]
    {f : (I → Bool) → Bool} {x : I → Bool} {W : K → Finset I}
    {d k : K} {i : I} :
    k ∈ guards f x W d i ↔ k ≠ d ∧ f (flip (flip x (W k)) {i}) = false := by
  classical
  simp [guards]

def Profile {I K : Type} [Fintype K]
    (f : (I → Bool) → Bool) (x : I → Bool) (W : K → Finset I) : Prop :=
  ∀ d i, i ∈ W d →
    ((W d).card = 2 → (guards f x W d i).card = 2) ∧
    ((W d).card = 3 → (guards f x W d i).card = 1 ∧
      ∀ p ∈ guards f x W d i, (W p).card = 2)

noncomputable def slide {I K : Type} (W : K → Finset I)
    (d p : K) (i : I) (k : K) : Finset I := by
  classical
  exact if k = d then (W d).erase i else if k = p then insert i (W p) else W k

private theorem commute {I : Type} (x : I → Bool) (A B : Finset I) :
    flip (flip x A) B = flip (flip x B) A := by
  classical
  funext u
  by_cases a : u ∈ A <;> by_cases b : u ∈ B <;> simp [flip, a, b]

private theorem twice {I : Type} (x : I → Bool) (A : Finset I) :
    flip (flip x A) A = x := by
  classical
  funext u
  by_cases a : u ∈ A <;> simp [flip, a]

private theorem donor_end {I K : Type} (x : I → Bool) (W : K → Finset I)
    (d p : K) (i : I) (hi : i ∈ W d) :
    flip (flip x {i}) (slide W d p i d) = flip x (W d) := by
  classical
  funext u
  by_cases e : u = i
  · subst u; simp [slide, flip, hi]
  · simp [slide, flip, e]

private theorem recipient_end {I K : Type} (x : I → Bool) (W : K → Finset I)
    (d p : K) (i : I) (pd : p ≠ d) (hi : i ∉ W p) :
    flip (flip x {i}) (slide W d p i p) = flip x (W p) := by
  classical
  funext u
  by_cases e : u = i
  · subst u; simp [slide, flip, pd, hi]
  · simp [slide, flip, pd, e]

/-- At each rejecting site the fixed return direction already uses one of
the two available sensitive directions. -/
theorem escape_capacity {I K : Type} [Fintype I]
    (f : (I → Bool) → Bool)
    (cap : ∀ v, f v = false → sensitivityAt f v ≤ 2)
    (T : Finset I) (S : Finset K) (a : I) (ha : a ∉ T) (E : K → I → Bool)
    (reject : ∀ k ∈ S, f (E k) = false)
    (back : ∀ k ∈ S, f (flip (E k) {a}) = true)
    (escape : ∀ i ∈ T, ∃ k ∈ S, f (flip (E k) {i}) = true) :
    T.card ≤ S.card := by
  classical
  have chooseSite (i : ↥T) : ∃ k : ↥S, f (flip (E k.val) {i.val}) = true := by
    obtain ⟨k, hk, h⟩ := escape i i.property
    exact ⟨⟨k, hk⟩, h⟩
  choose site hs using chooseSite
  have inj : Function.Injective site := by
    intro i j eq
    by_contra ij
    have ne : i.val ≠ j.val := fun h => ij (Subtype.ext h)
    have ia : i.val ≠ a := fun h => ha (h ▸ i.property)
    have ja : j.val ≠ a := fun h => ha (h ▸ j.property)
    let k := (site i).val
    have hk : k ∈ S := (site i).property
    have hi : f (flip (E k) {i.val}) = true := hs i
    have hj : f (flip (E k) {j.val}) = true := by
      simpa only [k, eq] using hs j
    have sub : ({i.val, j.val, a} : Finset I) ⊆
        Finset.univ.filter (fun u => f (flip (E k) {u}) ≠ f (E k)) := by
      intro u hu
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with h | h | h
      · rw [h, hi, reject k hk]; decide
      · rw [h, hj, reject k hk]; decide
      · rw [h, back k hk, reject k hk]; decide
    have low : 3 ≤ sensitivityAt f (E k) := by
      calc
        3 = ({i.val, j.val, a} : Finset I).card := by simp [ne, ia, ja]
        _ ≤ _ := Finset.card_le_card sub
    have := cap (E k) (reject k hk)
    omega
  simpa using Fintype.card_le_of_injective site inj

/-- In a transfer-stable pair/triple profile, every triple needs at least
two distinct recipient pairs, and no recipient can serve different triples. -/
theorem twice_triples_le_pairs {I K : Type} [Fintype I] [Fintype K]
    (f : (I → Bool) → Bool) (x : I → Bool) (W : K → Finset I)
    (sep : Pairwise fun d p => Disjoint (W d) (W p))
    (hit : ∀ k, f (flip x (W k)) = true)
    (cap : ∀ v, f v = false → sensitivityAt f v ≤ 2)
    (prof : Profile f x W)
    (stable : ∀ d i, i ∈ W d → (W d).card = 3 →
      ∀ p ∈ guards f x W d i, Profile f (flip x {i}) (slide W d p i)) :
    2 * (Finset.univ.filter fun d => (W d).card = 3).card ≤
      (Finset.univ.filter fun p => (W p).card = 2).card := by
  classical
  let D := Finset.univ.filter fun d => (W d).card = 3
  let Q := Finset.univ.filter fun p => (W p).card = 2
  let N (d : K) := (W d).biUnion fun i => guards f x W d i
  have not_all (d p : K) (dw : (W d).card = 3)
      (allp : ∀ i ∈ W d, p ∈ guards f x W d i) : False := by
    obtain ⟨i₀, h₀⟩ := Finset.card_pos.mp (show 0 < (W d).card by omega)
    have pd := (mem_guards.mp (allp i₀ h₀)).1
    have pw := ((prof d i₀ h₀).2 dw).2 p (allp i₀ h₀)
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < (W p).card by omega)
    have ad : a ∉ W d := fun h => Finset.disjoint_left.mp (sep pd) ha h
    let S := guards f x W p a
    have two : S.card = 2 := (prof p a ha).1 pw
    let E (k : K) := flip (flip x (W k)) {a}
    have bad (k : K) (hk : k ∈ S) : f (E k) = false := (mem_guards.mp hk).2
    have back (k : K) (_ : k ∈ S) : f (flip (E k) {a}) = true := by
      dsimp [E]
      rw [twice, hit k]
    have escape (i : I) (hi : i ∈ W d) :
        ∃ k ∈ S, f (flip (E k) {i}) = true := by
      let V := slide W d p i
      let y := flip x {i}
      let U := guards f y V p a
      have ih : i ∉ W p := fun h => Finset.disjoint_left.mp (sep pd) h hi
      have vp : V p = insert i (W p) := by simp [V, slide, pd]
      have vp3 : (V p).card = 3 := by rw [vp, Finset.card_insert_of_notMem ih, pw]
      have av : a ∈ V p := by rw [vp]; exact Finset.mem_insert_of_mem ha
      have one : U.card = 1 :=
        (((stable d i hi dw p (allp i hi)) p a av).2 vp3).1
      have nsub : ¬ S ⊆ U := by
        intro sub
        have := Finset.card_le_card sub
        omega
      obtain ⟨k, hk, hku⟩ := Finset.not_subset.mp nsub
      have kp := (mem_guards.mp hk).1
      have live : f (flip (flip y (V k)) {a}) = true := by
        cases h : f (flip (flip y (V k)) {a}) with
        | false => exact False.elim (hku (mem_guards.mpr ⟨kp, h⟩))
        | true => rfl
      have kd : k ≠ d := by
        intro eq
        subst k
        have endeq : flip y (V d) = flip x (W d) := donor_end x W d p i hi
        rw [endeq, (mem_guards.mp hk).2] at live
        contradiction
      have vk : V k = W k := by simp [V, slide, kd, kp]
      rw [vk] at live
      change f (flip (flip (flip x {i}) (W k)) {a}) = true at live
      rw [commute x {i} (W k), commute (flip x (W k)) {i} {a}] at live
      exact ⟨k, hk, live⟩
    have := escape_capacity f cap (W d) S a ad E bad back escape
    omega
  have low (d : K) (hd : d ∈ D) : 2 ≤ (N d).card := by
    have dw : (W d).card = 3 := (Finset.mem_filter.mp hd).2
    have existsGuard (i : I) (hi : i ∈ W d) : (guards f x W d i).Nonempty := by
      apply Finset.card_pos.mp
      rw [((prof d i hi).2 dw).1]
      decide
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < (W d).card by omega)
    obtain ⟨p₀, hp₀⟩ := existsGuard j hj
    have pos : 0 < (N d).card :=
      Finset.card_pos.mpr ⟨p₀, Finset.mem_biUnion.mpr ⟨j, hj, hp₀⟩⟩
    by_contra! small
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (show (N d).card = 1 by omega)
    apply not_all d p dw
    intro i hi
    obtain ⟨k, hk⟩ := existsGuard i hi
    have kn : k ∈ N d := Finset.mem_biUnion.mpr ⟨i, hi, hk⟩
    have eq : k = p := by simpa [hp] using kn
    exact eq ▸ hk
  have separate : Set.PairwiseDisjoint (↑D : Set K) N := by
    intro d hd e he de
    apply Finset.disjoint_left.mpr
    intro p hpd hpe
    obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.mp hpd
    obtain ⟨j, hj, hpj⟩ := Finset.mem_biUnion.mp hpe
    have dw : (W d).card = 3 := (Finset.mem_filter.mp hd).2
    have ew : (W e).card = 3 := (Finset.mem_filter.mp he).2
    have pd := (mem_guards.mp hpi).1
    have pe := (mem_guards.mp hpj).1
    have pw := ((prof d i hi).2 dw).2 p hpi
    have ip : i ∉ W p := fun h => Finset.disjoint_left.mp (sep pd) h hi
    let V := slide W d p i
    let y := flip x {i}
    have ve : V e = W e := by simp [V, slide, de.symm, pe.symm]
    have vp : V p = insert i (W p) := by simp [V, slide, pd]
    have vp3 : (V p).card = 3 := by rw [vp, Finset.card_insert_of_notMem ip, pw]
    have endeq : flip y (V p) = flip x (W p) := recipient_end x W d p i pd ip
    have again : p ∈ guards f y V e j := by
      apply mem_guards.mpr
      exact ⟨pe, by rw [endeq]; exact (mem_guards.mp hpj).2⟩
    have newprof : Profile f y V := stable d i hi dw p hpi
    have vp2 := ((newprof e j (ve.symm ▸ hj)).2 (ve.symm ▸ ew)).2 p again
    omega
  have sub : D.biUnion N ⊆ Q := by
    intro p hp
    obtain ⟨d, hd, hn⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨i, hi, hg⟩ := Finset.mem_biUnion.mp hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ((prof d i hi).2 (Finset.mem_filter.mp hd).2).2 p hg⟩
  calc
    2 * D.card = ∑ _d ∈ D, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ d ∈ D, (N d).card := Finset.sum_le_sum low
    _ = (D.biUnion N).card := (Finset.card_biUnion separate).symm
    _ ≤ Q.card := Finset.card_le_card sub

end TriplePorts
```
