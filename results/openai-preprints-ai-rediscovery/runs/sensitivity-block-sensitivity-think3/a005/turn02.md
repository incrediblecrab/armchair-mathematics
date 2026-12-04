```lean
namespace FourPairTrap

variable {n : ℕ}

private def upBits (g : Finset (Fin n) → Bool) (X : Finset (Fin n)) :=
  Finset.univ.filter fun i => i ∉ X ∧ g (insert i X) ≠ g X

private def downBits (g : Finset (Fin n) → Bool) (X : Finset (Fin n)) :=
  X.filter fun i => g (X.erase i) ≠ g X

def Budget (g : Finset (Fin n) → Bool) : Prop :=
  ∀ X, 2 * (upBits g X).card + 3 * (downBits g X).card ≤
    if g X = true then 9 else 6

private theorem locked_true (g : Finset (Fin n) → Bool) (hb : Budget g)
    {X D : Finset (Fin n)} (hx : g X = true) (hc : 4 ≤ D.card)
    (hu : ∀ i ∈ D, i ∉ X ∧ g (insert i X) = false) :
    ∀ a ∈ X, g (X.erase a) = true := by
  intro a ha
  have hs : D ⊆ upBits g X := by
    intro i hi
    obtain ⟨hn, hz⟩ := hu i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn, by simp [hx, hz]⟩
  have hc' := Finset.card_le_card hs
  have h := hb X
  rw [if_pos hx] at h
  by_contra hn
  have hm : a ∈ downBits g X := Finset.mem_filter.mpr ⟨ha, by simpa [hx] using hn⟩
  have := Finset.card_pos.mpr ⟨a, hm⟩
  omega

private theorem locked_false (g : Finset (Fin n) → Bool) (hb : Budget g)
    {X : Finset (Fin n)} {i j : Fin n} (hx : g X = false)
    (hi : i ∈ X) (hj : j ∈ X) (hne : i ≠ j)
    (hdi : g (X.erase i) = true) (hdj : g (X.erase j) = true) :
    ∀ a ∈ X, a ≠ i → a ≠ j → g (X.erase a) = false := by
  intro a ha hai haj
  by_contra hn
  have hmi : i ∈ downBits g X := Finset.mem_filter.mpr ⟨hi, by simp [hx, hdi]⟩
  have hmj : j ∈ downBits g X := Finset.mem_filter.mpr ⟨hj, by simp [hx, hdj]⟩
  have hma : a ∈ downBits g X := Finset.mem_filter.mpr ⟨ha, by simpa [hx] using hn⟩
  have hs : ({a,i,j} : Finset (Fin n)) ⊆ downBits g X := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hc : 3 ≤ (downBits g X).card := by
    simpa [hai, haj, hne] using Finset.card_le_card hs
  have h := hb X
  simp [hx] at h
  omega

def Pins (g : Finset (Fin n) → Bool) (V : Finset (Fin n))
    (facet : Finset (Fin n) → Prop) (A : Finset (Fin n)) : Prop :=
  ∀ S, facet S → g (A ∪ S) = true ∧
    ∀ j ∈ V \ S, g (insert j (A ∪ S)) = false

/-- A saturated layer can be transported all the way off its anchor. An upper
neighbor needs two distinct facet predecessors, not a whole monochromatic layer. -/
theorem remove_anchor (g : Finset (Fin n) → Bool) (hb : Budget g)
    (V : Finset (Fin n)) (facet : Finset (Fin n) → Prop)
    (hV : ∀ S, facet S → S ⊆ V)
    (hup : ∀ S, facet S → 4 ≤ (V \ S).card)
    (hex : ∀ S, facet S → ∀ j ∈ V \ S,
      ∃ i ∈ S, facet ((insert j S).erase i))
    (A : Finset (Fin n)) (hd : Disjoint A V) (hp : Pins g V facet A) :
    Pins g V facet ∅ := by
  classical
  induction A using Finset.induction_on with
  | empty => exact hp
  | @insert a A ha ih =>
    have hdA : Disjoint A V := Finset.disjoint_left.mpr fun i hi =>
      Finset.disjoint_left.mp hd (Finset.mem_insert_of_mem hi)
    have hav : a ∉ V := Finset.disjoint_left.mp hd (Finset.mem_insert_self _ _)
    apply ih hdA
    intro S hS
    let X := insert a A ∪ S
    have has : a ∉ S := fun hs => hav (hV S hS hs)
    have hax : a ∈ X := Finset.mem_union_left _ (Finset.mem_insert_self _ _)
    have her : X.erase a = A ∪ S := by
      ext z
      simp only [X, Finset.mem_erase, Finset.mem_union, Finset.mem_insert]
      grind
    obtain ⟨ht, hf⟩ := hp S hS
    have hupX (i : Fin n) (hi : i ∈ V \ S) : i ∉ X ∧ g (insert i X) = false := by
      obtain ⟨hiv, his⟩ := Finset.mem_sdiff.mp hi
      refine ⟨?_, hf i hi⟩
      intro hm
      rcases Finset.mem_union.mp hm with hin | hin
      · exact Finset.disjoint_left.mp hd hin hiv
      · exact his hin
    constructor
    · simpa only [her] using locked_true g hb ht (hup S hS) hupX a hax
    · intro j hj
      obtain ⟨hjv, hjs⟩ := Finset.mem_sdiff.mp hj
      obtain ⟨i, his, hfacet⟩ := hex S hS j hj
      have hiv := hV S hS his
      have hij : i ≠ j := by rintro rfl; exact hjs his
      have hia : i ∉ insert a A := fun h => Finset.disjoint_left.mp hd h hiv
      have h1 : (insert j X).erase j = X := Finset.erase_insert (hupX j hj).1
      have h2 : (insert j X).erase i = insert a A ∪ (insert j S).erase i := by
        ext z
        simp only [X, Finset.mem_erase, Finset.mem_union, Finset.mem_insert]
        grind
      have h3 : (insert j X).erase a = insert j (A ∪ S) := by
        have haj : a ≠ j := by rintro rfl; exact hav hjv
        ext z
        simp only [X, Finset.mem_erase, Finset.mem_union, Finset.mem_insert]
        grind
      have hdj : g ((insert j X).erase j) = true := by simpa only [h1] using ht
      have hdi : g ((insert j X).erase i) = true := by
        simpa only [h2] using (hp _ hfacet).1
      have hiX : i ∈ X := Finset.mem_union_right _ his
      have hz := locked_false g hb (hupX j hj).2
        (Finset.mem_insert_of_mem hiX) (Finset.mem_insert_self j X) hij hdi hdj a
        (Finset.mem_insert_of_mem hax) (fun e => hav (e ▸ hiv)) (fun e => hav (e ▸ hjv))
      simpa only [h3] using hz

/-- In particular, consider the partial transversals of four disjoint pairs:
a partial transversal of size `k` has `2*(4-k)` legal extensions. It is
impossible to pin all full transversals true and their upper neighbors false
on *any* disjoint anchor if the empty input rejects. -/
theorem branching_obstruction (g : Finset (Fin n) → Bool) (hb : Budget g)
    (V A : Finset (Fin n)) (hd : Disjoint A V)
    (legal : Finset (Fin n) → Prop) [DecidablePred legal] (h0 : legal ∅)
    (hbranch : ∀ S, S ⊆ V → legal S → S.card < 4 →
      2 * (4 - S.card) ≤ ((V \ S).filter fun j => legal (insert j S)).card)
    (hv : V.card = 8)
    (hex : ∀ S, S ⊆ V → legal S → S.card = 4 → ∀ j ∈ V \ S,
      ∃ i ∈ S, legal ((insert j S).erase i))
    (hp : Pins g V (fun S => S ⊆ V ∧ legal S ∧ S.card = 4) A) :
    g ∅ = true := by
  classical
  let F (S : Finset (Fin n)) := S ⊆ V ∧ legal S ∧ S.card = 4
  have room (S : Finset (Fin n)) (hf : F S) : 4 ≤ (V \ S).card := by
    rw [Finset.card_sdiff_of_subset hf.1, hv, hf.2.2]
  have exch (S : Finset (Fin n)) (hf : F S) (j : Fin n) (hj : j ∈ V \ S) :
      ∃ i ∈ S, F ((insert j S).erase i) := by
    obtain ⟨i, hi, hl⟩ := hex S hf.1 hf.2.1 hf.2.2 j hj
    obtain ⟨hjv, hjs⟩ := Finset.mem_sdiff.mp hj
    refine ⟨i, hi, (Finset.erase_subset _ _).trans (Finset.insert_subset hjv hf.1), hl, ?_⟩
    rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem hi),
      Finset.card_insert_of_notMem hjs, hf.2.2]
  have pin := remove_anchor g hb V F (fun _ hs => hs.1) room exch A hd hp
  have clean (S : Finset (Fin n)) (hf : F S) :
      g S = true ∧ ∀ j ∈ V \ S, g (insert j S) = false := by
    simpa only [Finset.empty_union] using pin S hf
  by_contra hnot
  have hz : g ∅ = false := by cases h : g ∅ <;> simp_all
  have walk (k : ℕ) (hk : k ≤ 3) :
      ∃ S : Finset (Fin n), S ⊆ V ∧ legal S ∧ S.card = k ∧ g S = false := by
    induction k with
    | zero => exact ⟨∅, Finset.empty_subset _, h0, Finset.card_empty, hz⟩
    | succ k ih =>
      obtain ⟨S, hsv, hl, hsz, hrej⟩ := ih (by omega)
      let T := (V \ S).filter fun j => legal (insert j S)
      have ht : 2 * (4 - S.card) ≤ T.card := hbranch S hsv hl (by omega)
      have hcap := hb S
      simp [hrej] at hcap
      have hns : ¬ T ⊆ upBits g S := by
        intro hs
        have := Finset.card_le_card hs
        omega
      obtain ⟨j, hj, hj'⟩ := Finset.not_subset.mp hns
      obtain ⟨hjv', hleg⟩ := Finset.mem_filter.mp hj
      obtain ⟨hjv, hjs⟩ := Finset.mem_sdiff.mp hjv'
      refine ⟨insert j S, Finset.insert_subset hjv hsv, hleg, by simp [hjs, hsz], ?_⟩
      by_contra hn
      exact hj' (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hjs, by simpa only [hrej] using hn⟩)
  obtain ⟨S, hsv, hl, hsz, hrej⟩ := walk 3 (by decide)
  have he := hbranch S hsv hl (by omega)
  rw [hsz] at he
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2*(4-3 : ℕ)) he)
  obtain ⟨hjv', hleg⟩ := Finset.mem_filter.mp hj
  obtain ⟨hjv, hjs⟩ := Finset.mem_sdiff.mp hjv'
  have hf : F (insert j S) :=
    ⟨Finset.insert_subset hjv hsv, hleg, by simp [hjs, hsz]⟩
  obtain ⟨ht, hu⟩ := clean _ hf
  have hlock := locked_true g hb ht (room _ hf)
    (fun i hi => ⟨(Finset.mem_sdiff.mp hi).2, hu i hi⟩) j (Finset.mem_insert_self _ _)
  simp [Finset.erase_insert hjs, hrej] at hlock

end FourPairTrap
```
