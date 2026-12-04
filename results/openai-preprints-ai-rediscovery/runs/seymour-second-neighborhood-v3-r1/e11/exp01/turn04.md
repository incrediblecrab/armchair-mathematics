```lean
namespace PairRepairThreshold

variable {V : Type}

/-- Vertices forced into the incoming set when the replacement weight is free.
`c i` is the weight of the proposed outgoing set not already reached from `i`. -/
inductive Must (r : V → V → Prop) (b c : V → ℚ) : V → Prop
  | seed {i} : b i ≤ 0 → Must r b c i
  | cross {i j k} : r i j → Must r b c j → Must r b c k →
      b i ≤ c k - b k → Must r b c i

def Feasible (r : V → V → Prop) (b c : V → ℚ) (O : Finset V) : Prop :=
  ∃ (I : Finset V) (t : ℚ), Disjoint I O ∧ 0 < t ∧
    (∀ i ∈ I, c i < b i + t) ∧
    ∀ i, i ∉ I → 0 < b i ∧ ((∃ j ∈ I, r i j) → t < b i)

theorem forced_in {r : V → V → Prop} {b c : V → ℚ} {I : Finset V} {t : ℚ}
    (inside : ∀ i ∈ I, c i < b i + t)
    (outside : ∀ i, i ∉ I → 0 < b i ∧ ((∃ j ∈ I, r i j) → t < b i))
    {i : V} (h : Must r b c i) : i ∈ I := by
  classical
  induction h with
  | seed hb =>
    by_contra hn
    exact (not_lt_of_ge hb) (outside _ hn).1
  | @cross i j k hij _ _ hb hj hk =>
    by_contra hn
    have hu := (outside i hn).2 ⟨j, hj, hij⟩
    have hl := inside k hk
    linarith

theorem feasible_iff [Fintype V] (r : V → V → Prop) (b c : V → ℚ) (O : Finset V) :
    Feasible r b c O ↔ ∀ i ∈ O, ¬ Must r b c i := by
  classical
  constructor
  · rintro ⟨I, t, hd, _, hin, hout⟩ i hi hm
    exact Finset.disjoint_left.mp hd (forced_in hin hout hm) hi
  · intro avoid
    let I := Finset.univ.filter (Must r b c)
    have memI (i : V) : i ∈ I ↔ Must r b c i := by simp [I]
    have hd : Disjoint I O := by
      rw [Finset.disjoint_left]
      exact fun _ hi ho => avoid _ ho ((memI _).mp hi)
    let Ls := insert (0 : ℚ) (I.image fun k => c k - b k)
    obtain ⟨L, hL, hmax⟩ :=
      Finset.exists_max_image Ls id (show Ls.Nonempty from ⟨0, Finset.mem_insert_self ..⟩)
    have hz : 0 ≤ L := hmax 0 (Finset.mem_insert_self ..)
    have hlow (k : V) (hk : k ∈ I) : c k - b k ≤ L :=
      hmax _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hk))
    let D := Finset.univ.filter fun i => i ∉ I ∧ ∃ j ∈ I, r i j
    have memD (i : V) : i ∈ D ↔ i ∉ I ∧ ∃ j ∈ I, r i j := by simp [D]
    have boundary (i : V) (hi : i ∈ D) : L < b i := by
      obtain ⟨hn, j, hj, hij⟩ := (memD i).mp hi
      have nm : ¬ Must r b c i := fun h => hn ((memI i).mpr h)
      rcases Finset.mem_insert.mp hL with he | him
      · rw [he]
        exact lt_of_not_ge (fun hb => nm (.seed hb))
      · obtain ⟨k, hk, he⟩ := Finset.mem_image.mp him
        rw [← he]
        exact lt_of_not_ge (fun hb => nm (.cross hij ((memI j).mp hj) ((memI k).mp hk) hb))
    let Us := insert (L + 1) (D.image b)
    obtain ⟨U, hU, hmin⟩ :=
      Finset.exists_min_image Us id (show Us.Nonempty from ⟨L + 1, Finset.mem_insert_self ..⟩)
    have hlu : L < U := by
      rcases Finset.mem_insert.mp hU with he | him
      · linarith
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp him
        exact boundary i hi
    have hupp (i : V) (hi : i ∈ D) : U ≤ b i :=
      hmin _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi))
    refine ⟨I, (L + U) / 2, hd, by linarith, ?_, ?_⟩
    · intro k hk
      linarith [hlow k hk]
    · intro i hn
      refine ⟨lt_of_not_ge (fun hb => hn ((memI i).mpr (.seed hb))), ?_⟩
      intro htouch
      linarith [hupp i ((memD i).mpr ⟨hn, htouch⟩)]

theorem must_mono {r : V → V → Prop} {b c c' : V → ℚ}
    (lecost : ∀ k, c k ≤ c' k) {i : V} (h : Must r b c i) : Must r b c' i := by
  induction h with
  | seed hb => exact .seed hb
  | @cross i j k hij _ _ hb hj hk =>
    exact .cross hij hj hk (hb.trans (sub_le_sub_right (lecost k) _))

theorem feasible_downward [Fintype V] {r : V → V → Prop} {b c c' : V → ℚ}
    {O O' : Finset V} (sub : O ⊆ O') (lecost : ∀ k, c k ≤ c' k)
    (h : Feasible r b c' O') : Feasible r b c O :=
  (feasible_iff ..).mpr fun i hi hm =>
    (feasible_iff ..).mp h i (sub hi) (must_mono lecost hm)

end PairRepairThreshold
```
