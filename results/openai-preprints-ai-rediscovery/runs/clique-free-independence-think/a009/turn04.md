```lean
set_option maxHeartbeats 1200000 in
theorem induced_seed_graph_window
    {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : Finset V) (r k q L : ℕ) (hG : G.CliqueFree r)
    (hseed : ∀ s ∈ W.powersetCard k, ¬ G.IsIndepSet (s : Set V))
    (hcost : ((W.product W).filter (fun p => G.Adj p.1 p.2)).card ≤ L) :
    let H := G.induce (W : Set V)
    H.CliqueFree r ∧ H.indepNum < k ∧
      (((W.card - (k - 1) * q) * q : ℕ) : ℝ) / W.card ≤ averageDegree H ∧
      averageDegree H ≤ (L : ℝ) / W.card := by
  classical
  let H : SimpleGraph ↥W := G.induce (W : Set V)
  let emb : ↥W ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hfree : H.CliqueFree r := by
    intro s hs
    refine hG (s.map emb) ⟨?_, by simpa only [Finset.card_map] using hs.2⟩
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
    exact hs.1 ha hb (fun e => hxy (congrArg emb e))
  have small (s : Finset ↥W) (hs : H.IsIndepSet (s : Set ↥W)) : s.card < k := by
    by_contra! hk
    obtain ⟨t, hts, htk⟩ := Finset.le_card_iff_exists_subset_card.mp hk
    have hsub : t.map emb ⊆ W := by
      intro x hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
      exact a.property
    apply hseed (t.map emb)
      (Finset.mem_powersetCard.mpr ⟨hsub, by simpa only [Finset.card_map] using htk⟩)
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
    exact hs (hts ha) (hts hb) (fun e => hxy (congrArg emb e))
  have hα : H.indepNum < k := by
    obtain ⟨s, hs⟩ : ∃ s : Finset ↥W, H.IsNIndepSet H.indepNum s :=
      SimpleGraph.exists_isNIndepSet_indepNum
    simpa only [hs.2] using small s hs.1
  let lo := (Finset.univ : Finset ↥W).filter (fun v => H.degree v < q)
  let C : Finset (Finset ↥W) :=
    lo.powerset.filter (fun s : Finset ↥W => H.IsIndepSet (s : Set ↥W))
  have hC : C.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    intro x hx
    simp at hx
  obtain ⟨I, hI, hmax⟩ := Finset.exists_max_image C Finset.card hC
  have hIlo : I ⊆ lo := Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1
  have hIi : H.IsIndepSet (I : Set ↥W) := (Finset.mem_filter.mp hI).2
  have dom : lo ⊆ I.biUnion (fun v => insert v (H.neighborFinset v)) := by
    intro v hv
    by_contra hn
    have hvI : v ∉ I := fun h =>
      hn (Finset.mem_biUnion.mpr ⟨v, h, Finset.mem_insert_self _ _⟩)
    have hna (w : ↥W) (hw : w ∈ I) : ¬ H.Adj w v := by
      intro he
      apply hn
      exact Finset.mem_biUnion.mpr ⟨w, hw,
        Finset.mem_insert.mpr (Or.inr (by simpa using he : v ∈ H.neighborFinset w))⟩
    have hins : H.IsIndepSet ((insert v I : Finset ↥W) : Set ↥W) := by
      intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hx
      · rcases Finset.mem_insert.mp hy with rfl | hy
        · exact (hxy rfl).elim
        · exact fun he => hna y hy he.symm
      · rcases Finset.mem_insert.mp hy with rfl | hy
        · exact hna x hx
        · exact hIi hx hy hxy
    have hc := hmax (insert v I) (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hv, hIlo⟩), hins⟩)
    simpa [hvI] using hc
  have hlo : lo.card ≤ (k - 1) * q := by
    calc
      _ ≤ _ := Finset.card_le_card dom
      _ ≤ ∑ v ∈ I, (insert v (H.neighborFinset v)).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ I, q := by
        apply Finset.sum_le_sum
        intro v hv
        have hd : H.degree v < q := (Finset.mem_filter.mp (hIlo hv)).2
        have hn : v ∉ H.neighborFinset v := by simp
        simpa [hn] using (show H.degree v + 1 ≤ q from hd)
      _ = I.card * q := by simp
      _ ≤ _ := Nat.mul_le_mul_right q (by have := small I hIi; omega)
  let U := (Finset.univ : Finset ↥W) \ lo
  have hUcard : U.card = W.card - lo.card := by
    simp [U, Finset.card_sdiff_of_subset (Finset.subset_univ lo)]
  have hUdeg (v : ↥W) (hv : v ∈ U) : q ≤ H.degree v := by
    have hn : v ∉ lo := (Finset.mem_sdiff.mp hv).2
    simpa [lo] using hn
  have lower : (W.card - (k - 1) * q) * q ≤ 2 * H.edgeFinset.card := by
    calc
      _ ≤ U.card * q := Nat.mul_le_mul_right q (by rw [hUcard]; omega)
      _ = ∑ _v ∈ U, q := by simp
      _ ≤ ∑ v ∈ U, H.degree v := Finset.sum_le_sum hUdeg
      _ ≤ ∑ v : ↥W, H.degree v := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (by intros; exact Nat.zero_le _)
      _ = _ := by first | exact H.sum_degrees_eq_twice_card_edges | exact?
  let F : Finset (V × V) := (W.product W).filter (fun p => G.Adj p.1 p.2)
  let enc (a : H.Dart) : ↥F :=
    ⟨(a.fst.val, a.snd.val), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨a.fst.property, a.snd.property⟩, a.adj⟩⟩
  have he : Function.Injective enc := by
    intro a b hab
    have hp : (a.fst.val, a.snd.val) = (b.fst.val, b.snd.val) := congrArg Subtype.val hab
    have hf : a.fst = b.fst := Subtype.ext (congrArg Prod.fst hp)
    have hs : a.snd = b.snd := Subtype.ext (congrArg Prod.snd hp)
    first
    | exact SimpleGraph.Dart.ext (Prod.ext hf hs)
    | exact SimpleGraph.Dart.ext hf hs
    | cases a
      cases b
      congr 1 <;> first | exact Prod.ext hf hs | exact hf | exact hs
  have upper : 2 * H.edgeFinset.card ≤ L := by
    calc
      _ = Fintype.card H.Dart := by
        symm
        first | exact H.dart_card_eq_twice_card_edges | exact?
      _ ≤ Fintype.card ↥F := Fintype.card_le_of_injective enc he
      _ = F.card := Fintype.card_coe _
      _ ≤ L := hcost
  have havg : averageDegree H = ((2 * H.edgeFinset.card : ℕ) : ℝ) / W.card := by
    simp [averageDegree] <;> congr! <;> exact Subsingleton.elim _ _
  refine ⟨hfree, hα, ?_, ?_⟩
  · rw [havg]
    exact div_le_div_of_nonneg_right (by exact_mod_cast lower) (by positivity)
  · rw [havg]
    exact div_le_div_of_nonneg_right (by exact_mod_cast upper) (by positivity)
```
