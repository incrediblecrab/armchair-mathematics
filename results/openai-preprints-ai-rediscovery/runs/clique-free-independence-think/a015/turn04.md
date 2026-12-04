```lean
open scoped BigOperators Classical Sym2

private theorem section_fst_injOn {A B : Type} (f : A → B) {S : Finset (A × B)}
    (hs : ∀ z ∈ S, f z.1 = z.2) : Set.InjOn Prod.fst (S : Set (A × B)) := by
  intro x hx y hy h
  exact Prod.ext h ((hs x hx).symm.trans ((congrArg f h).trans (hs y hy)))

private theorem section_pattern_bound {A B : Type} [Fintype A] [Fintype B]
    (S : Finset (A × B)) :
    ((Finset.univ : Finset (A → B)).filter
      (fun f => ∀ z ∈ S, f z.1 = z.2)).card * (Fintype.card B)^S.card ≤
        (Fintype.card B)^(Fintype.card A) := by
  classical
  let T := (Finset.univ : Finset (A → B)).filter (fun f => ∀ z ∈ S, f z.1 = z.2)
  change T.card * _ ≤ _
  by_cases hT : T.Nonempty
  · obtain ⟨f₀, hf₀⟩ := hT
    have h₀ : ∀ z ∈ S, f₀ z.1 = z.2 := (Finset.mem_filter.mp hf₀).2
    let D : Finset A := S.image Prod.fst
    have hD : D.card = S.card := Finset.card_image_of_injOn (section_fst_injOn f₀ h₀)
    let g : ↥T → (↥(Dᶜ) → B) := fun f a => f.val a.val
    have hg : Function.Injective g := by
      intro f f' he
      apply Subtype.ext
      funext a
      by_cases ha : a ∈ D
      · obtain ⟨z, hz, hza⟩ := Finset.mem_image.mp (show a ∈ S.image Prod.fst from ha)
        have h₁ := (Finset.mem_filter.mp (show f.val ∈ T from f.property)).2 z hz
        have h₂ := (Finset.mem_filter.mp (show f'.val ∈ T from f'.property)).2 z hz
        rw [← hza]
        exact h₁.trans h₂.symm
      · exact congrFun he ⟨a, Finset.mem_compl.mpr ha⟩
    have hle : T.card ≤ (Fintype.card B)^(Dᶜ).card := by
      rw [Finset.card_compl]
      simpa [Fintype.card_fun] using Fintype.card_le_of_injective g hg
    have hadd : (Dᶜ).card + S.card = Fintype.card A := by
      rw [← hD, Finset.card_compl]
      exact Nat.sub_add_cancel (Finset.card_le_univ D)
    calc
      _ ≤ (Fintype.card B)^(Dᶜ).card * (Fintype.card B)^S.card :=
        Nat.mul_le_mul_right _ hle
      _ = _ := by rw [← pow_add, hadd]
  · have hz : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
    simp [hz]

private theorem section_incidence_bound {A B J : Type} [Fintype A] [Fintype B]
    (F : Finset J) (p : J → Finset (A × B)) (s : ℕ)
    (hs : ∀ j ∈ F, (p j).card = s) :
    (∑ f : A → B, (F.filter (fun j => ∀ z ∈ p j, f z.1 = z.2)).card) *
        (Fintype.card B)^s ≤ Fintype.card (A → B) * F.card := by
  classical
  let R := fun (f : A → B) (j : J) => ∀ z ∈ p j, f z.1 = z.2
  have ht : (∑ f : A → B, (F.filter (R f)).card) =
      ∑ j ∈ F, ((Finset.univ : Finset (A → B)).filter (fun f => R f j)).card := by
    calc
      _ = ∑ f : A → B, ∑ j ∈ F, if R f j then (1 : ℕ) else 0 := by simp
      _ = ∑ j ∈ F, ∑ f : A → B, if R f j then (1 : ℕ) else 0 := Finset.sum_comm
      _ = _ := by simp
  change (∑ f : A → B, (F.filter (R f)).card) * _ ≤ _
  rw [ht, Finset.sum_mul]
  calc
    _ ≤ ∑ _j ∈ F, (Fintype.card B)^(Fintype.card A) := by
      apply Finset.sum_le_sum
      intro j hj
      simpa only [R, hs j hj] using section_pattern_bound (p j)
    _ = _ := by simp [Nat.mul_comm]

/-- Only independent sets on distinct fibers count against the certificate,
and only edges between distinct fibers count against the edge budget. -/
theorem sparse_transversal_of_few_partial_sections {A B : Type} [Fintype A] [Fintype B]
    [Nonempty B] (G : SimpleGraph (A × B)) (k : ℕ)
    (hfew : 2 * (((Finset.univ : Finset (A × B)).powersetCard k).filter
      (fun S : Finset (A × B) => G.IsIndepSet (S : Set (A × B)) ∧
        Set.InjOn Prod.fst (S : Set (A × B)))).card ≤ (Fintype.card B)^k) :
    ∃ f : A → B, let H := G.comap (fun a => (a, f a))
      (∀ S : Finset A, H.IsIndepSet (S : Set A) → S.card < k) ∧
        H.edgeFinset.card * (Fintype.card B)^2 ≤ 2 * (G.edgeFinset.filter
          (fun e => Set.InjOn Prod.fst (e.toFinset : Set (A × B)))).card := by
  classical
  let F : Finset (Finset (A × B)) := ((Finset.univ : Finset (A × B)).powersetCard k).filter
    (fun S : Finset (A × B) => G.IsIndepSet (S : Set (A × B)) ∧
      Set.InjOn Prod.fst (S : Set (A × B)))
  let U := G.edgeFinset.filter (fun e => Set.InjOn Prod.fst (e.toFinset : Set (A × B)))
  let q := Fintype.card B
  let N := Fintype.card (A → B)
  let i := fun f : A → B => (F.filter (fun S => ∀ z ∈ S, f z.1 = z.2)).card
  let E := fun f : A → B => U.filter (fun e => ∀ z ∈ e.toFinset, f z.1 = z.2)
  have hI : (∑ f, i f) * q^k ≤ N * F.card :=
    section_incidence_bound F id k (fun S hS =>
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2)
  have hedge (e : Sym2 (A × B)) (he : e ∈ G.edgeFinset) : e.toFinset.card = 2 := by
    induction e using Sym2.inductionOn with
    | _ x y =>
      have hxy : G.Adj x y := by simpa using he
      calc
        _ = ({x, y} : Finset (A × B)).card := by
          apply congrArg Finset.card
          ext v
          simp [eq_comm]
        _ = 2 := by simp [hxy.ne]
  have hE : (∑ f, (E f).card) * q^2 ≤ N * U.card :=
    section_incidence_bound U (fun e => e.toFinset) 2
      (fun e he => hedge e (Finset.mem_filter.mp (show e ∈ U from he)).1)
  have hhalf : 2 * (∑ f, i f) ≤ N := by
    by_contra! h
    have h₁ := Nat.mul_lt_mul_of_pos_right h (pow_pos (Fintype.card_pos : 0 < q) k)
    have h₂ := Nat.mul_le_mul_left 2 hI
    have h₃ := Nat.mul_le_mul_left N (show 2 * F.card ≤ q^k from hfew)
    nlinarith only [h₁, h₂, h₃]
  have hex : ∃ f, i f = 0 ∧ (E f).card * q^2 ≤ 2 * U.card := by
    by_contra hn
    let L := 2 * U.card + 1
    have hall (f : A → B) : L ≤ L * i f + (E f).card * q^2 := by
      by_cases hi : i f = 0
      · have hb : ¬ (E f).card * q^2 ≤ 2 * U.card := fun h => hn ⟨f, hi, h⟩
        dsimp [L]
        omega
      · have h := Nat.mul_le_mul_left L (show 1 ≤ i f by omega)
        simp only [mul_one] at h
        omega
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (A → B))) (fun f _ => hall f)
    simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Finset.card_univ,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hsum
    change N * L ≤ L * (∑ f, i f) + (∑ f, (E f).card) * q^2 at hsum
    have hmul := Nat.mul_le_mul_right L hhalf
    have hN : 0 < N := Fintype.card_pos
    dsimp only [L] at hsum hmul
    nlinarith only [hsum, hmul, hE, hN]
  obtain ⟨f, hi, he⟩ := hex
  let g := fun a : A => (a, f a)
  let H := G.comap g
  refine ⟨f, ?_, ?_⟩
  · intro S hS
    by_contra! hbad
    obtain ⟨C, hCS, hCk⟩ := Finset.exists_subset_card_eq hbad
    have hg : Function.Injective g := fun _ _ h => congrArg Prod.fst h
    have hc : ∀ z ∈ C.image g, f z.1 = z.2 := by
      intro z hz
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hz
      rfl
    have hCF : C.image g ∈ F := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_, section_fst_injOn f hc⟩
      · rw [Finset.card_image_of_injective _ hg, hCk]
      · intro x hx y hy hxy
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
        exact hS (hCS ha) (hCS hb) (fun h => hxy (congrArg g h))
    have hpos : 0 < i f :=
      Finset.card_pos.mpr ⟨C.image g, Finset.mem_filter.mpr ⟨hCF, hc⟩⟩
    omega
  · have hsub : H.edgeFinset ⊆ (E f).image (Sym2.map Prod.fst) := by
      intro z hz
      induction z using Sym2.inductionOn with
      | _ a b =>
        have hab : H.Adj a b := by simpa using hz
        have hc : ∀ v ∈ (s(g a, g b) : Sym2 (A × B)).toFinset, f v.1 = v.2 := by
          intro v hv
          have hv' : v = g a ∨ v = g b := by simpa [eq_comm] using hv
          rcases hv' with rfl | rfl <;> rfl
        have hm : s(g a, g b) ∈ U := by
          apply Finset.mem_filter.mpr
          refine ⟨?_, section_fst_injOn f hc⟩
          simpa using (show G.Adj (g a) (g b) from hab)
        exact Finset.mem_image.mpr
          ⟨s(g a, g b), Finset.mem_filter.mpr ⟨hm, hc⟩, rfl⟩
    exact (Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans Finset.card_image_le)).trans he

theorem few_independent_sets_sparse_transversal {A B : Type} [Fintype A] [Fintype B]
    [Nonempty B] (G : SimpleGraph (A × B)) (k : ℕ)
    (hfew : 2 * (((Finset.univ : Finset (A × B)).powersetCard k).filter
      (fun S : Finset (A × B) => G.IsIndepSet (S : Set (A × B)))).card ≤
        (Fintype.card B)^k) :
    ∃ f : A → B, let H := G.comap (fun a => (a, f a))
      (∀ S : Finset A, H.IsIndepSet (S : Set A) → S.card < k) ∧
        H.edgeFinset.card * (Fintype.card B)^2 ≤ 2 * G.edgeFinset.card := by
  classical
  let T := (Finset.univ : Finset (A × B)).powersetCard k
  have hsub : T.filter (fun S : Finset (A × B) => G.IsIndepSet (S : Set (A × B)) ∧
      Set.InjOn Prod.fst (S : Set (A × B))) ⊆
      T.filter (fun S : Finset (A × B) => G.IsIndepSet (S : Set (A × B))) := by
    intro S hS
    obtain ⟨hT, hi, _⟩ := Finset.mem_filter.mp hS
    exact Finset.mem_filter.mpr ⟨hT, hi⟩
  obtain ⟨f, hi, he⟩ := sparse_transversal_of_few_partial_sections G k
    ((Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)).trans hfew)
  have he' : (G.edgeFinset.filter (fun e =>
      Set.InjOn Prod.fst (e.toFinset : Set (A × B)))).card ≤ G.edgeFinset.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  exact ⟨f, hi, he.trans (Nat.mul_le_mul_left 2 he')⟩
```
