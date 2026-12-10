import NormalHirsch.Question93
import SubflagHirsch.Core

/-!
# Question 9.4 of Benedetti and Menara (arXiv:2611.08071v1), first alternative

Page 21: "Question 9.4. Let ∆ be a normal subflag complex of dimension d − 1 on n vertices, that
is, the (d − 1)-skeleton of a flag complex. Is diam(∆) ≤ n − d, or at least bounded by a
polynomial in n?"

Definitions, quoted from the paper:
* page 1: "Let ∆ be a pure simplicial complex of dimension d − 1. We write diam(∆) for the
  diameter of the dual graph G(∆) of ∆".
* page 7: "Throughout, ∆ is a (finite) pure simplicial complex of dimension d − 1 on a vertex
  set V with |V| = n. The dual graph G(∆) has the facets of ∆ as nodes, and its edges join facets
  that are adjacent, i.e. that share exactly d − 1 vertices; diam(∆) is its diameter."
* page 7, Lemma 3.1 (ii): "every clique of the 1-skeleton with at most s + 1 vertices is a face".
* page 1: normal complexes are "complexes ∆ where for every face σ, including the empty one, the
  facets containing σ induce a connected subgraph of G(∆)".
* page 2: "G₀ requires every clique with at most d vertices to be a face; the complexes with this
  property are precisely the subflag complexes".

`IsComplex`, `vertices`, `facets`, `IsPure`, `dualGraph`, `diam` and `IsNormal` are imported from
`NormalHirsch.Question93` (package `normal_hirsch`, the sibling folder on Question 9.3 of the same
paper), so both questions are stated with the same definitions. `IsSubflag` is new.
-/

namespace SubflagHirsch

open NormalHirsch

variable {N : ℕ}

/-- Subflag (the paper's G₀, page 2): every clique with at most d vertices is a face. A clique is
a set of vertices of Δ any two of which span an edge of Δ. -/
def IsSubflag (Δ : Finset (Finset (Fin N))) (d : ℕ) : Prop :=
  ∀ σ : Finset (Fin N), σ ⊆ vertices Δ →
    (∀ u ∈ σ, ∀ v ∈ σ, u ≠ v → ({u, v} : Finset (Fin N)) ∈ Δ) → σ.card ≤ d → σ ∈ Δ

/-- Question 9.4, first alternative, as a claim: every normal subflag complex of dimension d − 1
on n vertices has diam(Δ) ≤ n − d. -/
def Question94 : Prop :=
  ∀ (N d : ℕ) (Δ : Finset (Finset (Fin N))), IsComplex Δ → IsPure Δ d → IsNormal Δ d →
    IsSubflag Δ d → diam Δ d ≤ (vertices Δ).card - d

/-! ### The graph of a complex -/

/-- Two distinct vertices spanning an edge of Δ. -/
def eadj (Δ : Finset (Finset (Fin N))) (u v : Fin N) : Prop :=
  u ≠ v ∧ ({u, v} : Finset (Fin N)) ∈ Δ

/-- Being a vertex of Δ. -/
def isV (Δ : Finset (Finset (Fin N))) (v : Fin N) : Prop := v ∈ vertices Δ

theorem eadj_symm (Δ : Finset (Finset (Fin N))) : ∀ u v, eadj Δ u v → eadj Δ v u := by
  intro u v h
  refine ⟨h.1.symm, ?_⟩
  have h2 := h.2
  rw [Finset.pair_comm] at h2
  exact h2

theorem eadj_irrefl (Δ : Finset (Finset (Fin N))) : ∀ u, ¬ eadj Δ u u := fun _ h => h.1 rfl

theorem mem_vertices {Δ : Finset (Finset (Fin N))} {v : Fin N} :
    v ∈ vertices Δ ↔ ∃ σ ∈ Δ, v ∈ σ := Finset.mem_biUnion

theorem face_clq {Δ : Finset (Finset (Fin N))} (hΔ : IsComplex Δ) {σ : Finset (Fin N)}
    (hσ : σ ∈ Δ) : IsClq (eadj Δ) (isV Δ) σ := by
  refine ⟨fun v hv => mem_vertices.mpr ⟨σ, hσ, hv⟩, fun u hu v hv huv => ⟨huv, ?_⟩⟩
  refine hΔ.2 σ hσ _ (Finset.mem_powerset.mpr ?_)
  intro w hw
  rcases Finset.mem_insert.mp hw with h | h
  · rw [h]; exact hu
  · rw [Finset.mem_singleton.mp h]; exact hv

theorem clq_face {Δ : Finset (Finset (Fin N))} {d : ℕ} (hsf : IsSubflag Δ d)
    {C : Finset (Fin N)} (hC : IsClq (eadj Δ) (isV Δ) C) (hcard : C.card ≤ d) : C ∈ Δ :=
  hsf C (fun v hv => hC.1 v hv) (fun u hu v hv huv => (hC.2 u hu v hv huv).2) hcard

theorem exists_facet {Δ : Finset (Finset (Fin N))} {σ : Finset (Fin N)} (hσ : σ ∈ Δ) :
    ∃ F ∈ facets Δ, σ ⊆ F := by
  obtain ⟨F, hF, hmax⟩ := Finset.exists_max_image (Δ.filter (fun τ => σ ⊆ τ)) Finset.card
    ⟨σ, Finset.mem_filter.mpr ⟨hσ, Finset.Subset.refl σ⟩⟩
  have hF' := Finset.mem_filter.mp hF
  refine ⟨F, Finset.mem_filter.mpr ⟨hF'.1, ?_⟩, hF'.2⟩
  intro τ hτ hFτ
  have h1 := hmax τ (Finset.mem_filter.mpr ⟨hτ, Finset.Subset.trans hF'.2 hFτ⟩)
  exact (Finset.eq_of_subset_of_card_le hFτ h1).symm

/-- In a pure subflag complex the facets are exactly the cliques with d vertices. -/
theorem facet_iff {Δ : Finset (Finset (Fin N))} {d : ℕ} (hΔ : IsComplex Δ) (hp : IsPure Δ d)
    (hsf : IsSubflag Δ d) {F : Finset (Fin N)} :
    F ∈ facets Δ ↔ IsClq (eadj Δ) (isV Δ) F ∧ F.card = d := by
  constructor
  · intro hF
    exact ⟨face_clq hΔ (Finset.mem_filter.mp hF).1, hp F hF⟩
  · intro hF
    have hFΔ : F ∈ Δ := clq_face hsf hF.1 (le_of_eq hF.2)
    refine Finset.mem_filter.mpr ⟨hFΔ, ?_⟩
    intro τ hτ hFτ
    obtain ⟨G, hG, hτG⟩ := exists_facet hτ
    have h1 := hp G hG
    have h2 := Finset.card_le_card hτG
    have h3 := hF.2
    exact (Finset.eq_of_subset_of_card_le hFτ (by omega)).symm

/-- Along a walk in the dual graph induced on the facets containing `K`, the vertices outside `K`
stay connected inside the common neighbourhood of `K`. -/
theorem walk_rt {Δ : Finset (Finset (Fin N))} {d : ℕ} (hΔ : IsComplex Δ) (hp : IsPure Δ d)
    (hsf : IsSubflag Δ d) {K : Finset (Fin N)} (hKd : K.card + 2 ≤ d)
    {X Y : ↥{F : {F // F ∈ facets Δ} | K ⊆ F.1}}
    (p : ((dualGraph Δ d).induce {F : {F // F ∈ facets Δ} | K ⊆ F.1}).Walk X Y) :
    ∀ a ∈ X.1.1, a ∉ K → ∀ b ∈ Y.1.1, b ∉ K →
      RT (eadj Δ) (Nb (eadj Δ) (isV Δ) K) b a := by
  have key : ∀ (Z : ↥{F : {F // F ∈ facets Δ} | K ⊆ F.1}), ∀ a ∈ Z.1.1, a ∉ K →
      ∀ c ∈ Z.1.1, c ∉ K → ∀ b, RT (eadj Δ) (Nb (eadj Δ) (isV Δ) K) b c →
      RT (eadj Δ) (Nb (eadj Δ) (isV Δ) K) b a := by
    intro Z a ha haK c hc hcK b hr
    have hZ : IsClq (eadj Δ) (isV Δ) Z.1.1 := ((facet_iff hΔ hp hsf).mp Z.1.2).1
    have hKZ : K ⊆ Z.1.1 := Z.2
    by_cases hac : a = c
    · rw [hac]; exact hr
    · exact RT.head ((clq_mem_or_nb hZ hKZ a ha).resolve_left haK)
        ((clq_mem_or_nb hZ hKZ c hc).resolve_left hcK) (hZ.2 a ha c hc hac) hr
  induction p with
  | nil =>
    intro a ha haK b hb hbK
    exact key _ a ha haK b hb hbK b RT.refl
  | @cons X Z Y h p ih =>
    intro a ha haK b hb hbK
    have hadj : (dualGraph Δ d).Adj X.1 Z.1 := h
    have hcard : (X.1.1 ∩ Z.1.1).card = d - 1 := hadj.2
    obtain ⟨c, hc, hcK⟩ : ∃ c ∈ X.1.1 ∩ Z.1.1, c ∉ K := by
      by_contra hno
      have hss : X.1.1 ∩ Z.1.1 ⊆ K := by
        intro w hw
        by_contra hwK
        exact hno ⟨w, hw, hwK⟩
      have h1 := Finset.card_le_card hss
      omega
    exact key X a ha haK c (Finset.mem_inter.mp hc).1 hcK b
      (ih c (Finset.mem_inter.mp hc).2 hcK b hb hbK)

/-- Normality gives the connectivity hypothesis of the core lemma. -/
theorem conn_of_normal {Δ : Finset (Finset (Fin N))} {d : ℕ} (hΔ : IsComplex Δ)
    (hp : IsPure Δ d) (hn : IsNormal Δ d) (hsf : IsSubflag Δ d) :
    ConnHyp (eadj Δ) (isV Δ) d := by
  intro K hK hKd u v hu hv
  have hKΔ : K ∈ Δ := clq_face hsf hK (by omega)
  have ext : ∀ w, Nb (eadj Δ) (isV Δ) K w → ∃ F ∈ facets Δ, insert w K ⊆ F := by
    intro w hw
    have h1 : IsClq (eadj Δ) (isV Δ) (insert w K) := clq_insert (eadj_symm Δ) hK hw
    have h2 : (insert w K).card ≤ d := by
      rw [card_ins (nb_not_mem (eadj_irrefl Δ) hw)]
      omega
    exact exists_facet (clq_face hsf h1 h2)
  obtain ⟨Fu, hFu, hsu⟩ := ext u hu
  obtain ⟨Fv, hFv, hsv⟩ := ext v hv
  have hKu : K ⊆ Fu := fun w hw => hsu (Finset.mem_insert_of_mem hw)
  have hKv : K ⊆ Fv := fun w hw => hsv (Finset.mem_insert_of_mem hw)
  obtain ⟨p⟩ := (hn K hKΔ).preconnected ⟨⟨Fu, hFu⟩, hKu⟩ ⟨⟨Fv, hFv⟩, hKv⟩
  exact walk_rt hΔ hp hsf hKd p u (hsu (Finset.mem_insert_self u K))
    (nb_not_mem (eadj_irrefl Δ) hu) v (hsv (Finset.mem_insert_self v K))
    (nb_not_mem (eadj_irrefl Δ) hv)

/-- A facet walk of the core lemma is a walk in the dual graph. -/
theorem fw_walk {Δ : Finset (Finset (Fin N))} {d : ℕ} (hΔ : IsComplex Δ) (hp : IsPure Δ d)
    (hsf : IsSubflag Δ d) {A : Finset (Fin N)} (hA : A ∈ facets Δ) {F X : Finset (Fin N)} {m : ℕ}
    (h : FW (eadj Δ) (isV Δ) A F X m) :
    ∃ (hF : F ∈ facets Δ) (p : (dualGraph Δ d).Walk ⟨A, hA⟩ ⟨F, hF⟩), p.length = m := by
  induction h with
  | refl => exact ⟨hA, SimpleGraph.Walk.nil, rfl⟩
  | @step F' X m v u hfw hv hu huX hc ih =>
    obtain ⟨hF', p, hpl⟩ := ih
    have hF'd : F'.card = d := ((facet_iff hΔ hp hsf).mp hF').2
    have hcard : (insert u (F'.erase v)).card = d := by
      rw [card_swap hv hu]; exact hF'd
    have hF'' : insert u (F'.erase v) ∈ facets Δ := (facet_iff hΔ hp hsf).mpr ⟨hc, hcard⟩
    have hinter : F' ∩ insert u (F'.erase v) = F'.erase v := by
      ext w
      constructor
      · intro hw
        have h1 := (Finset.mem_inter.mp hw).1
        have h2 := (Finset.mem_inter.mp hw).2
        rcases Finset.mem_insert.mp h2 with e | e
        · exact (hu (by rw [← e]; exact h1)).elim
        · exact e
      · intro hw
        exact Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hw, Finset.mem_insert_of_mem hw⟩
    have hadj : (dualGraph Δ d).Adj ⟨F', hF'⟩ ⟨insert u (F'.erase v), hF''⟩ := by
      refine ⟨fun e => hu ?_, ?_⟩
      · have e' : F' = insert u (F'.erase v) := congrArg Subtype.val e
        rw [e']
        exact Finset.mem_insert_self _ _
      · show (F' ∩ insert u (F'.erase v)).card = d - 1
        rw [hinter, Finset.card_erase_of_mem hv, hF'd]
    refine ⟨hF'', p.concat hadj, ?_⟩
    rw [SimpleGraph.Walk.length_concat, hpl]

theorem card_union_disj {s t : Finset (Fin N)} (h : ∀ w ∈ s, w ∉ t) :
    (s ∪ t).card = s.card + t.card := by
  have hd : Disjoint s t := Finset.disjoint_left.mpr (fun a ha => h a ha)
  exact Finset.card_union_of_disjoint hd

/-- Any two facets of a normal subflag complex of dimension d − 1 on n vertices are joined by a
walk of length at most n − d in the dual graph (stated without truncated subtraction). -/
theorem hirsch_walk (N d : ℕ) (Δ : Finset (Finset (Fin N))) (hΔ : IsComplex Δ) (hp : IsPure Δ d)
    (hn : IsNormal Δ d) (hsf : IsSubflag Δ d) (A B : {F // F ∈ facets Δ}) :
    ∃ p : (dualGraph Δ d).Walk A B, p.length + d ≤ (vertices Δ).card := by
  obtain ⟨A, hA⟩ := A
  obtain ⟨B, hB⟩ := B
  have hA' := (facet_iff hΔ hp hsf).mp hA
  have hB' := (facet_iff hΔ hp hsf).mp hB
  obtain ⟨X, m, hfw⟩ := core (eadj_symm Δ) (eadj_irrefl Δ)
    (lv_of_conn (conn_of_normal hΔ hp hn hsf)) A B hA'.1 hA'.2 hB'.1 hB'.2
  obtain ⟨hB2, p, hpl⟩ := fw_walk hΔ hp hsf hA hfw
  refine ⟨p, ?_⟩
  have hXm : X.card = m := hfw.card_X
  have hdisj : ∀ w ∈ X, w ∉ B := hfw.disj
  have hXv : ∀ w ∈ X, isV Δ w := hfw.vx hA'.1
  have hsub : X ∪ B ⊆ vertices Δ := by
    intro w hw
    rcases Finset.mem_union.mp hw with h | h
    · exact hXv w h
    · exact hB'.1.1 w h
  have h1 := card_union_disj hdisj
  have h2 := Finset.card_le_card hsub
  have h3 := hB'.2
  omega

/-- The same with the diameter: diam(Δ) + d ≤ n. -/
theorem hirsch_diam_add (N d : ℕ) (Δ : Finset (Finset (Fin N))) (hΔ : IsComplex Δ)
    (hp : IsPure Δ d) (hn : IsNormal Δ d) (hsf : IsSubflag Δ d) :
    diam Δ d + d ≤ (vertices Δ).card := by
  obtain ⟨σ, hσ⟩ := hΔ.1
  obtain ⟨F₀, hF₀, _⟩ := exists_facet hσ
  have : Nonempty {F // F ∈ facets Δ} := ⟨⟨F₀, hF₀⟩⟩
  obtain ⟨u, v, huv⟩ := (dualGraph Δ d).exists_dist_eq_diam
  obtain ⟨p, hpl⟩ := hirsch_walk N d Δ hΔ hp hn hsf u v
  have h1 : (dualGraph Δ d).dist u v ≤ p.length := SimpleGraph.dist_le p
  unfold diam
  omega

/-- Question 9.4, first alternative, has a positive answer: every normal subflag complex of
dimension d − 1 on n vertices has diam(Δ) ≤ n − d. -/
theorem question94 : Question94 := by
  intro N d Δ hΔ hp hn hsf
  have h := hirsch_diam_add N d Δ hΔ hp hn hsf
  omega

end SubflagHirsch
