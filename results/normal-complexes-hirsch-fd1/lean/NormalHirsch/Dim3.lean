import NormalHirsch.Beyond105

/-!
# Question 9.3 in dimension 3

Benedetti and Menara (arXiv:2611.08071v1), page 21: "Question 9.3. Do normal complexes with
fd(∆) = 1 satisfy the Hirsch bound? By Main Theorem B and Proposition 8.3, the maximum of diam(∆)
over normal 3-dimensional complexes with fd = 1 on n vertices lies between n − 7 (for n ≥ 14) and
2(n − 4)."

`Question93Dim3` is `Question93` with the dimension fixed to 3, that is d = 4, the case the sentence
after the question has in view. It uses the definitions of `NormalHirsch/Question93.lean` unchanged:
they are stated for every `N` and `d`. `not_question93_dim3` refutes it with a pure 3-dimensional
complex on 10 vertices with 14 facets, normal (the empty face included), with fd = 1, in which the
facets 0127 and 3459 are at distance 7 > 6 = n − d in the dual graph.

The certificates are small. Flagness of every link of a nonempty face reduces to three checks on the
facets (`link_flag_dim3`), normality to a breadth-first search inside the star of every face
(`normal_of_bfs`), the lower bound on the distance to a level function that rises by at most one
along each edge of the dual graph (`level_le_dist`), and the upper bound to an explicit walk.
-/

open Finset

namespace NormalHirsch

variable {N : ℕ}

/-! ### Flagness of the links of nonempty faces in dimension at most 3 -/

/-- No edge uv has a triangle abc in its link: there are no five distinct vertices u, v, a, b, c
and generators F ⊇ {u, v, a, b}, G ⊇ {u, v, a, c}, H ⊇ {u, v, b, c}. -/
def EdgeLinkTriFree (cf : Finset (Finset (Fin N))) : Prop :=
  ∀ F ∈ cf, ∀ u ∈ F, ∀ v ∈ F, u ≠ v → ∀ a ∈ F, u ≠ a → v ≠ a → ∀ b ∈ F, u ≠ b → v ≠ b → a ≠ b →
    ∀ G ∈ cf, u ∈ G → v ∈ G → a ∈ G → ∀ c ∈ G, u ≠ c → v ≠ c → a ≠ c → b ≠ c →
    ∀ H ∈ cf, u ∈ H → v ∈ H → b ∈ H → c ∈ H → False

/-- Every triangle abc in the 1-skeleton of the link of a vertex v (generators containing
{v, a, b}, {v, a, c} and {v, b, c}) is a face of that link: some generator contains {v, a, b, c}. -/
def VertexLinkTriFilled (cf : Finset (Finset (Fin N))) : Prop :=
  ∀ F ∈ cf, ∀ v ∈ F, ∀ a ∈ F, v ≠ a → ∀ b ∈ F, v ≠ b → a ≠ b →
    ∀ G ∈ cf, v ∈ G → a ∈ G → ∀ c ∈ G, v ≠ c → a ≠ c → b ≠ c →
    ∀ H ∈ cf, v ∈ H → b ∈ H → c ∈ H → ∃ K ∈ cf, v ∈ K ∧ a ∈ K ∧ b ∈ K ∧ c ∈ K

/-- No vertex v has the boundary of a tetrahedron abcd in its link: there are no five distinct
vertices and generators containing {v, a, b, c}, {v, a, b, d}, {v, a, c, d}, {v, b, c, d}. -/
def VertexLinkTetFree (cf : Finset (Finset (Fin N))) : Prop :=
  ∀ F ∈ cf, ∀ v ∈ F, ∀ a ∈ F, v ≠ a → ∀ b ∈ F, v ≠ b → a ≠ b → ∀ c ∈ F, v ≠ c → a ≠ c → b ≠ c →
    ∀ G ∈ cf, v ∈ G → a ∈ G → b ∈ G → ∀ d ∈ G, v ≠ d → a ≠ d → b ≠ d → c ≠ d →
    ∀ H ∈ cf, v ∈ H → a ∈ H → c ∈ H → d ∈ H → ∀ I ∈ cf, v ∈ I → b ∈ I → c ∈ I → d ∈ I → False

/-- `Decidable (∀ a ∈ s, p a)` from a decision procedure for `p`, given explicitly. -/
def decBall {α : Type*} (s : Finset α) (p : α → Prop) (h : ∀ a, Decidable (p a)) :
    Decidable (∀ a ∈ s, p a) :=
  @Finset.decidableDforallFinset _ s (fun a _ => p a) (fun a _ => h a)

-- As for `NoTri` in `NormalHirsch/Beyond105.lean`, every step of these instances is given
-- explicitly, so that no instance search runs over a long chain of implications.
set_option linter.unusedVariables false in
instance (cf : Finset (Finset (Fin N))) : Decidable (EdgeLinkTriFree cf) :=
  decBall cf _ fun F => decBall F _ fun u => decBall F _ fun v => decImp inferInstance <|
  decBall F _ fun a => decImp inferInstance <| decImp inferInstance <|
  decBall F _ fun b => decImp inferInstance <| decImp inferInstance <| decImp inferInstance <|
  decBall cf _ fun G => decImp inferInstance <| decImp inferInstance <| decImp inferInstance <|
  decBall G _ fun c => decImp inferInstance <| decImp inferInstance <| decImp inferInstance <|
    decImp inferInstance <|
  decBall cf _ fun H => decImp inferInstance <| decImp inferInstance <| decImp inferInstance <|
    decImp inferInstance <| (inferInstance : Decidable False)

set_option linter.unusedVariables false in
instance (cf : Finset (Finset (Fin N))) : Decidable (VertexLinkTriFilled cf) :=
  decBall cf _ fun F => decBall F _ fun v => decBall F _ fun a => decImp inferInstance <|
  decBall F _ fun b => decImp inferInstance <| decImp inferInstance <|
  decBall cf _ fun G => decImp inferInstance <| decImp inferInstance <|
  decBall G _ fun c => decImp inferInstance <| decImp inferInstance <| decImp inferInstance <|
  decBall cf _ fun H => decImp inferInstance <| decImp inferInstance <| decImp inferInstance <|
    (inferInstance : Decidable (∃ K ∈ cf, v ∈ K ∧ a ∈ K ∧ b ∈ K ∧ c ∈ K))

set_option linter.unusedVariables false in
instance (cf : Finset (Finset (Fin N))) : Decidable (VertexLinkTetFree cf) :=
  decBall cf _ fun F => decBall F _ fun v => decBall F _ fun a => decImp inferInstance <|
  decBall F _ fun b => decImp inferInstance <| decImp inferInstance <|
  decBall F _ fun c => decImp inferInstance <| decImp inferInstance <| decImp inferInstance <|
  decBall cf _ fun G => decImp inferInstance <| decImp inferInstance <| decImp inferInstance <|
  decBall G _ fun d => decImp inferInstance <| decImp inferInstance <| decImp inferInstance <|
    decImp inferInstance <|
  decBall cf _ fun H => decImp inferInstance <| decImp inferInstance <| decImp inferInstance <|
    decImp inferInstance <|
  decBall cf _ fun I => decImp inferInstance <| decImp inferInstance <| decImp inferInstance <|
    decImp inferInstance <| (inferInstance : Decidable False)

/-- In the complex generated by `cf`, the link of every nonempty face is flag when the three checks
above hold. A minimal nonface M of lk(σ) with at least three elements is disjoint from σ, and each
proper subset τ of M has τ ∪ σ in a generator. Pick v ∈ σ. If M has four elements a, b, c, d or
more, the triples of {a, b, c, d} with v give the configuration `VertexLinkTetFree` excludes. If
M = {a, b, c} and σ has a second vertex u, the pairs of M with u and v give the configuration
`EdgeLinkTriFree` excludes. If σ = {v}, `VertexLinkTriFilled` puts M ∪ σ in a generator, so M is
in the link after all. -/
theorem link_flag_dim3 (cf : Finset (Finset (Fin N))) (hA : EdgeLinkTriFree cf)
    (hB : VertexLinkTriFilled cf) (hC : VertexLinkTetFree cf)
    (σ : Finset (Fin N)) (hσ : σ ∈ cf.biUnion Finset.powerset) (hne : σ ≠ ∅) :
    IsFlag (link (cf.biUnion Finset.powerset) σ) := by
  let Δ := cf.biUnion Finset.powerset
  change IsFlag (link Δ σ)
  obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have down {s t : Finset (Fin N)} (hs : s ∈ Δ) (ht : t ⊆ s) : t ∈ Δ := by
    obtain ⟨F, hF, hsF⟩ := (mem_gen cf s).mp hs
    refine (mem_gen cf t).mpr ⟨F, hF, ?_⟩
    intro x hx
    exact hsF (ht hx)
  intro M _ hM
  rcases hM with ⟨hsub, hnot, hmin⟩
  -- M is disjoint from σ.
  have hdisj : ∀ x ∈ M, x ∉ σ := by
    intro x hx hxσ
    obtain ⟨t, ht, hxt⟩ := Finset.mem_biUnion.mp (hsub hx)
    simp only [link, Finset.mem_filter] at ht
    exact Finset.disjoint_left.mp ht.2.1 hxt hxσ
  -- Each proper subset τ of M has τ ∪ σ inside a generator.
  have hface : ∀ τ ⊆ M, τ ≠ M → ∃ F ∈ cf, τ ⊆ F ∧ σ ⊆ F := by
    intro τ hτ hτM
    have h := hmin τ (Finset.mem_powerset.mpr hτ) hτM
    simp only [link, Finset.mem_filter] at h
    obtain ⟨F, hF, hsF⟩ := (mem_gen cf _).mp h.2.2
    exact ⟨F, hF, fun x hx => hsF (Finset.mem_union.mpr (Or.inl hx)),
      fun x hx => hsF (Finset.mem_union.mpr (Or.inr hx))⟩
  by_contra h2
  rcases Nat.lt_or_ge M.card 3 with hlt | hge
  · rcases (show M.card = 0 ∨ M.card = 1 by omega) with h0 | h1
    · rw [Finset.card_eq_zero.mp h0] at hnot
      apply hnot
      simp only [link, Finset.mem_filter, Finset.empty_union]
      exact ⟨down hσ (Finset.empty_subset _), Finset.disjoint_empty_left _, hσ⟩
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
      apply hnot
      obtain ⟨t, ht, hat⟩ := Finset.mem_biUnion.mp (hsub (Finset.mem_singleton_self a))
      have hst : ({a} : Finset (Fin N)) ⊆ t := Finset.singleton_subset_iff.mpr hat
      simp only [link, Finset.mem_filter] at ht ⊢
      refine ⟨down ht.1 hst, Finset.disjoint_of_subset_left hst ht.2.1, down ht.2.2 ?_⟩
      exact Finset.union_subset_union hst (Finset.Subset.refl _)
  · obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < M.card by omega)
    have hA' := Finset.card_erase_of_mem ha
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < (M.erase a).card by omega)
    have hB' := Finset.card_erase_of_mem hb
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (show 0 < ((M.erase a).erase b).card by omega)
    obtain ⟨hba, hbM⟩ := Finset.mem_erase.mp hb
    obtain ⟨hcb, hcA⟩ := Finset.mem_erase.mp hc
    obtain ⟨hca, hcM⟩ := Finset.mem_erase.mp hcA
    have hva : v ≠ a := fun e => hdisj a ha (e ▸ hv)
    have hvb : v ≠ b := fun e => hdisj b hbM (e ▸ hv)
    have hvc : v ≠ c := fun e => hdisj c hcM (e ▸ hv)
    -- pairs of M are proper subsets of M
    have pair {x y : Fin N} (hx : x ∈ M) (hy : y ∈ M) :
        ∃ F ∈ cf, x ∈ F ∧ y ∈ F ∧ σ ⊆ F := by
      have hsubxy : ({x, y} : Finset (Fin N)) ⊆ M := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hx
        · rw [Finset.mem_singleton.mp hz]; exact hy
      have hne' : ({x, y} : Finset (Fin N)) ≠ M := by
        intro e
        have := Finset.card_le_two (a := x) (b := y)
        rw [e] at this
        omega
      obtain ⟨F, hF, hxyF, hσF⟩ := hface _ hsubxy hne'
      exact ⟨F, hF, hxyF (Finset.mem_insert_self _ _),
        hxyF (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hσF⟩
    rcases Nat.lt_or_ge M.card 4 with h3 | h4
    · -- M = {a, b, c}
      have hMeq : ({a, b, c} : Finset (Fin N)) = M := by
        apply Finset.eq_of_subset_of_card_le
        · intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact ha
          · exact hbM
          · exact hcM
        · rw [Finset.card_eq_three.mpr ⟨a, b, c, hba.symm, hca.symm, hcb.symm, rfl⟩]
          omega
      obtain ⟨F, hF, haF, hbF, hσF⟩ := pair ha hbM
      obtain ⟨G, hG, haG, hcG, hσG⟩ := pair ha hcM
      obtain ⟨H, hH, hbH, hcH, hσH⟩ := pair hbM hcM
      by_cases hu : ∃ u ∈ σ, u ≠ v
      · obtain ⟨u, huσ, huv⟩ := hu
        have hua : u ≠ a := fun e => hdisj a ha (e ▸ huσ)
        have hub : u ≠ b := fun e => hdisj b hbM (e ▸ huσ)
        have huc : u ≠ c := fun e => hdisj c hcM (e ▸ huσ)
        exact hA F hF u (hσF huσ) v (hσF hv) huv a haF hua hva b hbF hub hvb hba.symm
          G hG (hσG huσ) (hσG hv) haG c hcG huc hvc hca.symm hcb.symm
          H hH (hσH huσ) (hσH hv) hbH hcH
      · have hu' : ∀ z ∈ σ, z = v := fun z hz => by
          by_contra hzv
          exact hu ⟨z, hz, hzv⟩
        obtain ⟨K, hK, hvK, haK, hbK, hcK⟩ := hB F hF v (hσF hv) a haF hva b hbF hvb hba.symm
          G hG (hσG hv) haG c hcG hvc hca.symm hcb.symm H hH (hσH hv) hbH hcH
        apply hnot
        rw [← hMeq]
        have habcK : ({a, b, c} : Finset (Fin N)) ⊆ K := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact haK
          · exact hbK
          · exact hcK
        simp only [link, Finset.mem_filter]
        refine ⟨(mem_gen cf _).mpr ⟨K, hK, habcK⟩, ?_, (mem_gen cf _).mpr ⟨K, hK, ?_⟩⟩
        · rw [hMeq]
          exact Finset.disjoint_left.mpr hdisj
        · intro z hz
          rcases Finset.mem_union.mp hz with hz | hz
          · exact habcK hz
          · rw [hu' z hz]; exact hvK
    · -- M has a fourth element d
      have hC' := Finset.card_erase_of_mem hc
      obtain ⟨d, hd⟩ := Finset.card_pos.mp (show 0 < (((M.erase a).erase b).erase c).card by omega)
      obtain ⟨hdc, hdB⟩ := Finset.mem_erase.mp hd
      obtain ⟨hdb, hdA⟩ := Finset.mem_erase.mp hdB
      obtain ⟨hda, hdM⟩ := Finset.mem_erase.mp hdA
      have hvd : v ≠ d := fun e => hdisj d hdM (e ▸ hv)
      have triple {x y z : Fin N} (hx : x ∈ M) (hy : y ∈ M) (hz : z ∈ M) :
          ∃ F ∈ cf, x ∈ F ∧ y ∈ F ∧ z ∈ F ∧ σ ⊆ F := by
        have hsubxyz : ({x, y, z} : Finset (Fin N)) ⊆ M := by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · exact hx
          · exact hy
          · exact hz
        have hne' : ({x, y, z} : Finset (Fin N)) ≠ M := by
          intro e
          have := Finset.card_le_three (a := x) (b := y) (c := z)
          rw [e] at this
          omega
        obtain ⟨F, hF, hF', hσF⟩ := hface _ hsubxyz hne'
        exact ⟨F, hF, hF' (by simp), hF' (by simp), hF' (by simp), hσF⟩
      obtain ⟨F, hF, haF, hbF, hcF, hσF⟩ := triple ha hbM hcM
      obtain ⟨G, hG, haG, hbG, hdG, hσG⟩ := triple ha hbM hdM
      obtain ⟨H, hH, haH, hcH, hdH, hσH⟩ := triple ha hcM hdM
      obtain ⟨I, hI, hbI, hcI, hdI, hσI⟩ := triple hbM hcM hdM
      exact hC F hF v (hσF hv) a haF hva b hbF hvb hba.symm c hcF hvc hca.symm hcb.symm
        G hG (hσG hv) haG hbG d hdG hvd hda.symm hdb.symm hdc.symm
        H hH (hσH hv) haH hcH hdH I hI (hσI hv) hbI hcI hdI

/-- A level function that rises by at most one along each edge bounds the distance below. -/
theorem level_le_dist (Δ : Finset (Finset (Fin N))) (d : ℕ) (lv : Finset (Fin N) → ℕ)
    (hc : (dualGraph Δ d).Connected)
    (hadj : ∀ F G : {F // F ∈ facets Δ}, (dualGraph Δ d).Adj F G → lv G.1 ≤ lv F.1 + 1)
    (F G : {F // F ∈ facets Δ}) : lv G.1 ≤ lv F.1 + (dualGraph Δ d).dist F G := by
  let Γ := dualGraph Δ d
  have walk_bound {x y : {F // F ∈ facets Δ}} (p : Γ.Walk x y) :
      lv y.1 ≤ lv x.1 + p.length := by
    induction p with
    | nil => exact Nat.le_refl _
    | cons he p ih =>
      have hstep := hadj _ _ he
      rw [SimpleGraph.Walk.length_cons]
      omega
  obtain ⟨p, hp⟩ := (hc.preconnected F G).exists_walk_length_eq_dist
  have := walk_bound p
  rw [hp] at this
  exact this

end NormalHirsch

namespace NormalHirsch

-- The kernel checks below are finite computations on the 14 facets.
set_option maxHeartbeats 4000000

/-! ### The witness -/

/-- The 14 facets A, …, N with their breadth-first level from A = 0127:
A | B C | D E | F G | H I | J K | L M | N. -/
def w3Table : List (Finset (Fin 10) × ℕ) :=
  [({0, 1, 2, 7}, 0), ({0, 2, 5, 7}, 1), ({1, 2, 3, 7}, 1), ({0, 2, 5, 8}, 2), ({1, 3, 6, 7}, 2),
   ({0, 5, 6, 8}, 3), ({1, 3, 6, 8}, 3), ({0, 3, 6, 8}, 4), ({1, 5, 6, 8}, 4), ({0, 3, 4, 8}, 5),
   ({1, 5, 6, 9}, 5), ({0, 3, 4, 9}, 6), ({1, 4, 5, 9}, 6), ({3, 4, 5, 9}, 7)]

/-- The 14 facets, as a list. -/
def w3List : List (Finset (Fin 10)) := w3Table.map Prod.fst

/-- The 14 facets 0127, 0257, 1237, 0258, 1367, 0568, 1368, 0368, 1568, 0348, 1569, 0349, 1459,
3459. -/
def w3Facets : Finset (Finset (Fin 10)) := w3List.toFinset

theorem mem_w3Facets {F : Finset (Fin 10)} : F ∈ w3Facets ↔ F ∈ w3List :=
  List.mem_toFinset

theorem w3Facets_card : w3Facets.card = 14 := by decide +kernel

/-- The witness: the complex generated by the 14 facets. -/
def Δ₃ : Finset (Finset (Fin 10)) := w3Facets.biUnion Finset.powerset

theorem mem_Δ₃ (σ : Finset (Fin 10)) : σ ∈ Δ₃ ↔ ∃ F ∈ w3Facets, σ ⊆ F := mem_gen _ σ

theorem facetA : ({0, 1, 2, 7} : Finset (Fin 10)) ∈ w3Facets :=
  mem_w3Facets.2 (by decide +kernel)

theorem facetN : ({3, 4, 5, 9} : Finset (Fin 10)) ∈ w3Facets :=
  mem_w3Facets.2 (by decide +kernel)

theorem Δ₃_complex : IsComplex Δ₃ := gen_complex _ ⟨_, facetA⟩

theorem w3_antichain_list : ∀ F ∈ w3List, ∀ G ∈ w3List, F ⊆ G → F = G :=
  forall2_of_all (l := w3List) (p := fun F G : Finset (Fin 10) => F ⊆ G → F = G) (by decide +kernel)

theorem Δ₃_facets : facets Δ₃ = w3Facets :=
  facets_gen _ fun F hF G hG => w3_antichain_list F (mem_w3Facets.1 hF) G (mem_w3Facets.1 hG)

theorem w3_card_list : ∀ F ∈ w3List, F.card = 4 :=
  forall_of_all (l := w3List) (p := fun F : Finset (Fin 10) => F.card = 4) (by decide +kernel)

theorem Δ₃_pure : IsPure Δ₃ 4 := by
  intro F hF
  rw [Δ₃_facets] at hF
  exact w3_card_list F (mem_w3Facets.1 hF)

theorem w3_covers : ∀ v : Fin 10, ∃ F ∈ w3List, v ∈ F := by decide +kernel

theorem Δ₃_vertices : vertices Δ₃ = univ := by
  ext v
  simp only [vertices, Finset.mem_biUnion, id, Finset.mem_univ, iff_true]
  obtain ⟨F, hF, hv⟩ := w3_covers v
  exact ⟨{v}, (mem_Δ₃ _).2 ⟨F, mem_w3Facets.2 hF, Finset.singleton_subset_iff.2 hv⟩,
    Finset.mem_singleton_self v⟩

theorem Δ₃_card : (vertices Δ₃).card = 10 := by
  rw [Δ₃_vertices, Finset.card_univ, Fintype.card_fin]

/-! #### fd = 1 -/

/-- {0, 1, 3} lies in no facet. -/
theorem w3_013_not_face : ∀ F ∈ w3List, ¬ ({0, 1, 3} : Finset (Fin 10)) ⊆ F :=
  forall_of_all (l := w3List) (p := fun F : Finset (Fin 10) => ¬ ({0, 1, 3} : Finset (Fin 10)) ⊆ F)
    (by decide +kernel)

/-- Each edge of {0, 1, 3} lies in a facet (01 in 0127, 03 in 0368, 13 in 1237). -/
theorem w3_013_edges : ∀ x : Fin 10, x ∈ ({0, 1, 3} : Finset (Fin 10)) →
    ∃ F ∈ w3List, ({0, 1, 3} : Finset (Fin 10)).erase x ⊆ F := by
  decide +kernel

/-- {0, 1, 3} is a minimal nonface of Δ₃ with three elements, so Δ₃ is not flag. -/
theorem Δ₃_not_flag : ¬ IsFlag Δ₃ := by
  intro h
  have hM : IsMinNonface Δ₃ {0, 1, 3} := by
    refine ⟨by rw [Δ₃_vertices]; exact Finset.subset_univ _, fun hm => ?_, fun τ hτ hne => ?_⟩
    · obtain ⟨F, hF, hsub⟩ := (mem_Δ₃ _).1 hm
      exact w3_013_not_face F (mem_w3Facets.1 hF) hsub
    · have hτM : τ ⊆ {0, 1, 3} := Finset.mem_powerset.1 hτ
      obtain ⟨x, hxM, hxτ⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hτM, hne⟩)
      obtain ⟨F, hF, hsub⟩ := w3_013_edges x hxM
      refine (mem_Δ₃ _).2 ⟨F, mem_w3Facets.2 hF, fun y hy => hsub ?_⟩
      exact Finset.mem_erase.2 ⟨fun e => hxτ (e ▸ hy), hτM hy⟩
  have h2 := h {0, 1, 3} (by rw [Finset.mem_powerset, Δ₃_vertices]; exact Finset.subset_univ _) hM
  exact absurd h2 (by decide)

theorem w3_edgeLinkTriFree : EdgeLinkTriFree w3Facets := by decide +kernel

theorem w3_vertexLinkTriFilled : VertexLinkTriFilled w3Facets := by decide +kernel

theorem w3_vertexLinkTetFree : VertexLinkTetFree w3Facets := by decide +kernel

theorem Δ₃_fd : fd Δ₃ = 1 :=
  fd_eq_one Δ₃ ((mem_Δ₃ _).2 ⟨_, facetA, Finset.empty_subset _⟩) Δ₃_not_flag
    (fun σ hσ hne => link_flag_dim3 _ w3_edgeLinkTriFree w3_vertexLinkTriFilled
      w3_vertexLinkTetFree σ hσ hne)

/-! #### Normality -/

/-- For every face σ, the empty one included, breadth-first search inside the facets containing σ,
from one of them, reaches all of them within 13 steps. -/
theorem w3_bfs : ∀ σ ∈ Δ₃, ∃ F ∈ starIn w3Facets σ,
    starIn w3Facets σ ⊆ (bfsStep 4 (starIn w3Facets σ))^[13] {F} := by
  decide +kernel

theorem Δ₃_normal : IsNormal Δ₃ 4 :=
  normal_of_bfs Δ₃ 4 w3Facets Δ₃_facets fun σ hσ => by
    obtain ⟨F, hF, h⟩ := w3_bfs σ hσ
    exact ⟨F, hF, 13, h⟩

theorem Δ₃_connected : (dualGraph Δ₃ 4).Connected :=
  connected_of_normal Δ₃ 4 Δ₃_normal ((mem_Δ₃ _).2 ⟨_, facetA, Finset.empty_subset _⟩)

/-! #### The distance from 0127 to 3459 -/

/-- The level of a facet, read from the table (0 off the table). -/
def w3Level (F : Finset (Fin 10)) : ℕ :=
  ((w3Table.find? (fun p => decide (p.1 = F))).map Prod.snd).getD 0

theorem w3Level_adj_list : ∀ F ∈ w3List, ∀ G ∈ w3List, F ≠ G →
    (F ∩ G).card = 3 → w3Level G ≤ w3Level F + 1 :=
  forall2_of_all (l := w3List)
    (p := fun F G : Finset (Fin 10) => F ≠ G → (F ∩ G).card = 3 → w3Level G ≤ w3Level F + 1)
    (by decide +kernel)

theorem w3Level_adj : ∀ F G : {F // F ∈ facets Δ₃}, (dualGraph Δ₃ 4).Adj F G →
    w3Level G.1 ≤ w3Level F.1 + 1 := by
  intro F G h
  have hF : F.1 ∈ w3Facets := by rw [← Δ₃_facets]; exact F.2
  have hG : G.1 ∈ w3Facets := by rw [← Δ₃_facets]; exact G.2
  exact w3Level_adj_list F.1 (mem_w3Facets.1 hF) G.1 (mem_w3Facets.1 hG)
    (fun e => h.1 (Subtype.ext e)) h.2

theorem w3Level_ends : w3Level {0, 1, 2, 7} = 0 ∧ w3Level {3, 4, 5, 9} = 7 := by
  decide +kernel

/-- A facet of the witness as a vertex of its dual graph. -/
def node (F : Finset (Fin 10)) (h : F ∈ w3List) : {F // F ∈ facets Δ₃} :=
  ⟨F, by rw [Δ₃_facets]; exact mem_w3Facets.2 h⟩

theorem node_adj (F G : Finset (Fin 10)) (hF : F ∈ w3List) (hG : G ∈ w3List) (hne : F ≠ G)
    (hc : (F ∩ G).card = 3) : (dualGraph Δ₃ 4).Adj (node F hF) (node G hG) :=
  ⟨fun e => hne (congrArg Subtype.val e), hc⟩

theorem memA : ({0, 1, 2, 7} : Finset (Fin 10)) ∈ w3List := by decide +kernel
theorem memB : ({0, 2, 5, 7} : Finset (Fin 10)) ∈ w3List := by decide +kernel
theorem memD : ({0, 2, 5, 8} : Finset (Fin 10)) ∈ w3List := by decide +kernel
theorem memF : ({0, 5, 6, 8} : Finset (Fin 10)) ∈ w3List := by decide +kernel
theorem memH : ({0, 3, 6, 8} : Finset (Fin 10)) ∈ w3List := by decide +kernel
theorem memJ : ({0, 3, 4, 8} : Finset (Fin 10)) ∈ w3List := by decide +kernel
theorem memL : ({0, 3, 4, 9} : Finset (Fin 10)) ∈ w3List := by decide +kernel
theorem memN : ({3, 4, 5, 9} : Finset (Fin 10)) ∈ w3List := by decide +kernel

/-- The walk A, B, D, F, H, J, L, N: 0127, 0257, 0258, 0568, 0368, 0348, 0349, 3459, each
sharing three vertices with the next. -/
def walkAN : (dualGraph Δ₃ 4).Walk (node _ memA) (node _ memN) :=
  .cons (node_adj _ _ memA memB (by decide +kernel) (by decide +kernel)) <|
  .cons (node_adj _ _ memB memD (by decide +kernel) (by decide +kernel)) <|
  .cons (node_adj _ _ memD memF (by decide +kernel) (by decide +kernel)) <|
  .cons (node_adj _ _ memF memH (by decide +kernel) (by decide +kernel)) <|
  .cons (node_adj _ _ memH memJ (by decide +kernel) (by decide +kernel)) <|
  .cons (node_adj _ _ memJ memL (by decide +kernel) (by decide +kernel)) <|
  .cons (node_adj _ _ memL memN (by decide +kernel) (by decide +kernel)) .nil

/-- The facets 0127 and 3459 are at distance exactly 7 in the dual graph. -/
theorem Δ₃_dist : (dualGraph Δ₃ 4).dist (node _ memA) (node _ memN) = 7 := by
  apply le_antisymm
  · exact SimpleGraph.dist_le walkAN
  · have h := level_le_dist Δ₃ 4 w3Level Δ₃_connected w3Level_adj (node _ memA) (node _ memN)
    change w3Level {3, 4, 5, 9} ≤ w3Level {0, 1, 2, 7} + _ at h
    rw [w3Level_ends.1, w3Level_ends.2] at h
    omega

theorem Δ₃_diam : 7 ≤ diam Δ₃ 4 := by
  have : Nonempty {F // F ∈ facets Δ₃} := ⟨node _ memA⟩
  rw [← Δ₃_dist]
  exact SimpleGraph.dist_le_diam
    (SimpleGraph.connected_iff_ediam_ne_top.mp Δ₃_connected)

/-! ### Question 9.3 in dimension 3 -/

/-- Question 9.3 for 3-dimensional complexes (d = 4), read as a claim: every normal pure
3-dimensional complex with fd(Δ) = 1 satisfies the Hirsch bound diam(Δ) ≤ n − 4. -/
def Question93Dim3 : Prop :=
  ∀ (N : ℕ) (Δ : Finset (Finset (Fin N))), IsComplex Δ → IsPure Δ 4 →
    IsNormal Δ 4 → fd Δ = 1 → diam Δ 4 ≤ (vertices Δ).card - 4

/-- `Question93` (every d ≥ 2) contains the 3-dimensional case. -/
theorem question93Dim3_of_question93 : Question93 → Question93Dim3 :=
  fun h N Δ hc hp hn hf => h N 4 Δ hc (by norm_num) hp hn hf

/-- The witness, all its properties at once: a pure 3-dimensional (d = 4) normal complex on
n = 10 vertices with fd = 1, in which 0127 and 3459 are at distance 7 in the dual graph. -/
theorem witness3_spec : IsComplex Δ₃ ∧ IsPure Δ₃ 4 ∧ IsNormal Δ₃ 4 ∧ fd Δ₃ = 1 ∧
    (vertices Δ₃).card = 10 ∧ (dualGraph Δ₃ 4).dist (node _ memA) (node _ memN) = 7 ∧
    7 ≤ diam Δ₃ 4 :=
  ⟨Δ₃_complex, Δ₃_pure, Δ₃_normal, Δ₃_fd, Δ₃_card, Δ₃_dist, Δ₃_diam⟩

/-- Question 9.3 has a negative answer in dimension 3: Δ₃ is normal, pure 3-dimensional (d = 4)
on n = 10 vertices, has fd(Δ₃) = 1, and diam(Δ₃) ≥ 7 > 6 = n − d. -/
theorem not_question93_dim3 : ¬ Question93Dim3 := by
  intro h
  have := h 10 Δ₃ Δ₃_complex Δ₃_pure Δ₃_normal Δ₃_fd
  rw [Δ₃_card] at this
  have := Δ₃_diam
  omega

end NormalHirsch
