```lean
namespace OffsetSearch

open _root_.Problem.Problem

variable {I G : Type} [Fintype I] [Fintype G] [AddCommGroup G]

def Valid (A : I → I → Finset G) : Prop :=
  ∀ {i j : I} {a b : G}, a ∈ A i j → b ∈ A j i → a + b ≠ 0

def Rel (A : I → I → Finset G) (u v : I × G) : Prop :=
  v.2 - u.2 ∈ A u.1 v.1

noncomputable def endpoints (A : I → I → Finset G) (i j : I) : Finset G := by
  classical
  exact Finset.univ.filter fun d => d ∈ A i j ∨
    ∃ (k : I) (a b : G), a ∈ A i k ∧ b ∈ A k j ∧ a + b = d

noncomputable abbrev Q (A : I → I → Finset G) :=
  CollisionCover.gap A (endpoints A)

omit [Fintype I] [Fintype G] in
theorem oriented (A : I → I → Finset G) (h : Valid A) : IsOriented (Rel A) := by
  constructor
  · intro u hu
    have hz : (0 : G) ∈ A u.1 u.1 := by simpa [Rel] using hu
    exact h hz hz (by simp)
  · intro u v huv hvu
    exact h huv hvu (by abel)

private noncomputable def signAt (A : I → I → Finset G) (i j : I) (d : G) : ℤ := by
  classical
  exact 2 * (if d ∈ A i j then 1 else 0) -
    (if d ∈ endpoints A i j then 1 else 0)

private theorem entry (A : I → I → Finset G) (h : Valid A) (u v : I × G) :
    signedNeighbor (Rel A) u v = signAt A u.1 v.1 (v.2-u.2) := by
  classical
  have path : (∃ k, Rel A u k ∧ Rel A k v) ↔
      ∃ (k : I) (a b : G), a ∈ A u.1 k ∧ b ∈ A k v.1 ∧ a+b = v.2-u.2 := by
    constructor
    · rintro ⟨k, hk, hv⟩
      exact ⟨k.1, k.2-u.2, v.2-k.2, hk, hv, by abel⟩
    · rintro ⟨k,a,b,ha,hb,he⟩
      refine ⟨(k,u.2+a), ?_, ?_⟩
      · change u.2+a-u.2 ∈ A u.1 k
        rwa [show u.2+a-u.2=a by abel]
      · change v.2-(u.2+a) ∈ A k v.1
        rwa [show v.2-(u.2+a)=(v.2-u.2)-a by abel, ← he, show a+b-a=b by abel]
  have reaches : v.2-u.2 ∈ endpoints A u.1 v.1 ↔
      Rel A u v ∨ ∃ k, Rel A u k ∧ Rel A k v := by
    rw [path]
    simp only [endpoints, Finset.mem_filter, Finset.mem_univ, true_and, Rel]
  by_cases e : Rel A u v
  · have ed : v.2-u.2 ∈ A u.1 v.1 := e
    have t := reaches.mpr (Or.inl e)
    simp [signedNeighbor, firstNeighbors, secondNeighbors, e, signAt, ed, t]
  · have ed : v.2-u.2 ∉ A u.1 v.1 := e
    by_cases p : ∃ k, Rel A u k ∧ Rel A k v
    · have ne : v ≠ u := by
        rintro rfl
        obtain ⟨k,hk,hv⟩ := p
        exact (oriented A h).asymmetric hk hv
      have t := reaches.mpr (Or.inr p)
      simp [signedNeighbor, firstNeighbors, secondNeighbors, e, ne, signAt, ed, t]
      obtain ⟨⟨i,g⟩,hu,hv⟩ := p
      exact ⟨i,g,hu,hv⟩
    · have t : v.2-u.2 ∉ endpoints A u.1 v.1 := fun ht => (reaches.mp ht).elim e p
      simp [signedNeighbor, firstNeighbors, secondNeighbors, e, signAt, ed, t]
      exact fun _ i g hu hv => p ⟨(i,g),hu,hv⟩

private theorem sum_sign (A : I → I → Finset G) (i j : I) :
    (∑ d, signAt A i j d) = Q A i j := by
  classical
  have cnt (s : Finset G) : (∑ d : G, if d ∈ s then (1 : ℤ) else 0) = s.card := by
    have hf : Finset.univ.filter (fun d => d ∈ s) = s := by ext; simp
    simp only [← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul, mul_one]
  simp only [signAt, Finset.sum_sub_distrib, ← Finset.mul_sum, cnt, Q, CollisionCover.gap]

theorem sum_from (A : I → I → Finset G) (h : Valid A) (i j : I) (z : G) :
    (∑ g : G, signedNeighbor (Rel A) (i,g) (j,z)) = Q A i j := by
  let e : G ≃ G := ⟨fun g => z-g, fun g => z-g, fun g => by dsimp; abel,
    fun g => by dsimp; abel⟩
  simp_rw [entry A h]
  exact (e.sum_comp (signAt A i j)).trans (sum_sign A i j)

theorem sum_to (A : I → I → Finset G) (h : Valid A) (i j : I) (g : G) :
    (∑ z : G, signedNeighbor (Rel A) (i,g) (j,z)) = Q A i j := by
  let e : G ≃ G := ⟨fun z => z-g, fun z => z+g, fun z => by simp, fun z => by simp⟩
  simp_rw [entry A h]
  exact (e.sum_comp (signAt A i j)).trans (sum_sign A i j)

private theorem row_test {V : Type} [Fintype V] (r : V → V → Prop) (w : V → ℕ) (u : V) :
    (0 < ∑ v, signedNeighbor r u v * (w v : ℤ)) ↔
      (secondNeighbors r u).sum w < (firstNeighbors r u).sum w := by
  classical
  have cnt (s : Finset V) :
      (∑ v : V, (if v ∈ s then (1 : ℤ) else 0) * (w v : ℤ)) = (s.sum w : ℕ) := by
    have hf : Finset.univ.filter (fun v => v ∈ s) = s := by ext; simp
    simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter, hf, Nat.cast_sum]
  simp only [signedNeighbor, sub_mul, Finset.sum_sub_distrib, cnt, sub_pos, Nat.cast_lt]

theorem layer_strict_iff (A : I → I → Finset G) (h : Valid A) :
    (∃ w : I × G → ℕ, (∀ v, 0 < w v) ∧ ∀ v,
      (secondNeighbors (Rel A) v).sum w < (firstNeighbors (Rel A) v).sum w) ↔
    ∃ x : I → ℕ, (∀ i, 0 < x i) ∧ ∀ i, 0 < ∑ j, Q A i j * (x j : ℤ) := by
  classical
  constructor
  · rintro ⟨w,hw,hbad⟩
    let x (j : I) := ∑ z : G, w (j,z)
    refine ⟨x, fun j => Finset.sum_pos' (fun z _ => (hw (j,z)).le)
      ⟨0, Finset.mem_univ _, hw (j,0)⟩, fun i => ?_⟩
    have hg (g : G) := (row_test (Rel A) w (i,g)).mpr (hbad (i,g))
    calc
      0 < ∑ g : G, ∑ v : I × G, signedNeighbor (Rel A) (i,g) v * (w v : ℤ) :=
        Finset.sum_pos' (fun g _ => (hg g).le) ⟨0, Finset.mem_univ _, hg 0⟩
      _ = ∑ v : I × G, (∑ g : G, signedNeighbor (Rel A) (i,g) v) * (w v : ℤ) := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
      _ = ∑ j, Q A i j * (x j : ℤ) := by
        simp only [Fintype.sum_prod_type, sum_from A h, x, Nat.cast_sum, Finset.mul_sum]
  · rintro ⟨x,hx,hgap⟩
    refine ⟨fun v => x v.1, fun v => hx v.1, ?_⟩
    rintro ⟨i,g⟩
    apply (row_test (Rel A) (fun v => x v.1) (i,g)).mp
    simpa only [Fintype.sum_prod_type, ← Finset.sum_mul, sum_to A h] using hgap i

theorem notP_of_offset_gap [Nonempty I] (A : I → I → Finset G) (h : Valid A)
    (x : I → ℕ) (hx : ∀ i, 0 < x i) (hg : ∀ i, 0 < ∑ j, Q A i j * (x j : ℤ)) :
    ¬ P := by
  obtain ⟨w,hw,hbad⟩ := (layer_strict_iff A h).mpr ⟨x,hx,hg⟩
  exact notP_of_weighted_gap (oriented A h) w hw hbad

theorem partial_mask_bound [DecidableEq G] (A : I → I → Finset G) (i j : I)
    (U D : Finset G) (hu : A i j ⊆ U) (hd : D ⊆ endpoints A i j) :
    Q A i j ≤ (U.card : ℤ) - ((D \ U).card : ℤ) := by
  have direct : A i j ⊆ endpoints A i j := by
    intro d ha
    simpa only [endpoints, Finset.mem_filter, Finset.mem_univ, true_and] using
      (Or.inl ha : d ∈ A i j ∨
        ∃ (k : I) (a b : G), a ∈ A i k ∧ b ∈ A k j ∧ a+b = d)
  have disj : Disjoint (A i j) (D \ U) :=
    Finset.disjoint_left.mpr fun _ ha hs => (Finset.mem_sdiff.mp hs).2 (hu ha)
  have cover : A i j ∪ (D \ U) ⊆ endpoints A i j := by
    intro d hm
    rcases Finset.mem_union.mp hm with ha | hs
    · exact direct ha
    · exact hd (Finset.mem_sdiff.mp hs).1
  have hc := Finset.card_le_card cover
  rw [Finset.card_union_of_disjoint disj] at hc
  have hu' := Finset.card_le_card hu
  change 2 * ((A i j).card : ℤ) - ((endpoints A i j).card : ℤ) ≤ _
  omega

theorem exclude_by_upper (A : I → I → Finset G) (h : Valid A)
    (B : I → I → ℤ) (hb : ∀ i j, Q A i j ≤ B i j)
    (blocked : ¬ ∃ x : I → ℕ, (∀ i, 0 < x i) ∧ ∀ i, 0 < ∑ j, B i j * (x j : ℤ)) :
    ¬ ∃ w : I × G → ℕ, (∀ v, 0 < w v) ∧ ∀ v,
      (secondNeighbors (Rel A) v).sum w < (firstNeighbors (Rel A) v).sum w := by
  intro hw
  obtain ⟨x,hx,hg⟩ := (layer_strict_iff A h).mp hw
  apply blocked
  exact ⟨x,hx,fun i => (hg i).trans_le (Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (hb i j) (by exact_mod_cast Nat.zero_le (x j)))⟩

end OffsetSearch
```
