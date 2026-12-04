```lean
namespace IncCover

theorem indepNum_exact {L V : Type} [Fintype L] [Fintype V]
    (G : SimpleGraph V) (K : SimpleGraph (L × V))
    (proj : ∀ {p q : L × V}, K.Adj p q → G.Adj p.2 q.2)
    (layer : ∀ u x y, G.Adj x y → K.Adj (u,x) (u,y)) :
    K.indepNum = Fintype.card L * G.indepNum := by
  classical
  apply Nat.le_antisymm
  · obtain ⟨S,hS⟩ := K.exists_isNIndepSet_indepNum
    obtain ⟨hI,hc⟩ := hS
    let T (u : L) := Finset.univ.filter (fun x : V => (u,x) ∈ S)
    have hT (u : L) : (T u).card ≤ G.indepNum := by
      apply SimpleGraph.IsIndepSet.card_le_indepNum
      intro x hx y hy hne hxy
      have hx' : (u,x) ∈ S := (Finset.mem_filter.mp hx).2
      have hy' : (u,y) ∈ S := (Finset.mem_filter.mp hy).2
      exact hI hx' hy' (fun e => hne (congrArg Prod.snd e)) (layer u x y hxy)
    let F (u : L) := ({u} : Finset L).product (T u)
    have hs : S ⊆ Finset.univ.biUnion F := by
      rintro ⟨u,x⟩ hx
      exact Finset.mem_biUnion.mpr ⟨u,Finset.mem_univ _,
        Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,hx⟩⟩⟩
    calc
      K.indepNum = S.card := hc.symm
      _ ≤ _ := Finset.card_le_card hs
      _ ≤ ∑ u : L, (F u).card := Finset.card_biUnion_le
      _ = ∑ u : L, (T u).card := by simp [F]
      _ ≤ ∑ _u : L, G.indepNum := Finset.sum_le_sum (fun u _ => hT u)
      _ = _ := by simp
  · obtain ⟨S,hI,hc⟩ := G.exists_isNIndepSet_indepNum
    let A := (Finset.univ : Finset L).product S
    have hA : K.IsIndepSet (A : Set (L × V)) := by
      intro p hp q hq _ he
      have hg := proj he
      exact hI (Finset.mem_product.mp hp).2 (Finset.mem_product.mp hq).2 hg.ne hg
    simpa [A,hc] using hA.card_le_indepNum

def axisGraph {V C : Type} (G : SimpleGraph V) : SimpleGraph ((Sym2 V → C) × V) where
  Adj p q := G.Adj p.2 q.2 ∧ ∀ j, j ≠ s(p.2,q.2) → p.1 j = q.1 j
  symm := ⟨by
    rintro p q ⟨h,k⟩
    exact ⟨h.symm,fun j hj => (k j (by simpa only [Sym2.eq_swap] using hj)).symm⟩⟩
  loopless := ⟨fun p h => h.1.ne rfl⟩

theorem axis_indepNum {V C : Type} [DecidableEq V] [Fintype V] [Fintype C]
    (G : SimpleGraph V) :
    (axisGraph (C := C) G).indepNum =
      Fintype.card (Sym2 V → C) * G.indepNum := by
  apply indepNum_exact G (axisGraph (C := C) G)
  · exact fun h => h.1
  · exact fun _ _ _ h => ⟨h,fun _ _ => rfl⟩

noncomputable def axisNeighbors {V C : Type} (G : SimpleGraph V)
    (p : (Sym2 V → C) × V) :
    (axisGraph G).neighborSet p ≃ G.neighborSet p.2 × C := by
  classical
  exact {
    toFun := fun q => (⟨q.val.2,q.property.1⟩, q.val.1 s(p.2,q.val.2))
    invFun := fun a => ⟨(Function.update p.1 s(p.2,a.1.val) a.2, a.1.val),
      a.1.property, fun j hj => (Function.update_of_ne hj _ _).symm⟩
    left_inv := by
      intro q
      apply Subtype.ext
      apply Prod.ext
      · funext j
        by_cases he : j = s(p.2,q.val.2)
        · subst j
          exact Function.update_self _ _ _
        · exact (Function.update_of_ne he _ _).trans (q.property.2 j he)
      · rfl
    right_inv := by
      intro a
      apply Prod.ext
      · rfl
      · exact Function.update_self _ _ _
  }

open scoped Classical in
theorem axis_degree {V C : Type} [Fintype V] [Fintype C] (G : SimpleGraph V)
    (p : (Sym2 V → C) × V) :
    (axisGraph G).degree p = G.degree p.2 * Fintype.card C := by
  simpa only [SimpleGraph.degree, SimpleGraph.neighborFinset, Set.toFinset_card,
    Fintype.card_prod] using Fintype.card_congr (axisNeighbors G p)

theorem lift_ratio_bound {a n d q ρ : ℝ} (hd : 1 < d) (hq : 1 ≤ q)
    (hn : 0 < n) (ha : 0 ≤ a) (hr : a*d/(n*Real.log d) ≤ ρ) :
    a*(q*d)/(n*Real.log (q*d)) ≤ q*ρ := by
  have hlog := Real.log_pos hd
  have hqd : d ≤ q*d := by nlinarith [mul_nonneg (sub_nonneg.mpr hq) hd.le]
  have hmono := Real.log_le_log (by linarith : 0 < d) hqd
  have hpos : 0 < n * Real.log (q*d) := mul_pos hn (lt_of_lt_of_le hlog hmono)
  have hr' := (div_le_iff₀ (mul_pos hn hlog)).mp hr
  have hρ : 0 ≤ ρ := le_trans (div_nonneg (mul_nonneg ha (by linarith))
    (mul_pos hn hlog).le) hr
  apply (div_le_iff₀ hpos).mpr
  calc
    a * (q*d) = q*(a*d) := by ring
    _ ≤ q*(ρ*(n*Real.log d)) := mul_le_mul_of_nonneg_left hr' (by linarith)
    _ ≤ q*(ρ*(n*Real.log (q*d))) := by gcongr
    _ = _ := by ring

end IncCover
```
