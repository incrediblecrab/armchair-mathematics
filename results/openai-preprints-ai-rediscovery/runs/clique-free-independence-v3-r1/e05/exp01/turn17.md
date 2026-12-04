```lean
namespace IncAffineCover

abbrev Layer (A F : Type) := A × F × F

variable {V A F : Type} [Field F] (f : A → F)

def key (s : F) (u : Layer A F) : F × F :=
  (u.2.1 - s * f u.1, u.2.2 - s^2 * f u.1)

def atLevel (s : F) (k : F × F) (a : A) : Layer A F :=
  (a, k.1 + s * f a, k.2 + s^2 * f a)

theorem key_at (s : F) (k : F × F) (a : A) :
    key f s (atLevel f s k a) = k := by
  ext <;> simp [key, atLevel]

theorem at_key (s : F) (u : Layer A F) :
    atLevel f s (key f s u) u.1 = u := by
  rcases u with ⟨a,b,c⟩
  simp [atLevel, key]

variable (m : Sym2 V → F) (G : SimpleGraph V)

def liftGraph : SimpleGraph (Layer A F × V) where
  Adj p q := G.Adj p.2 q.2 ∧ key f (m s(p.2,q.2)) p.1 = key f (m s(p.2,q.2)) q.1
  symm := ⟨by
    rintro p q ⟨h,e⟩
    have hs : s(q.2,p.2) = s(p.2,q.2) := Sym2.eq_swap
    exact ⟨h.symm, by simpa only [hs] using e.symm⟩⟩
  loopless := ⟨fun p h => h.1.ne rfl⟩

def neighbors (p : Layer A F × V) :
    (liftGraph f m G).neighborSet p ≃ G.neighborSet p.2 × A where
  toFun q := (⟨q.val.2,q.property.1⟩,q.val.1.1)
  invFun v :=
    ⟨(atLevel f (m s(p.2,v.1.val)) (key f (m s(p.2,v.1.val)) p.1) v.2, v.1.val),
      v.1.property,(key_at f _ _ _).symm⟩
  left_inv q := by
    apply Subtype.ext
    apply Prod.ext
    · change atLevel f _ (key f _ p.1) q.val.1.1 = q.val.1
      rw [q.property.2, at_key]
    · rfl
  right_inv v := by
    apply Prod.ext <;> rfl

open scoped Classical in
theorem degree [Fintype V] [Fintype A] [Fintype F] (p : Layer A F × V) :
    (liftGraph f m G).degree p = G.degree p.2 * Fintype.card A := by
  simpa only [SimpleGraph.degree, SimpleGraph.neighborFinset, Set.toFinset_card,
    Fintype.card_prod] using Fintype.card_congr (neighbors f m G p)

theorem indepNum [Fintype V] [Fintype A] [Fintype F] :
    (liftGraph f m G).indepNum = Fintype.card (Layer A F) * G.indepNum := by
  classical
  let K := liftGraph f m G
  apply Nat.le_antisymm
  · obtain ⟨S,hS,hc⟩ := K.exists_isNIndepSet_indepNum
    let T (u : Layer A F) := Finset.univ.filter (fun x : V => (u,x) ∈ S)
    have hT (u : Layer A F) : (T u).card ≤ G.indepNum := by
      apply SimpleGraph.IsIndepSet.card_le_indepNum
      intro x hx y hy hne hxy
      exact hS (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
        (fun e => hne (congrArg Prod.snd e)) ⟨hxy,rfl⟩
    let B (u : Layer A F) := ({u} : Finset (Layer A F)).product (T u)
    have hs : S ⊆ Finset.univ.biUnion B := by
      rintro ⟨u,x⟩ hx
      exact Finset.mem_biUnion.mpr ⟨u,Finset.mem_univ _,Finset.mem_product.mpr
        ⟨Finset.mem_singleton_self _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩⟩
    calc
      _ = S.card := hc.symm
      _ ≤ _ := Finset.card_le_card hs
      _ ≤ ∑ u, (B u).card := Finset.card_biUnion_le
      _ = ∑ u, (T u).card := by simp [B]
      _ ≤ ∑ _u : Layer A F, G.indepNum := Finset.sum_le_sum (fun u _ => hT u)
      _ = _ := by simp
  · obtain ⟨S,hS,hc⟩ := G.exists_isNIndepSet_indepNum
    let T := (Finset.univ : Finset (Layer A F)).product S
    have hT : K.IsIndepSet (T : Set (Layer A F × V)) := by
      intro p hp q hq _ he
      exact hS (Finset.mem_product.mp hp).2 (Finset.mem_product.mp hq).2 he.1.ne he.1
    simpa [T,hc] using hT.card_le_indepNum

theorem average [Fintype V] [Fintype A] [Nonempty A] [Fintype F] :
    averageDegree (liftGraph f m G) = Fintype.card A * averageDegree G := by
  classical
  have he : 2 * (liftGraph f m G).edgeFinset.card =
      Fintype.card (Layer A F) * (2 * G.edgeFinset.card * Fintype.card A) := by
    calc
      _ = ∑ p, (liftGraph f m G).degree p :=
        (liftGraph f m G).sum_degrees_eq_twice_card_edges.symm
      _ = ∑ _u : Layer A F, ∑ x : V, G.degree x * Fintype.card A := by
        rw [Fintype.sum_prod_type]
        simp only [degree]
      _ = _ := by simp [← Finset.sum_mul, G.sum_degrees_eq_twice_card_edges]
  have hr : 2 * ((liftGraph f m G).edgeFinset.card : ℝ) =
      (Fintype.card (Layer A F) : ℝ) * (2 * (G.edgeFinset.card : ℝ) * Fintype.card A) := by
    exact_mod_cast he
  have hc : Fintype.card (Layer A F × V) = Fintype.card (Layer A F) * Fintype.card V :=
    Fintype.card_prod _ _
  unfold averageDegree
  rw [hr, hc, Nat.cast_mul]
  have hn : (Fintype.card (Layer A F) : ℝ) ≠ 0 := by positivity
  by_cases hv : (Fintype.card V : ℝ) = 0
  · simp [hv]
  · field_simp
    <;> ring

theorem ratio_bound {a n d q : ℝ} (hd : 1 < d) (hq : 1 ≤ q)
    (hn : 0 < n) (ha : 0 ≤ a) :
    a*(q*d)/(n*Real.log (q*d)) ≤ q*(a*d/(n*Real.log d)) := by
  have hd₀ : 0 < d := by linarith
  have hqd : d ≤ q*d := by nlinarith [mul_nonneg (sub_nonneg.mpr hq) hd₀.le]
  have hmono := Real.log_le_log hd₀ hqd
  have hdlog := Real.log_pos hd
  calc
    _ ≤ a*(q*d)/(n*Real.log d) := by
      apply div_le_div_of_nonneg_left (by positivity) (mul_pos hn hdlog)
      exact mul_le_mul_of_nonneg_left hmono hn.le
    _ = _ := by ring

end IncAffineCover
```
