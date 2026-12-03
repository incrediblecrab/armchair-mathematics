```lean
namespace BagTree

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def Agree (s : Finset ι) (x y : Cube ι) : Prop := ∀ i ∈ s, x i = y i

def Local (f : Cube ι → ℝ) (s b : Finset ι) (x : Cube ι) : Prop :=
  ∀ y z, Agree s x y → Agree s x z → Agree b y z → f y = f z

def splice (a : Finset ι) (y z : Cube ι) : Cube ι :=
  fun i => if i ∈ a then y i else z i

theorem agree_char {a s : Finset ι} {y z : Cube ι} (hs : s ⊆ a)
    (h : Agree a y z) : character s y = character s z := by
  apply Finset.prod_congr rfl
  intro i hi
  rw [h i (hs hi)]

theorem bool_add_split {f g h : Cube ι → ℝ} (hb : IsBoolean f)
    {a b : Finset ι} (hg : ∀ y z, Agree a y z → g y = g z)
    (hh : ∀ y z, Agree b y z → h y = h z) (he : ∀ y, f y = g y + h y)
    (x : Cube ι) : Local f (a ∩ b) a x ∨ Local f (a ∩ b) b x := by
  classical
  by_cases hc : ∀ y z, Agree (a ∩ b) x y → Agree (a ∩ b) x z → g y = g z
  · right
    intro y z hy hz hbez
    rw [he y, he z, hc y z hy hz, hh y z hbez]
  left
  push_neg at hc
  obtain ⟨u,v,hu,hv,hd⟩ := hc
  have rect (w z : Cube ι) (hw : Agree (a ∩ b) x w) (hz : Agree (a ∩ b) x z) :
      f (splice a w z) = g w + h z := by
    rw [he, hg (splice a w z) w (by
      intro i hi
      simp [splice, hi]), hh (splice a w z) z (by
      intro i hi
      by_cases ha : i ∈ a
      · simpa [splice, ha] using
          (hw i (Finset.mem_inter.mpr ⟨ha, hi⟩)).symm.trans
            (hz i (Finset.mem_inter.mpr ⟨ha, hi⟩))
      · simp [splice, ha])]
  intro y z hy hz hayz
  have corners (w t : Cube ι) (hw : Agree (a ∩ b) x w) (ht : Agree (a ∩ b) x t) :
      g w + h t = -1 ∨ g w + h t = 1 := rect w t hw ht ▸ hb (splice a w t)
  have heq : h y = h z := by
    rcases corners u y hu hy with h₁ | h₁ <;> rcases corners v y hv hy with h₂ | h₂ <;>
      rcases corners u z hu hz with h₃ | h₃ <;> rcases corners v z hv hz with h₄ | h₄ <;>
      first | exfalso; apply hd; linarith | linarith
  rw [he y, he z, hg y z hayz, heq]

#check Finset.prod_add
#check Finset.prod_one_add
#check Finset.powerset_univ
#check Finset.prod_mul_distrib
#check Fintype.card_pi
#check Finset.prod_eq_zero
#check Finset.sum_comm
#check Finset.sum_ite_irrel
#check Equiv.sum_comp
#check Fintype.sum_equiv
#check Finset.card_erase_of_mem
#check Finset.card_image_of_injective
#check Finset.exists_mem_ne
#check Finset.single_le_sum
#check Finset.sum_fiberwise
#check Finset.sum_fiberwise_of_maps_to
#check Finset.exists_unique_iff_card_one
#check SimpleGraph.IsTree
#check SimpleGraph.IsTree.card_edgeFinset
#check SimpleGraph.IsTree.existsUnique_path
#check Function.update_self
#check Fintype.card_congr
end BagTree
```
