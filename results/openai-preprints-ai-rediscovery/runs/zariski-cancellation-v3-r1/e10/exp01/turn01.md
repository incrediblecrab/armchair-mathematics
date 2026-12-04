```lean
namespace SplitEuler

open scoped BigOperators

-- Compactly supported Euler integral on the affine line, in terms of
-- the generic value and the finitely many possible exceptions.
def lineIntegral (S : Finset ℂ) (a : ℤ) (F : ℂ → ℤ) : ℤ :=
  a + ∑ t ∈ S, (F t - a)

def flipAt (c : ℂ) : ℂ ↪ ℂ :=
  ⟨fun t => c - t, by
    intro x y h
    change c - x = c - y at h
    linear_combination -h⟩

noncomputable def badSums (S T : Finset ℂ) : Finset ℂ := by
  classical
  exact (S.product T).image (fun p => p.1 + p.2)

noncomputable def breaksAt (S T : Finset ℂ) (c : ℂ) : Finset ℂ := by
  classical
  exact S ∪ T.map (flipAt c)

theorem generic_convolution (S T : Finset ℂ) (a b : ℤ) (F G : ℂ → ℤ)
    (hF : ∀ t, t ∉ S → F t = a) (hG : ∀ t, t ∉ T → G t = b)
    (c : ℂ) (hc : c ∉ badSums S T) :
    lineIntegral (breaksAt S T c) (a * b) (fun t => F t * G (c - t)) =
      a * b + (lineIntegral S a F - a) * b + a * (lineIntegral T b G - b) := by
  classical
  have hn {x y : ℂ} (hx : x ∈ S) (hy : y ∈ T) : x + y ≠ c := by
    intro he
    apply hc
    exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, he⟩
  have hS (x : ℂ) (hx : x ∈ S) : c - x ∉ T := by
    intro hy
    exact hn hx hy (by ring)
  have hT (y : ℂ) (hy : y ∈ T) : c - y ∉ S := by
    intro hx
    exact hn hx hy (by ring)
  have hd : Disjoint S (T.map (flipAt c)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx'
    exact hT y hy hx
  have hs : (∑ x ∈ S, (F x * G (c - x) - a * b)) =
      (∑ x ∈ S, (F x - a)) * b := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x hx
    rw [hG _ (hS x hx)]
    ring
  have ht : (∑ x ∈ T.map (flipAt c), (F x * G (c - x) - a * b)) =
      a * ∑ y ∈ T, (G y - b) := by
    rw [Finset.sum_map, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y hy
    change F (c - y) * G (c - (c - y)) - a * b = a * (G y - b)
    rw [hF _ (hT y hy), show c - (c - y) = y by ring]
    ring
  unfold lineIntegral breaksAt
  rw [Finset.sum_union hd, hs, ht]
  ring

theorem one_generic_euler_is_one (S T : Finset ℂ) (a b : ℤ) (F G : ℂ → ℤ)
    (hF : ∀ t, t ∉ S → F t = a) (hG : ∀ t, t ∉ T → G t = b)
    (hf : lineIntegral S a F = 1) (hg : lineIntegral T b G = 1)
    (hcyl : ∀ c, lineIntegral (breaksAt S T c) (a * b)
      (fun t => F t * G (c - t)) = 1) :
    a = 1 ∨ b = 1 := by
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (badSums S T)
  have he := generic_convolution S T a b F G hF hG c hc
  rw [hcyl c, hf, hg] at he
  have hm : (1 - a) * (1 - b) = 0 := by linear_combination he
  rcases mul_eq_zero.mp hm with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

end SplitEuler
```
