import Mathlib

/-!
# The single green test for S(3;2,2,k): definitions

Source: Tanbir Ahmed, Luis Boza, M. Pastora Revuelta, "Exact values and extremal colorings for the three-color
off-diagonal generalized Schur numbers S(3; 2, 2, k)", arXiv:2612.27463v1 (December 16, 2026).

A coloring of `[N] = {1, …, N}` is *valid* if red and blue are sum-free and green is `k`-sum-free (no sum of `k`
green integers, not necessarily distinct, is green). A test family is *sufficient* if every coloring of
`[S(3;2,2,k)]` with red and blue sum-free admits a green solution of one of its tests, and it *preserves the
extremal colorings* if the colorings of `[N_k]` with red and blue sum-free that pass all its tests are exactly the
valid colorings of `[N_k]`, where `N_k = 9(k-1) + 4 - ε` (`ε = 1` iff `5 ∣ k - 1`), which is `S(3;2,2,k) - 1`.
The single test is the partition `(k-2, 1, 1)`: the equation `x + y + (k-2) z = t` in green.

The paper's final question: "For k ≥ 6 with k mod 11 ∉ {6, 7, 8, 9}, determine when the single equation
x + y + (k − 2)z = t in green gives the correct threshold. For those k, does it also give exactly the extremal
colorings?"
-/

namespace SchurSingleTest

/-- The paper's notion: the single green test `x + y + (k-2) z = t` is sufficient on `[N] = {1,…,N}`:
every partition of `[N]` into red, blue, green with red and blue sum-free (`x + y = z`, entries not
necessarily distinct) has a green solution of `x + y + (k-2) z = t`. -/
def SingleTestSufficient (k N : ℕ) : Prop :=
  ∀ R B G : Finset ℕ, R ∪ B ∪ G = Finset.Icc 1 N → Disjoint R B → Disjoint R G → Disjoint B G →
    (∀ x ∈ R, ∀ y ∈ R, x + y ∉ R) → (∀ x ∈ B, ∀ y ∈ B, x + y ∉ B) →
    ∃ x ∈ G, ∃ y ∈ G, ∃ z ∈ G, x + y + (k - 2) * z ∈ G

/-- The paper's "preserves the extremal colorings", for the single test `x + y + (k-2) z = t` on `[N]`:
every partition of `[N]` with red and blue sum-free and no green solution of the test is valid, i.e. its green
class is `k`-sum-free (no sum of `k` green integers, repetitions allowed, is green). The other inclusion always
holds, because `x + y + (k-2) z` is itself a sum of `k` green integers. -/
def SingleTestPreservesExtremal (k N : ℕ) : Prop :=
  ∀ R B G : Finset ℕ, R ∪ B ∪ G = Finset.Icc 1 N → Disjoint R B → Disjoint R G → Disjoint B G →
    (∀ x ∈ R, ∀ y ∈ R, x + y ∉ R) → (∀ x ∈ B, ∀ y ∈ B, x + y ∉ B) →
    (∀ x ∈ G, ∀ y ∈ G, ∀ z ∈ G, x + y + (k - 2) * z ∉ G) →
    ∀ f : Fin k → ℕ, (∀ i, f i ∈ G) → (∑ i, f i) ∉ G

/-- The value of S(3;2,2,k) from arXiv:2612.27463v1, Theorem 1.1 (cited, not proved here):
`9k - 4`, or `9k - 5` if `k ≡ 1 (mod 5)`. -/
def Sval (k : ℕ) : ℕ := if k % 5 = 1 then 9 * k - 5 else 9 * k - 4

end SchurSingleTest
