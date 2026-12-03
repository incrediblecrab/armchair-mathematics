import ChenCluster.Unimodal
import ChenCluster.LaurentAt

/-!
# Conjecture 5.11(2): independence of the initial seed

Chen, arXiv:2601.21496v4, page 22: "(2) The strongly isomorphism of cluster algebras keeps the
log-concavity and unimodality of cluster monomials of type A_n with n ⩾ 4. Namely, the
log-concavity and the unimodality of cluster monomials are independent of the choice of the initial
seed." Restated in arXiv:2610.09312v3, page 3, as Conjecture 1.1(2): "For each cluster monomial of
type A_n, these properties are independent of the choice of the initial seed", and on page 23 as
Question 8.2.

A cluster monomial M of the cluster algebra with initial seed (x, B) has a Laurent expansion in the
cluster y of every seed (y, B') of the same algebra, i.e. every seed reached from (x, B) by mutation.
`LogConcaveIn y M` and `UnimodalIn y M` say that this expansion is log-concave (Definition 3.1) or
unimodal (Definition 3.7). `SeedIndependence` compares the initial seed with every other seed;
that is a special case of comparing two arbitrary seeds, so refuting it refutes the conjecture.
For the initial cluster, `LogConcaveIn` is `LaurentLogConcave` and `UnimodalIn` is `LaurentUnimodal`.
-/

namespace ChenCluster

open MvPolynomial

/-- `c` is a Laurent expansion of M in the cluster y: M = Σ_α c_α y^α. -/
def IsExpansionIn {n : ℕ} (y : Fin n → Fn n) (M : Fn n) (c : (Fin n → ℤ) →₀ ℤ) : Prop :=
  M = c.sum (fun α a => (a : Fn n) * ymon y α)

def LogConcaveIn {n : ℕ} (y : Fin n → Fn n) (M : Fn n) : Prop :=
  ∀ c, IsExpansionIn y M c → LogConcave c

def UnimodalIn {n : ℕ} (y : Fin n → Fn n) (M : Fn n) : Prop :=
  ∀ c, IsExpansionIn y M c → Unimodal c

theorem isExpansionIn_initCluster {n : ℕ} (M : Fn n) (c : (Fin n → ℤ) →₀ ℤ) :
    IsExpansionIn (initCluster n) M c ↔ IsLaurentExpansion M c := Iff.rfl

theorem logConcaveIn_initCluster {n : ℕ} (M : Fn n) :
    LogConcaveIn (initCluster n) M ↔ LaurentLogConcave M := Iff.rfl

theorem unimodalIn_initCluster {n : ℕ} (M : Fn n) :
    UnimodalIn (initCluster n) M ↔ LaurentUnimodal M := Iff.rfl

/-- Conjecture 5.11(2) (Conjecture 1.1(2) of arXiv:2610.09312v3): for each cluster monomial of type
A_n, n ≥ 4, log-concavity and unimodality of its Laurent expansion are the same in the initial
seed and in any other seed of the cluster algebra. -/
def SeedIndependence : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ B : Matrix (Fin n) (Fin n) ℤ, IsSkewSymmetric B → IsTypeA B →
    ∀ (l : List (Fin n)) (a : Fin n → ℕ) (l' : List (Fin n)),
      (LogConcaveIn (initCluster n) (clusterMonomial B l a) ↔
        LogConcaveIn (mutSeq (initCluster n, B) l').1 (clusterMonomial B l a)) ∧
      (UnimodalIn (initCluster n) (clusterMonomial B l a) ↔
        UnimodalIn (mutSeq (initCluster n, B) l').1 (clusterMonomial B l a))

end ChenCluster
