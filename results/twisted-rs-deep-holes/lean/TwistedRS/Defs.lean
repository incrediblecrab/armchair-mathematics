import Mathlib

/-!
# Definitions: Fang–Xu–Zhu, Conjecture 2 (arXiv:2403.11436, Section 5)

Quoted from the rendered arXiv page (v2): "Conjecture 2. For $2\leq k\leq q-4$, all deep holes of
${\rm TRS}_{k}(\mathbb{F}_{q},\theta)$ have generating polynomials $f(x)=ax^{k}+f_{k,\theta}(x)$ with $a\neq 0$
and $f_{k,\theta}(x)\in\mathcal{S}_{k,\theta}$."  Here (their Eq. (1) and Definition 3)
$\mathcal{S}_{k,\theta}=\{\sum_{i=0}^{k-2}f_ix^i+f_{k-1}(x^{k-1}+\theta x^k)\}$ and
${\rm TRS}_k(\mathcal A,\theta)=\{(f(\alpha_1),\dots,f(\alpha_n)) : f\in\mathcal S_{k,\theta}\}$; full length means
$\mathcal A=\mathbb F_q$.  A deep hole is a vector attaining the covering radius (maximum distance to the code).
The generating polynomial of $u$ is the unique $f$ with $\deg f\le n-1$ and $f(\alpha_i)=u_i$; since
$ax^k+f_{k,\theta}$ has degree $\le k\le q-1$, "u has generating polynomial $ax^k+f_{k,\theta}$" is equivalent to
"$u$ is the evaluation vector of $ax^k+f_{k,\theta}$", which is how it is stated below.

We state the conjecture for every finite field and refute its case $k=2$ in every finite field with $q\ge 6$ elements
(the whole range $2\le k\le q-4$ at $k=2$) and every $\theta\ne0$: swapping the values of the standard deep hole $x^2$ at the two
points $0$ and $-\theta^{-1}$ (where $x+\theta x^2$ takes the same value) gives a deep hole that is not standard.
-/

open Polynomial

namespace TRSConj2

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- An element of $\mathcal S_{k,\theta}$ with coefficient sequence `f` (only `f 0, …, f (k-1)` matter). -/
noncomputable def S (k : ℕ) (θ : F) (f : ℕ → F) : F[X] :=
  (∑ i ∈ Finset.range (k - 1), C (f i) * X ^ i) + C (f (k - 1)) * (X ^ (k - 1) + C θ * X ^ k)

/-- The full-length twisted Reed–Solomon code ${\rm TRS}_k(\mathbb F_q,\theta)$, words indexed by the field. -/
def code (k : ℕ) (θ : F) : Set (F → F) := {c | ∃ f : ℕ → F, c = fun α => (S k θ f).eval α}

/-- Distance from `u` to the code (minimum Hamming distance to a codeword). -/
noncomputable def errDist (k : ℕ) (θ : F) (u : F → F) : ℕ :=
  sInf ((fun c => hammingDist u c) '' code k θ)

/-- `u` is a deep hole: its distance to the code is the maximum over all words (the covering radius). -/
def IsDeepHole (k : ℕ) (θ : F) (u : F → F) : Prop := ∀ v : F → F, errDist k θ v ≤ errDist k θ u

/-- `u` is standard: it is the evaluation vector of $ax^k+f_{k,\theta}$ with $a\ne0$, $f_{k,\theta}\in\mathcal S_{k,\theta}$. -/
def IsStandard (k : ℕ) (θ : F) (u : F → F) : Prop :=
  ∃ a : F, a ≠ 0 ∧ ∃ f : ℕ → F, ∀ α : F, u α = (C a * X ^ k + S k θ f).eval α

end TRSConj2

open TRSConj2

/-- Fang–Xu–Zhu Conjecture 2, for every finite field `F` with `q = Fintype.card F`, every `θ ≠ 0` and `2 ≤ k ≤ q - 4`. -/
def Conjecture2 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (k : ℕ) (θ : F),
    θ ≠ 0 → 2 ≤ k → k + 4 ≤ Fintype.card F → ∀ u : F → F, IsDeepHole k θ u → IsStandard k θ u
