REPORT:

**The unconditional bound proved in Lean is \(\kappa=0\).** With all definitions unchanged, the replacement declaration inside `namespace Problem` is:

```lean
theorem answer (κ : ℝ) (hκ : κ = 0) : SimpleCriticalLowerDensityAtLeast κ :=
  density_of_nonpos (le_of_eq hκ)
```

The supplied axiom check lists only `propext`, `Classical.choice`, and `Quot.sound`. The inequality holds at every height: for \(\varepsilon>0\), \((0-\varepsilon)N(T)\le 0\le N_0^*(T)\).

**The modulo-three mesh inequality was proved in Lean.** Its integer core compiled as:

```lean
namespace GramModThree

def phase2 (k : ℕ) : ℤ := if k % 3 = 1 then 2 else -1

theorem bin_bound (k : ℕ) :
    4 + 4 * phase2 k ≤ 3 * (k : ℤ) + 9 * (if k = 1 then (1 : ℤ) else 0) := by
  unfold phase2
  split_ifs <;> omega

theorem mesh_bound {M : ℕ} (K : Fin M → ℕ) :
    4 * (M : ℤ) + 4 * (∑ j, phase2 (K j)) ≤
      3 * (∑ j, (K j : ℤ)) + 9 * (∑ j, if K j = 1 then (1 : ℤ) else 0) := by
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm (M : ℤ) 4] using
    (Finset.sum_le_sum (s := Finset.univ) (fun (j : Fin M) _ => bin_bound (K j)))

end GramModThree
```

To connect this to the stated counts, let \(A\) count bins with \(K_j\equiv1\pmod3\) and \(U\) count singleton bins. Each of the \(A-U\) nonsingletons costs at least four zeros, so \(4A\le N+3U\). In a certified singleton bin, reflection fixes its unique zero, forcing real part \(1/2\); multiplicity is one because the multiset has cardinality one. Disjoint bins give distinct zeros, hence \(U\le N_0^*(T)\). This connection compiled as `GramMesh.certified_residue_count` in Turn 2.

Given the continued-argument increment \(b_j-a_j=\pi(K_j-1)\), the cosine is \(1\) on residue \(1\) and \(-1/2\) otherwise. Thus \(M+2C=3A\), giving
\[
4M+8C\le 3N+9N_0^*(T).
\]
Turn 4’s `GramPhase.mesh_phase_identity` and `GramPhase.density_of_phase_mean` formalize the identity and the asymptotic deduction: if \(M/N\to1\) and \(C\ge(c-o(1))N\), then \(\kappa=(1+8c)/9\). In particular, \(C\ge-o(N)\) would suffice for \(1/9\).

**Finite comparison succeeded outside Lean.** At \(g_{124},\ldots,g_{128}\), interval continuation along the horizontal argument paths gave \(\arg\zeta/\pi=(0,0,-1,0,0)\). Four disjoint Hardy-sign brackets exhausted the outer Riemann–von Mangoldt count of four, so each contained exactly one simple line zero. Counting those brackets by bin gave \(K=(1,0,2,1)\), exactly one plus the successive argument increments. Both computations gave twice-cosine scores \((2,-1,-1,2)\), hence \(C=1\). This checks the continued-argument convention on a mesh containing both an empty bin and a double-occupancy bin; it is not an asymptotic estimate.

**The missing input is a bound on adjacent increments, not on individual endpoints.** Turn 5’s `GramSkew.flat_marginal_example` checked the count block
\[
(4,0,0,0,\;0,4,0,0,\;0,0,4,0).
\]
It has \(M=N=12\), no singletons, and exactly four occurrences of each cumulative endpoint residue. Yet \(A=3\) and \(C=-M/8\), exactly the threshold where the density deduction gives zero. The cumulative increment over the block is zero, so repeating it preserves these facts at arbitrarily large mesh sizes. This is a combinatorial obstruction, not a claim about zeta. The alternative checked score \(Q=\#\{K_j\equiv1\}-\#\{K_j\equiv0\}\) gives \(2M+2Q\le N+3N_0^*(T)\), but the same block has \(Q=-M/2\), again exactly its zero-bound threshold.

The mesh reduction is therefore usable, but uniform endpoint residues and finite agreement cannot supply the needed strict asymptotic surplus. I did not establish that surplus for zeta or obtain a positive unconditional Lean bound.
