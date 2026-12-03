REPORT:

Neither `answer_P` nor `answer_notP` is established. The fixed-budget transfer does hold: for a fixed finite variable set, integer polynomial \(f\), and gate budget \(s\), feasibility over \(\overline{\mathbb Q}\) is equivalent to feasibility over \(\overline{\mathbb F}_p\) for infinitely many primes, equivalently for all but finitely many primes. In particular, **infinitely many exclusions at the same \(f,s\) imply exclusion over \(\overline{\mathbb Q}\)**.

**Lean status.** Turn 7 contains the dependency-complete `PathBudget` block, from `Gate` through `fixed_budget_iff_unbounded`, with no `sorry`. Lean reported no errors in that block. The whole-file run exited 1: the supplied prefix uses `coeff d p` where this Mathlib expects `p.coeff d`, and a later prefix proof consequently has unsolved goals. The transfer proof does not use either affected lemma. There was no clean whole-file run or axiom audit. The main lemma is:

```lean
theorem fixed_budget_transfer {V : Type} [Fintype V] (f : MvPolynomial V ℤ) (s : ℕ) :
    ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p →
      (Computes (map (Int.castRingHom (AlgebraicClosure ℚ)) f) s ↔
        Computes (map (Int.castRingHom (AlgebraicClosure (ZMod p))) f) s) := by
  classical
  let W := Wiring V s × Fin s
  have hs (t : W) := point_stable (equations f t.1 t.2)
  choose N hN using hs
  have ht (t : W) : N t ≤ Finset.univ.sup N := Finset.le_sup (Finset.mem_univ t)
  refine ⟨Finset.univ.sup N, ?_⟩
  intro p hp hlarge
  rw [computes_iff_point, computes_iff_point]
  apply exists_congr
  intro w
  apply exists_congr
  intro o
  exact hN (w, o) p ((ht _).trans hlarge)
```

**Why transfer works.** Fix the wiring and output gate. Replace each constant gate by an indeterminate \(c_i\). For each input monomial, equate its coefficient in the resulting output to its coefficient in \(f\). A common zero of these integer equations is exactly a choice of constants making the circuit compute \(f\) as a polynomial, not just as a function. If there is no zero over \(\overline{\mathbb Q}\), the Nullstellensatz puts \(1\) in the rational equation ideal. Clearing denominators puts a nonzero integer \(D\) in the integer equation ideal. At a putative solution in characteristic \(p\nmid D\), evaluating this certificate gives \(D=0\), a contradiction.

Conversely, given a solution \(c\) over \(\overline{\mathbb Q}\), choose one nonzero integer \(D\) such that every \(Dc_i\) is an algebraic integer. For \(p\nmid D\), lying over gives a prime of the algebraic integers above \((p)\); its residue field is algebraic over \(\mathbb F_p\) and embeds into \(\overline{\mathbb F}_p\). Since \(D\) remains invertible there, reduction extends to the ring containing all \((Dc_i)/D\) obtained by inverting \(D\). It preserves every coefficient equation. Taking the maximum exceptional-prime threshold over the finitely many wiring/output pairs gives the displayed theorem.

**The \(m=3,s=10\) certificate** follows by a direct argument, not formalized in the block. Discard gates not reachable backwards from the output. If \(L\) remaining gates are inputs or constants and \(B\) are binary, their connected undirected graph has at least \(L+B-1\) edges and at most \(2B\). Thus \(B\ge L-1\), so ten gates allow at most five leaves. One of the six directed edge variables \(x_{ij}\) is absent. For the third vertex \(k\), the monomial \(x_{ij}x_{jk}\) has coefficient zero in the wiring template and coefficient one in the path polynomial: only the order \(i,j,k\) contributes it. Its coefficient equation is therefore \(-1=0\), excluding the wiring in **every** characteristic.

The limitation is the order of quantifiers. To exclude the path family from VP over \(\overline{\mathbb Q}\) by this route, for every exponent \(a\) it would suffice to find **one** index \(n\) at which infinitely many primes exclude budget \(n^a+a\). The transfer theorem supplies no such index. The missing-edge argument gives only the quadratic lower bound \(2m(m-1)-1\) for \(m\ge2\), not the superpolynomial bound needed for separation.
