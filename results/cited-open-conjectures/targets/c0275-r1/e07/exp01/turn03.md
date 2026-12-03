REPORT:

**Flat support holds for every loopless central oriented matroid.** The determinant groups into factors \(1-b_J^2\) with \(J\) a nonempty flat, including possibly the full flat. This confirms the central input to the research log; it gives no counterexample to (2).

The Hochstättler–Welker proof step to look for is the diagonal block on topes with the same maximal \(e\)-zero face \(F\). Its paired topes are \(P\) and \(F\circ(-P)\): they agree off \(z(F)\) and disagree everywhere on \(z(F)\). Their Varchenko weight is therefore exactly \(b_{z(F)}\). I could not verify the passage in the primary text offline. There is, however, an independent proof from the supplied paper:

Let \(P\) be simple and adjoin a **coloop** \(g\), then distinguish \(g\) as infinity. The feasible topes are exactly \((T,+)\) for all central topes \(T\) of \(P\), so their affine Varchenko matrix is the **full** central matrix \(V(P)\). By §3.1 and Proposition 3.1, its inverse is, up to sign, \(B|_{b_g=0}\). A face-flag denominator \(b_{z(Y)}^2-1\) specializes to \(-1\) if \(Y(g)=0\); otherwise \(Y=(X,+)\) and \(z(Y)=z_P(X)\) is a flat of \(P\). This includes the full flat because \((0,+)\) is a nonzero face. Thus \(V(P)\) is invertible over the localization at the nonempty-flat factors. Every irreducible divisor of its determinant must be \(1-b_J\) or \(1+b_J\) for such a flat. Negating any \(b_e\) conjugates \(V(P)\) by \(\operatorname{diag}(T(e))\); for \(e\in J\) this swaps the two irreducibles, so their exponents agree. The constant term is \(1\). For a loopless nonsimple \(P\), simplification preserves the matrix entrywise after substituting \(\prod_{i\in C}b_i\) for the weight of each parallel class \(C\): two topes separate on all of \(C\) or none. Flats lift to unions of whole classes.

**Exact computation.** For the positive Pappus resolution in the log with a negatively parallel copy \(a\) of \(A\), the \(58\times58\) central matrix gave the following complete exponent list. The computation checked 16,820 multivariate coefficient identities and 290 paired diagonal blocks, without assuming flat support.

| Exponent of \(1-b_J^2\) | Labels \(J\) |
|---:|---|
| 10 | \(Aa,B,C,D,E,F\) |
| 12 | \(X,Y,Z\) |
| 2 | \(ABCa,DEF,AEXa,BDX,AFYa,CDY,BFZ,CEZ\) |
| 13 | Full ground set \(ABCDEFXYZa\) |

All other exponents were zero. This certifies the central determinant in the example, not a separate computation of its affine \(S_q\).
