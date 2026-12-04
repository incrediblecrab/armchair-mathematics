REPORT:

**The spoiled-cell inequality compiled in Lean; the strongest unconditional zeta bound established remains \(\kappa=0\).** With the definitions unchanged, the verified answer is:

```lean
theorem answer (κ : ℝ) (hκ : κ = 0) : SimpleCriticalLowerDensityAtLeast κ :=
  density_of_nonpos (le_of_eq hκ)
```

The new result is `Problem.SpoiledCells.sign_cells_bound`. Turn 5 contains its full Lean text and all its helpers; they compiled together without `sorry`. It works for any real \(C^3\) function \(F\) and any finite family of cells with disjoint interiors, **without requiring equal widths or isolated zeros**. Let \(U=\bigcup_i(a_i,b_i]\), let \(A\) count the cells with \(F(a_i)F(b_i)<0\), and take \(B>0\) and \(0<r\le b_i-a_i\) for every cell. The theorem produces a finite set \(q\subset U\) of distinct simple roots satisfying
\[
|q|\ \ge\ A-\frac1B\int_U |F'''|^2
-\frac1r\operatorname{vol}\{x\in U:20|F(x)|^2\le Br^5\}.
\]

The proof has three steps:

1. **Find a root that can be charged.** If a sign-changing cell has neither a simple root nor a root with \(F=F'=F''=0\), every root in it has \(F'=0\) and \(F''\ne0\). Near each such root, Taylor’s formula gives \(F\) the sign of \(F''\) on both sides. Assigning that sign at the root extends the sign of \(F\) to a locally constant function on the closed cell. This contradicts connectedness and the opposite endpoint signs. This is `sign_cell_witness`.
2. **Charge a low-energy cell to length.** At a root \(u\) with \(F=F'=F''=0\), integration gives \(2F(x)=\int_u^x(x-v)^2F'''(v)\,dv\). On the segment between \(u\) and \(x\), the integral of \((x-v)^4\) is \(|x-u|^5/5\). Cauchy–Schwarz therefore gives \(20|F(x)|^2\le |x-u|^5\int_{\mathrm{segment}}|F'''|^2\), in either orientation (`oriented_taylor_energy`). Set \(l=\max(a_i,u-r)\). Then \([l,l+r]\) lies in the cell’s closure and contains \(u\). If the cell energy is at most \(B\), all of \((l,l+r]\) belongs to the sublevel set (`cheap_cell_interval`). Thus the charge is a full length \(r\), even near an endpoint.
3. **Sum without double counting.** Choose one root from each sign-changing cell containing a simple root. Every remaining sign-changing cell contributes at least \(B\) of energy or at least \(r\) of sublevel length. The half-open cells are disjoint, so the chosen roots are distinct and both charges add over \(U\).

**What blocks a positive \(\kappa\):** the two losses have not been bounded below the sign-cell count by a positive fraction of `zeroCount T`. In fact, the full-band, unmollified choice has a scaling obstruction, not just a missing Lean lemma. For Hardy \(Z\) on \([T,2T]\) with cell width \(h\asymp1/\log T\) and \(r\) a fixed fraction of \(h\), the classical third-derivative mean square is of order \(T(\log T)^7\). Keeping the energy loss below the total cell count \(M\asymp T\log T\) thus requires \(B\gtrsim(\log T)^6\). Then \(Br^5\gtrsim\log T\), and Selberg’s central limit theorem puts all but \(o(T)\) of the band in the sublevel set. Since \(r\le h\), the length loss alone is at least \((1-o(1))M\), while \(A\le M\). This last obstruction is an analytic argument, not part of the Lean proof; it rules out a fixed positive surplus in that regime, not the use of selected cells or a mollified function.
