REPORT:

**No counterexample occurs among the 348 specified shapes.** All 14,892 positive-degree coefficients of \(F(t)=|\mathrm{ShPP}_{\lambda/\mu}(t-1)|\) were strictly positive. I counted fillings by pairing the ribbon transfer with the cap’s 32-ideal computation, then expanded each polynomial from its exact integer forward differences.

| Ribbon rows \(r\) | Cells | Width words | Minimum \([t]F(t)\) |
|---:|---:|---:|---:|
| 4 | 27 | 6 | \(8/1322685\) |
| 6 | 33 | 20 | \(16/143416845\) |
| 8 | 39 | 70 | \(2/931395465\) |
| 10 | 45 | 252 | \(4/94278152475\) |

**Every word minimizes at its \(r\).** Inclusion–exclusion explains the tie: impose strict reversals at a subset of the \(r\) joins and leave the other joins unconstrained. Any unconstrained join splits the count into a product of nonempty filling polynomials, both zero at \(t=0\), so that term contributes no linear coefficient. With all joins reversed, the ribbon forms one increasing chain starting from the cap’s top-right label \(u\). Its \(3r\) cells have exactly \(r\) required strict steps, giving \(\binom{t-u+2r}{3r}\) fillings regardless of where those steps occur.

The minima decrease with \(r\), but permuting the widths cannot change their sign. The full coefficient check rules out these shapes as counterexamples; it does not settle the conjecture in general.
