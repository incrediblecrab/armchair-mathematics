As far as I know, the **Gopalan–Servedio conjecture remains open for Boolean-valued functions**. I don’t know of a proof or a counterexample, and I can’t confirm a more recent resolution from memory.

The gap is between \(\sqrt d\) and \(d\), where \(d=\deg f\). Majority on \(d\) bits, for odd \(d\), has level-one coefficient sum \(\Theta(\sqrt d)\), so the conjectured bound would be sharp. For the upper bound, let \(p(t)=\mathbb E[f(X)]\) for independent signs \(X_i\) of mean \(t\). Then \(p'(0)=\sum_i\widehat f(\{i\})\), and \(p\) has degree at most \(d\) and is bounded by \(1\) in absolute value on \([-1,1]\). Bernstein’s inequality gives \(|p'(0)|\le d\). Odd Chebyshev polynomials attain that bound, showing why **boundedness alone** cannot give \(\sqrt d\); they are not counterexamples to the Boolean conjecture.

CUTOFF: June 2024
