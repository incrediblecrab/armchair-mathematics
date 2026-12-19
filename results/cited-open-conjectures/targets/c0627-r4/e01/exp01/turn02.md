REPORT:

**Neither orientation gives a counterexample.** Across all \(13\binom{18}{13}=111{,}384\) support-and-singleton choices per orientation, every sequence had a 15-term zero sum for at least **two** distinct upper-slice term counts \(j\).

| Upper slice | Exactly 2 successful splits | Exactly 3 | Exactly 4 | Minimum indexed \(N_{15}\) |
|---|---:|---:|---:|---:|
| \((x,x^2,1)\) | 3,276 | 73,980 | 34,128 | 9,837 |
| \((x^2,x,1)\) | 3,284 | 76,466 | 31,634 | 10,384 |

The computation processed each indexed copy separately. For each \(j=0,3,6,9,12,15\), it multiplied the number of lower \((15-j)\)-term selections of sum \(g\) by the number of upper \(j\)-term selections of sum \(-g\), then summed over \(g\in\mathbb F_9^2\). These six splits are exhaustive because the last coordinate is \(j\bmod 3\).

The overall minimum is reproducible with the unswapped upper slice. Encode \(a+bt\) by \(a+3b\), where \(t^2=-1\). Double the lower points with labels \(\{0,1,2,3,4,6\}\); use upper labels \(\{0,1,2,3,4,5,6\}\), doubling all except label \(5\), which occurs once. The six indexed split counts are \((0,2,3548,6277,10,0)\), totaling **9,837**. This rules out the proposed family, not other length-25 sequences in \(C_3^5\) or the conjecture itself.
