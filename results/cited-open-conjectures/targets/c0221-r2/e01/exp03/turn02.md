REPORT:

**No counterexample occurs in the four proposed bidegrees.** For \(G(2,4)\), \(\ell=2\), in the all-even column-total sector, every classical hit relation lifts to all orders. The exact ranks are:

| Bidegree | Hit matrix (rows × columns) | Rank at \(q=0\) | Rank over \(\mathbb Q(q)\) | Harmonic dimension in both cases |
|---|---:|---:|---:|---:|
| \((5,3)\) | \(176\times249\) | 166 | 166 | 10 |
| \((4,4)\) | \(197\times283\) | 187 | 187 | 10 |
| \((6,4)\) | \(444\times856\) | 440 | 440 | 4 |
| \((5,5)\) | \(464\times912\) | 460 | 460 | 4 |

The formal ranks were certified without sampling \(q\). In each \(S_4\) Young-symmetrizer block, write the hit matrix as \(A+qB\) and choose a nonsingular minor \(A_{R,C}\) of size \(\operatorname{rank}A\). For a row \(u\), define \(T(u)_R=-(uB)_C A_{R,C}^{-1}\) and \(T(u)_{R^c}=0\). Starting with the left kernel of \(A\), the computation closed its span under \(T\) and verified **\(T(u)A=-uB\)** on a basis of that entire span. Thus each classical left null vector \(u\) lifts to the rational left null vector \(\sum_{k\ge0}q^kT^k(u)=(I-qT)^{-1}u\). Independent lifts remain independent at formal \(q\), while the pivot minor remains nonzero, proving rank equality.

The proposed failed-lift mechanism is therefore ruled out in these four components, not merely undetected at first or second order. This supports Conjecture 1.1 in the tested sector but does not settle it generally.
