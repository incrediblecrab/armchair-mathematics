REPORT:

**No counterexample exists in the tested \(E_7\) quotient.** For Bourbaki \(J=S\setminus\{1,2\}\), all 1,183 pairs with zero defect at \(x\) and positive defect somewhere in \([x,w]\) had a positive-defect **Bruhat cover** of \(x\) in \(M_J\). In 164 pairs no simple-left reflection detected positivity. This settles the specified quotient, not the general assertion.

The scan exhausted all 4,032 tops and 4,616,441 comparable maximal pairs. Of these, 933,007 had zero starting defect; propagating positive witnesses down covers identified the 1,183 eligible pairs across 89 tops. The joint flag order agreed with an independent subword-order computation on every pair. Degrees counted all 63 reflection labels, including the 15 fixing both flags; maximality was tested separately on the actual endpoint \(tx\).

Both proposed ways to lose a detector occurred. Across eligible pairs, 11,135 positive upward moves failed maximality and 2,937 retained it. Another 678 upward maximal moves had positive defect under a single flag bound but zero joint defect: 283 for flag 1 and 395 for flag 2. Neither mechanism eliminated the last detector.

**Exact near miss.** With digits denoting Bourbaki simple generators in product order, take
```text
x = 54132456713245632451342343543654376543
w = 6734562453413245676453413245654132451324321343543654376543
```
These are reduced words, with \(\ell(x)=38\) and \(d_w(x)=\ell(w)=58\). The complete list of upward maximal reflection neighbors of \(x\) below \(w\) is:

| Left reflection root in simple coordinates | \(\ell(tx)\) | \(d_w(tx)\) |
|---|---:|---:|
| \((0,0,0,0,0,1,0)\) | 39 | 58 |
| \((0,0,0,0,1,1,0)\) | 39 | 59 |
| \((0,1,1,2,2,1,0)\) | 39 | 58 |

All three endpoints had positive defect under flag 1 alone. Imposing flag 2 removed positivity at two of them, but \(z=s_{\alpha_5+\alpha_6}x\) remained a nonsimple detecting cover with \(q_w(z)=1\).
