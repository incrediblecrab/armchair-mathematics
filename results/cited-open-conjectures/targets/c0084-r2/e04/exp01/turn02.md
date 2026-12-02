REPORT:

**No counterexample exists in either tested quotient.** For \(J=S\setminus\{s_1,s_n\}\) in \(B_7\) and \(B_8\), every zero-defect start with positive defect somewhere above it had a defective Bruhat **cover** in \(M_J\). The proposed mechanism never occurred: no defective upward reflection from a zero-defect start changed both flag components and landed outside \(M_J\).

| Type | Maximal tops | Pairs \(x\le w\) | Zero-defect starts | Pairs with a defective witness above a zero start | Exactly 1 / exactly 2 eligible detectors |
|---|---:|---:|---:|---:|---:|
| \(B_7\) | 896 | 215,615 | 79,526 | 522 | 261 / 261 |
| \(B_8\) | 2,048 | 1,048,749 | 298,172 | 1,608 | 804 / 804 |

Degrees counted all \(n^2\) left reflections against both projected Bruhat bounds, including the \(\binom{n-1}{2}\) reflections fixing the flag. Testing witnesses at coset maxima loses none: raising a witness to its maximum preserves its degree and keeps it in \([x,w]\). Detector eligibility, in contrast, was tested on the actual endpoint \(tx\), **before** sorting its tail.

For an exact one-detector example in \(B_7\), take \(x=(5,-7,6,4,3,2,1)\) and \(w=(-6,-5,7,4,3,2,1)\). Here \(\ell(x)=20\) and \(d_w(x)=\ell(w)=25\). The complete eligible upward list is:

| \(y=tx\le w\) in \(M_J\) | \(\ell(y)\) | \(d_w(y)\) |
|---|---:|---:|
| \((6,-7,5,4,3,2,1)\) | 21 | 26 |
| \((7,-5,6,4,3,2,1)\) | 23 | 25 |
| \((5,-6,7,4,3,2,1)\) | 21 | 25 |

The unique detector changes the distinguished entry from \(5\) to \(6\) without changing the sign pattern. These computations rule out the hypothesis in both specified ranks; they do not settle the general assertion.
