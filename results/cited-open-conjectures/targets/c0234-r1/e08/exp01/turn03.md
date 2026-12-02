REPORT:

No counterexample at any of the three targets. The full shear-product search found cycles proving **\(g(D(18,7))=g(D(18,9))=22\)** and **\(g(D(38,4))=42\)**. In each case the cycle attains the paper’s lower bound. Together with the supplied research log, this closes the remaining field gaps at \(k=17,18\); the general conjecture remains open.

| \((k,q)\) | \((c,D)\) pairs tried | Divisors peeled | Zero incidence residuals | Distinct vertices |
|---|---:|---:|---:|---:|
| \((18,7)\) | 11 | 5 | 374 | 22 |
| \((18,9)\) | 2 | 3 | 374 | 22 |
| \((38,4)\) | 149 | 68 | 1,554 | 42 |

**Exact certificates.** Each word gives successive nonzero increments of coordinate \(0\), alternating left and right, left first. For \(\mathbb F_9\), digit \(a+3b\) denotes \(a+b\omega\), where \(\omega^2=-1\). For \(\mathbb F_4\), digits \(2,3\) denote \(\omega,\omega+1\), where \(\omega^2=\omega+1\).

```text
(18,7): 1 4 6 5 6 2 2 1 5 5 2  4 1 3 3 3 4 1 2 6 3 1
(18,9): (5 2 1 5 7 5 8 7 7 5 2) twice
(38,4): 2 2 1 2 1 2 3 2 2 2 2 2 1 3 1 3 1 1 2 1 2
        1 3 3 3 3 3 2 3 1 3 1 3 3 1 3 1 3 2 1 2 1
```

To reproduce the checks, start at the all-zero edge. After adding each increment, hold the opposite vertex fixed and solve (1) for the changed vertex in increasing index order, setting \(l_1=l_2\) immediately after computing \(l_2\) and keeping \(r_1=0\). **Both endpoints returned to zero** in all three replays. The residual counts cover every index \(2\le i\le k\) after every move; the distinct-vertex counts include the side label.

The necessary congruence follows directly from both coordinate chains. Truncate \(X=(1,l_0,r_2,l_4,r_6,\ldots)\) and \(Y=(1,r_0,l_1,r_3,l_5,\ldots)\) after degree \(n-1\), viewing their entries as coefficients of \(z^d\). Arrange their parity parts as rows \((X_{\rm even},X_{\rm odd})\) and \((Y_{\rm odd},Y_{\rm even})\). By (1), a left increment \(h\) adds \(hz\) times column one to column two; a right increment does the reverse. The initial matrix has constant term \(I\), so it is invertible modulo \(z^n\). Returning to the initial edge therefore forces the shear product \(T\equiv I\pmod{z^n}\). Comparing these chain coefficients with the direct replay after every move gave **440, 440, and 1,680 exact matches**, respectively. The parametrization is promising as a witness search; no exhaustive exclusion was needed.
