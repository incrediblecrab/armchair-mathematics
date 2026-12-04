REPORT: `answer_P` remains unproved. Lean reported no error in `right_preconditioned_mild_certificate`. The full file still fails at supplied library line 127, where `eLpNorm_mono_ae` expects a measurability proof before `hmajor`.

The certificate gives a quantitative target. Let \(L_w z=B(w,z)+B(z,w)\) and \(\delta=\|g-w-B(w,w)\|\). Suppose \(\|I-(I+L_w)A\|\le q<1\) and \(\|B(As,At)+B(At,As)\|\le 2k\|s\|\|t\|\). If \(4k\delta<(1-q)^2\), taking \(r=2\delta/(1-q)\) gives an exact mild solution \(v+B(v,v)=g\) with \(\|v-w\|\le\|A\|r\).

The missing step is to meet this test on slabs reaching every finite time for arbitrary fixed admissible data, then recover `NSGlobalSol` from the mild solution. A concrete next test is \(A_m=\sum_{j=0}^{m-1}(-L_w)^j\): its linear defect is exactly \((-L_w)^m\). Bounding the symmetrized interaction of the **summed** \(A_m\), rather than bounding each term separately, would preserve the cancellations that the earlier packet estimates leave open.
