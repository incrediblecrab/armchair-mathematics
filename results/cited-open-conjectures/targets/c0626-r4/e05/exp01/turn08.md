REPORT:
**The two-atom hypothesis is ruled out.** For every automorphism \(M\) of \(C_4\oplus C_{16}^5\), the 158-term sequence \(A\cdot M(A)\) has \(N_{80}>0\). Thus this family gives no counterexample at the predicted threshold \(k=5\); the conjecture for unrestricted sequences remains open.

The test used the two attainable lengths \(F(x)=\{w(x),1+w(x-v)\}\). If a selection in \(A\) of sum \(x\) has length \(m\), and one of sum \(Mx\) has length \(m+1\), remove the image of the first selection from \(M(A)\) and add the second. The result has sum zero and length \(79-m+(m+1)=80\). The reverse difference works by exchanging the roles of the atoms.

On inputs \(x=(a,4z)\), the exhaustive search covered **83,328** binary bases after sorting columns, in **885** orbits under output-coordinate permutations. At \(a=0,2\), independent parity constraints left 3,200 bases; enforcing linearity left just 20, all in the orbit represented by binary columns \((1,2,4,8,23)\). Testing all four short coordinates left **eight** restrictions for that representative.

For those eight restrictions, on the slice \(x=(a,2e_1+4t)\), every full lift acts through just one short offset \(2b\) and one long offset \(8j\), with \(b\in\{0,1\}\) and \(j\in\{0,1\}^5\). All **512** restriction-offset combinations had a positive indexed count. Writing \(d_m(x)=N_m^x(A)\), the exact minimum over those combinations was
\[
\min\sum_{x\ \mathrm{in\ the\ slice}}\sum_m d_m(x)d_{m+1}(Mx)
=3921937214317900351403346562500.
\]
Each product counts distinct indexed 80-term selections: their \(M(A)\) part determines what was removed. This is a lower bound for full \(N_{80}\) on the final lifts, not a claimed minimum over all automorphisms.
