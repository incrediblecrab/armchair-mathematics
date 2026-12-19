REPORT:

**No counterexample exists in the three-layer cyclic family at \((s,k,n)=(5,6,18)\).** The benchmark is \(10+65+\operatorname{sat}(13,P_6)=87\), since \(a_6=10\) and \(\operatorname{sat}(13,P_6)=13-\lfloor13/10\rfloor=12\). Of all \(2^{21}=2{,}097{,}152\) masks, **1,439,832** had fewer than 87 edges. **None** passed the common-\(K_5\) test.

The obstruction is exact: every edge of \(K_5\vee P_6\) belongs to a \(K_7\). Thus, if adding a missing edge \(xy\) creates the first target copy, the other five vertices of that \(K_7\) must already form a clique in \(N_G(x)\cap N_G(y)\). For each of the 21 missing-pair orbit representatives, the computation tested all \(\binom{16}{5}=4{,}368\) possible five-sets against the required edge-orbit bits. Every below-benchmark mask failed for at least one missing pair, so none required a path search.

This rules out the proposed family, not the conjecture’s unrestricted \((5,6,18)\) case.
