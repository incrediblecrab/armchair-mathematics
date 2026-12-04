REPORT:

No counterexample exists in the proposed family. For \(G=C_9^5\), \(D(G)=41\), so the first conjectured equality is \(s_{45}(G)=85\). The exact search proved \(N_{45}>0\) for **all 246,682,470,004,152 labelled capacity tables** on connected 13-cell antipodal supports, for every spanning tree and every ternary twist matrix on its four chords. This rules out the hypothesis at \(k=5\), not a counterexample elsewhere.

| Exact filter | Capacity tables still unresolved |
|---|---:|
| Start: 1,996,152 connected supports × 123,579,001 capacity assignments | 246,682,470,004,152 |
| Select 45 terms in triples, independently of the twist | 1,529,262,624 |
| Use a ternary sum layer containing all 243 carries | 4,537,728 |
| Test opposite residue words for incompatible missing carries | **0** |

The certificate uses \(y=t+3z\), where \(y\) is the vector of selected multiplicities. Write \(g_e\) for the signed base label and \(b_e=\lfloor x_e/3\rfloor\). For \(t=0\), any \(z\le b\) with \(|z|=15\) and \(\sum_e z_eg_e=0\bmod 3\) works for every twist. For the remaining tables, the search enumerated ternary words \(t\le x\bmod 3\) of length divisible by three and base sum zero modulo three. At fixed \(t\), a bounded-selection DP computed the attainable sums \(\sum_e z_eg_e\bmod 3\) at length \((45-|t|)/3\). A full layer realizes the required carry regardless of the twist.

On the final 4,537,728 tables, the largest tested layer contained only 162 of 243 carries. Here the decisive test paired \(t\) with \(t'=(-t\bmod 3)\). Their two required carries always add to \(-\sum_{e:t_e\ne0}g_e\bmod 3\): the twist contributions cancel. Every remaining table admitted a feasible pair for which **no two missing carries** had that sum. Thus at least one word gives a 45-term zero sum for every twist.

**Indexed-count cross-check.** Number cells by \(6r+c\) from zero. On cells `(0,1,2,3,4,5,6,7,8,9,10,12,18)` take capacities `(7,8,8,8,2,8,8,8,8,8,5,5,2)`. Add \(3e_1,3e_2,3e_3,3e_4\) to cells `7,8,9,10`, respectively. The binomially weighted histogram and an independent term-by-term DP in \(C_9^5\) both gave exactly \(N_{45}=85,744,558,479,736,811,320\). For this table and chord set, \(H(0,0)=241,798,531,173,523,800\) already certifies positivity for every twist.
