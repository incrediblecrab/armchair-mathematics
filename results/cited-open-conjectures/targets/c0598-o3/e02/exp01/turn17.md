REPORT:

**The rooted lemma is false.** There is a 13-vertex graph in which two cops cannot capture even a robber confined to the 12-vertex core. **It does not refute Sivaraman’s conjecture:** its unrestricted cop number is exactly 3.

**Construction.** Write \(ij=\{i,j\}\). The vertices of \(K\) are the two-element subsets of \(\{0,1,2,3,4,5\}\) except \(03,14,25\). Join two vertices exactly when their pairs are disjoint. Form \(J=K+x\) by joining \(x\) to \(01,02,04,05\) and to nothing else. Both graphs are finite, simple, and connected.

**Exact path certificate.** Exhaustive vertex-subset enumeration found **zero induced \(P_6\)** in \(J\), hence none in \(K\). Of the 106 subsets inducing a \(P_5\) in \(J\), 96 lie in \(K\), and **none has \(x\) as an endpoint**. The test required connectivity and induced degrees \(1,1,2,\ldots,2\).

**Exact evasion certificate.** Take *all* states \((a,b,r)\) with ordered cop positions \(a,b\in J\) and \(r\in K\setminus(N_J[a]\cup N_J[b])\). There are **536** such states, with at least two robber starts for each of the **169** cop openings. Across all **20,536** combinations of a state and a legal joint cop move \(a'\in N_J[a],\,b'\in N_J[b]\), the computed minimum was
\[
\min\left|N_K[r]\setminus\bigl(N_J[a']\cup N_J[b']\bigr)\right|=1.
\]
Thus every cop move has a legal reply in the same safe set, including passes. This certifies indefinite evasion. Conversely, \(01,23,45\) dominate all of \(J\), so three cops win on their first move.

The failure was specific enough to guide the extension search: on induced subgraphs of \(KG(6,2)\), all 24 evasive rooted traces found were full stars of a label. Using two such traces produced a **32-vertex asymmetric \(P_6\)-free graph** with domination number 4, but its unrestricted three-cop evasion set shrank from \(283{,}122\) states to \(16{,}022\) to zero. The rooted lemma is therefore ruled out as a proof route; the tested extensions still satisfy the conjecture.
