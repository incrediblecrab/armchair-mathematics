REPORT:

The \(K_6\)-orbit model is **infeasible**. The exact SAT instance had 93 orbit variables, 251 disjointness conflicts (none within an orbit), and \(93\cdot128=11{,}904\) complementary trace-pair entries. Requiring selected weight at least \(9{,}725\) returned **UNSAT**.

An independent certificate rules out the hypothesis **even without graph symmetry**. Fix a point \(x\), keep the members of \(\mathcal F\) containing \(x\), and erase \(x\) to obtain \(\mathcal G\). This is a Sperner family on 16 points with \(|\mathcal G|=|\mathcal H|\), since exactly one member of each complement pair contains \(x\). If \(\mathcal G\) shatters \(U\), its witnesses and their complements shatter \(U\cup\{x\}\) in \(\mathcal F\). Thus \(\operatorname{VCdim}(\mathcal G)\le6\).

Fix three of the 16 points. For a three-point antichain \(K\), let \(h_0\) indicate nonemptiness and \(h_1\) count shattered singletons. Enumerating all 20 antichains gave slack \(3h_0+2h_1-3|K|\) equal to \(0,1,3\) with multiplicities \(11,6,3\), respectively. Sum this nonnegative slack over the exact outside fibers of \(\mathcal G\). The nonempty fiber patterns on the other 13 points have VC dimension at most 6; those whose fiber shatters a fixed singleton have VC dimension at most 5, since that singleton can be adjoined to any shattered outside set. Sauer–Shelah therefore gives
\[
|\mathcal H|=|\mathcal G|
\le \sum_{j=0}^{6}\binom{13}{j}
+\frac23\cdot3\sum_{j=0}^{5}\binom{13}{j}
=4096+2(2380)=8856.
\]
Hence \(|\mathcal F|\le17{,}712<19{,}448=\binom{17}{7}\). Complement closure itself rules out a counterexample at \((17,7)\); families without that restriction remain untested.
