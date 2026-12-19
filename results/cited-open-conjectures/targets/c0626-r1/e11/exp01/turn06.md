REPORT:

**No counterexample.** The exact base computations and the induction establish the hypothesis: every sequence of length \(6m-1\) over \(G_m=C_2^3\oplus C_m^2\), for \(m=3^a\), has a \(2m\)- or \(4m\)-term zero sum. Consequently \(D(G_m)=4m\) and \(\ell(G_m)=2\), as conjectured. This settles this family, not the general conjecture.

**Base replay.** Pair terms with equal binary labels. With at most three singletons there are at least \(3m-2=D(C_m^3)\) tagged pairs. With five singletons, an XOR-zero quadruple gives the missing tag, of weight two. In both cases a nonempty tagged zero has weight \(m\) or \(2m\). Only seven singletons are hard.

At \(m=3\), the five-pair histograms avoiding an intact triple zero formed two affine orbits of size 216. The seven singleton quadruple constraints left respectively 2,187 and 128 spatial assignments. **Zero** admitted pair endpoints avoiding both lengths 6 and 12. At \(m=9\), the 53-term replay gave 864 candidate projected histograms in three affine orbits of sizes 432, 216 and 216. Two failed the intact-pair coefficient test; in the third, **0 of 2,187** quadruple assignments survived re-pairing.

**Inductive bridge.** Write \(m=3q\). Six disjoint \(q\)-pair zeros modulo \(q\) leave \(6q-1\) original terms. Induction supplies a seventh block of length \(2q\) or \(4q\) modulo \(q\). Tag the blocks by length divided by \(2q\) and spatial sum divided by \(q\), modulo three. For each possible final weight, the exact indexed subset recurrence checked all 27,027 six-tag-histogram/final-tag choices. The minimum number of zero unions of weight three or six was **one** in both cases.

Without six blocks, Kemnitz extraction gives five and leaves \(4q-4\) pairs. Inverse Kemnitz gives four residual sites of multiplicity \(q-1\). The one-block exchange is decisive: restoring a block cannot allow two disjoint \(q\)-zeros. If it contains an old site \(x\), remove that term and the \(q-1\) old copies. Extremality forces the other \(q-1\) restored terms to equal some \(y\), and the block sum \(x-y=0\) forces \(y=x\). If the block consists of outsiders, adjoining one outsider to the residual forces a \(q\)-zero. It must draw from more than one old site, so its removal leaves all four old sites **and** an outsider, contradicting extremality.

The four sites project to a cap modulo three: a collision gives a \(q\)-zero using \(q/3\) and \(2q/3\) copies; a collinear triple gives one using \(q/3\) of each. Thus the four projected counts are all \(-1\bmod q\).

**Why the lift and re-pairing checks suffice.** For the \(3m-4\) pair tags let \(F=\prod_i(1-[u_i])\) in \(\mathbb F_3[C_m^3]\). Changing a spatial lift changes the product in augmentation degree at least \(3m-5+3=3m-2\), above the top degree \(3m-3\). Hence \(m\) equal projected sites would give \(F=0\), whereas avoidance requires \(f(0)=1\) for its coefficient function. Distributing five homogeneous blocks under this cap leaves only the profiles
\[
(3q-1,3q-1,2q-1,q-1),\qquad (3q-1,2q-1,2q-1,2q-1).
\]

Every second difference annihilates \(f\), so \(f\) is affine modulo three. A site with \(m-1\) copies gives \((1-[u])F=0\). Since \(u\) has time coordinate one, and avoidance also requires \(f(-(2,Q))=0\) for each singleton quadruple sum \(Q\), the spatial linear part is nonzero. The seven \(Q\)'s therefore lie on one affine line. For each singleton \(s\), the four incident sums minus the three nonincident sums equal \(4s\), putting \(s\) on that same line.

For \(q\ge9\), changing at most two pairs cannot erase a site, and no nonzero count change of magnitude at most two preserves its residue modulo \(q\). For \(q=3\), the 864-histogram replay directly found **zero** distinct admissible changes. Swapping a singleton with a same-label endpoint therefore forces every odd label to be spatially constant modulo three. Its pairs lie on the doubled line, which meets at most two cap sites. The even label must supply the other two. But comparing the pairings \((a+c,b+d)\) and \((a+d,b+c)\) preserves their multiset only if \(a=b\) or \(c=d\), verified for all 6,561 endpoint quadruples. Thus at most one even-label pair can lie off its main site, insufficient for two required sites of multiplicity at least \(q-1\).

**Explicit \(m=81\) check.** At length 485 the profiles were \((80,80,53,26)\) and \((80,53,53,53)\), with 648 and 216 histograms respectively. The three orbit representatives had identity coefficients \(1,0,2\). In the only orbit with coefficient one—not itself an avoidance certificate—all 2,187 quadruple assignments required at least **159** even-label pairs off one site; zero survived. No spatial lifts were enumerated.

Finally, at length \(8m-1\), tagging \(3m-2\) pairs gives either a \(4m\)-zero or a \(2m\)-zero whose deletion leaves the proved \(6m-1\) threshold. For \(k\ge3\), Kemnitz supplies a \(2m\)-zero to peel. Sharpness at \(m=81\) is explicit: on the standard basis of \(C_2\oplus C_{162}^2\), put \(T=e_1e_2^{[161]}e_3^{[161]}\). Then
\[
N_{324}(0^{[323]}T)=0,\qquad N_{324}(0^{[324]}T)=1.
\]
Thus \(s_{324}=647\) and \(D=324\). The same basis construction gives the lower bounds for every positive power of three. If \(a=0\) is included, five binary terms have a repeat or a collision of distinct pair sums, and the paper’s Theorem 2.6 gives \(\ell(C_2^3)=2\) as well.
