REPORT:

**The two-block, one-marker construction cannot give a counterexample for any \(q=3^a\ge9\).** At \(q=9\), the exact bounded-multiplicity computation examined all \(2{,}306{,}025\) residual capacity vectors of length 32. Exactly \(32{,}878\) had no nonempty zero sum of length divisible by 9. Across their 713 cube-symmetry orbits, every marked layer \(t=28,\ldots,34\) attained all 729 targets after allowing whole 9-term chunks. Thus the single split \(j=3\) repaired all \(3{,}720{,}087\) markers for every pair passing the unmarked screen.

The full coverage has a proof for every proposed \(q\). Both blocks contain a \(3q\)-term zero sum by Theorem 2.5(ii), so a pair passing the unmarked screen must lack a \(4q\)-term zero sum in **each** block. In one block, remove all monochromatic \(q\)-term chunks, say \(m\) of them. If \(m\ge4\), four chunks suffice. Otherwise the residual contains at least
\[
(7-m)q-4-4(q-1)=(3-m)q
\]
disjoint opposite-vertex pairs: at most \(q-1\) terms per opposite-vertex class remain unpaired. Each pair sums to \((1,1,1)\). For \(m\le1\), take \(2q\) pairs; for \(m=2\), take \(q\) pairs and both chunks. Either gives a \(4q\)-term zero sum. Hence \(m=3\).

Lift each residual term \(v\) to \((v,1)\in H=C_q^4\). The lifted residual is zero-sum-free: any nonempty zero sum would have length \(q,2q\), or \(3q\) and could be completed to \(4q\) with chunks. Its length is \(4q-4=D(H)-1\), so **every target in \(H\) is a residual subsum**: append the negative of the target and apply the definition of \(D(H)\). For \(3q\le t<4q\), representing \((y,t\bmod q)\) gives a residual selection of length \(s<4q\) with \(t-s\in\{0,q,2q,3q\}\). Whole chunks therefore realize \(y\) at length exactly \(t\).

Now take \(3q+h-1\) terms of \(A\) summing to \(-u\) and \(4q-h\) terms of \(B\) summing to \(-w\). Both lengths lie in the proved range. With the marker these give exactly \(7q\) terms, and the last coordinate sums to \(4q\). Thus \(N_{7q}>0\) for every proposed sequence. This rules out the hypothesis, not counterexamples to the conjecture from other constructions.
