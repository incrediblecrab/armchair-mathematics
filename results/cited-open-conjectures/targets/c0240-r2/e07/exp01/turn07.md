REPORT:

**No counterexample exists at \(n=33\).** For every \(B\subseteq\mathbb Z/33\mathbb Z\), the maximum family size is exactly \(2^{33-|B|}\), attained by taking all sets containing \(B\). This confirms the conjectured density at this order, not at arbitrary orders.

The order-three-invariant code test certified **all 12,894,048 mixed affine classes**, including all 79,396 with \(4\le |B|\le9\). The orbit counts matched the Burnside enumeration. The first successful certificates had \(s=0,1,2\) in respectively 2,349,391, 2,937,045, and 7,607,612 classes. No class remained for weighted-mask search.

**Rebuildable certificate.** Take \(B=\{7,8,9,10,15,17,18,19,20,21,27,28,29,30,31,32\}\), with bit \(j\) denoting residue \(j\). Construct a binary code \(V\) from these generators:

- For each \(q\in[58,523,1913,1780,1872,308]\), include the word with three consecutive 11-bit blocks \((q,q,q)\), least significant block first.
- For each \(w\in[1838455,1240800,1632083,3032477,3458581,384627]\), write \(w=a+2^{11}h\) with \(0\le a<2^{11}\). Include \((a,h,a\mathbin{\mathrm{xor}}h)\) and its cyclic rotation by 11 positions.

The span has dimension 18. Restriction to **each of the 33 translates** of \(B\) has exactly four kernel words. Their union minus zero is a set \(D\) of 94 words. Joining \(x,y\in D\) when \(x\mathbin{\mathrm{xor}}y\in D\) gives exactly **180 edges, 84 triangles, and zero four-cliques**. Five family members in one coset of \(V\) would give a four-clique after subtracting one member: each pair agrees on the translate contained in its intersection. Thus the exact maximum is \(4\cdot2^{33-18}=131{,}072\), attained by the star.

For the **nonmixed** cases, the order-11 agreement bound was independently certified for all 2,048 masks. If \(a_j\) counts fibers containing \(j\) points of \(B\), projection modulo repetition gives the bound \(2^{33-|B|+a_2}\), while projection onto parity gives \(2^{33-|B|+a_1}\). At least one of \(a_1,a_2\) vanishes in every nonmixed case, so the better bound is exactly the star size.
