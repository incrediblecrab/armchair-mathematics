REPORT:

**No five-point complement \(D\) in a prime cyclic group gives a counterexample.** The exact maximum is \(32\), attained by taking all sets containing \(B\). Its density is \(32/2^p=2^{-|B|}\). This rules out the proposed counterexample class, not counterexamples for arbitrary \(B\).

For \(7\le p\le89\), the computation tested **1,654 separated-run parameters in 827 affine classes**. All 827 passed the exact XOR check on the first attempt. Of these, 798 admitted an affine image of width \(w\) with \(3w<p\); the other 29 all occurred at \(p\le23\).

The certificate uses holes \(X=S^c\). After downward closure and translation of one active singleton to zero, every hole lies in \(H=D-D\): each active singleton must share a translate of \(D\) with zero. The computation assigned five-bit columns to \(H\) and verified, for every shift \(t\), that the \(2^{|(D+t)\cap H|}\) subset XORs on its trace were distinct. Compatible holes lie in a common trace, so distinct family members receive distinct XORs. There are only 32 XOR values.

One certificate where \(3w<p\) **fails** is \(p=23,\ D=\{0,1,2,3,10\}\), whose best affine width is 9. The columns in residue order, with zeros off \(H\), are
`16,1,2,4,0,0,0,1,2,4,8,0,0,1,2,4,8,0,0,0,2,4,8`.
The 23 translates had trace sizes \(1,2,3,4,5\) with multiplicities \(1,6,7,4,5\), respectively; every trace passed.

For **\(p>90\)** no enumeration is needed. A shortest circular gap among \(0,u,2u,3u,4u\) gives \(1\le j\le4\) with \(ju\) within \(p/5\) of zero. Thus \(jD\) fits in width \(w\le p/5+3j\le p/5+12\), so \(3w<p\). Move the dilated block into \([0,w]\) and lift its difference set into \([-w,w]\). Every shift meeting that support has a unique representative in \([-2w,w]\), and \(3w<p\) makes its trace an ordinary integer-translate trace. Assign columns in increasing coordinate order. At a coordinate there is one translate for each block position \(i=1,\ldots,5\); its earlier columns forbid at most \(2^{i-1}\) vectors. The total is at most \(31\), so a five-bit column is always available.

The two-run test covers every possible noninterval winner at \(d=5\). An empty hole and singletons alone give at most \(1+|D-D|\le22\) members. A strict winner therefore needs a pair-hole, and the two-witness matching obstruction forces that pair to have at least three covering translates. Its difference \(h\) then satisfies \(|D\cap(D+h)|\ge3\). In prime order, reading along \(h\) gives at most \(5-3=2\) runs: one is an affine interval, and two have lengths \(4+1\) or \(3+2\), exactly the cases tested.
