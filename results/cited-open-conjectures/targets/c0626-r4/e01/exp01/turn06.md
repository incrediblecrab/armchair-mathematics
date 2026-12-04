REPORT:

**No counterexample exists in the proposed paired-lift families.** At \(q=4\), six marks can avoid a \(T\)-term zero sum, but seven cannot in either rank family. For every dyadic \(q\ge8\), the \(2q-1\) marks cannot avoid one if they occupy at most five types. This rules out the hypothesis, not a counterexample elsewhere: the conjecture remains undecided by this test.

**Exact \(q=4\) search.** For each indexed subset of marks, I computed its size \(l\), height sum \(A\), binary-sum weight \(w\), and \(d=(T-l-w)/2\). I rejected the configuration exactly when some subset had integral \(0\le d\le r-w\) and \((-A-d)\bmod 4\le w\). The table gives surviving search prefixes by depth, starting at one mark. Repeated marks were allowed.

| Ranks tested | An even-weight mark pinned at \((0,0)\) | All marks odd-weight |
|---|---|---|
| \(8,16,24\) | \(1,14,65,54,13,5,0\) | \(6,24,17,2,0,0,0\) |
| \(7,15,23\) | \(1,18,127,247,75,5,0,0\) | \(10,44,71,27,0,0,0,0\) |

The two branches are exhaustive. An even mark with binary vector \(v\) can be pinned using \(x\mapsto x+(1+\operatorname{parity}(x))v\); the height maps \(a\mapsto1-a\) and \(a\mapsto a+2(1+\operatorname{parity}(x))\) then allow height zero. These affine maps preserve the core and its \(T\)-term zero sums. The search ordered marks by height and binary mask, using lower bits first within adjacent coordinates indistinguishable on earlier marks.

The finite search also covers every larger proposed rank. Testing an odd mark alone, or a second even mark together with the pin, forces its vector to be within two bits of zero or of the all-ones vector: any feasible weight \(w\ge3\) accepts every height. Thus at most 16 coordinates are exceptional across all marks. Compress a larger rank to \(r_0=23\) or \(24\) by deleting nonexceptional coordinates. For a low subset weight \(w\le16\), feasibility is unchanged and \(d\) changes by a multiple of four. For a high weight \(w=r-s\), \(s\le16\), both \(d\) and \(r-w\) are unchanged, and the compressed weight is still at least three. Every subset test therefore has the same result.

**The near miss is exactly one short.** At \(r=8\), take the 16 core terms and append \((0,0)^{[3]}(0,1)^{[3]}\). The indexed count is \(N_{12}=0\), but the length is 22 rather than the required 23. Appending \((0,a)\) for \(a=0,1,2,3\) gives respectively \(N_{12}=70,70,966,966\).

**Larger \(q\).** At \(q=8\), the exhaustive one-bit computation found **zero failures among 10,268 attainable pairs of sumsets**, counted by color-size split. The reason extends to all dyadic \(q\ge8\). Project each mark vector to \(\operatorname{parity}(v)e_1\). Treat the marks and the first core pair as \(2q+1\) labels, colored by projected bit, with odd label value \(b=2a-1\bmod 2q\). Pair within each color and residue modulo four. At most three labels remain unpaired, leaving at least \(q-1\) pairs. Each divided pair sum is odd, so adding its translate grows any proper nonempty subset of \(C_q\). The pair subset sums therefore attain \(q/2\) after division. The selected labels have even counts of each color and sum \(q\bmod 2q\) before division; filling to \(T=r+q\) with complete core pairs gives a projected zero sum.

Finally, that projected solution **lifts**. Keep the parity of the count selected from each mark type, so the original binary sum is fixed. If its weight \(w<q-1\), keep the counts themselves: increasing the projected weight from \(w\bmod2\) to \(w\) decreases \(d\) by \(\lfloor w/2\rfloor\), which can be offset by that many additional height-one singletons. Capacity holds since \(r\ge2q\). If \(w\ge q-1\), every height residue works. With at most five types, the attainable mark counts of the fixed parity run in steps of two from at most five to at least \(2q-6\). Choose \(l=q\) for even \(w\), or \(l=q-1\) for odd \(w\); either choice makes \(0\le d\le r-w\). Thus the original sequence has \(N_T>0\) at the required length.
