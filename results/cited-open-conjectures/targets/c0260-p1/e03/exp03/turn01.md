REPORT:
**The root-saturation hypothesis fails for the entire family: \(b(H_q)=1\) for every odd \(q\ge7\).** Feasibility for \(s=0,1,2,3,4\) is respectively **no, yes, yes, yes, yes**. The resulting cubic graphs all admit \((1^2,2^4)\)-packing edge-colorings, without relying on the 70-vertex cutoff.

| \(q\) | Colors of spokes \(u_iv_i\), in order \(i=1,\ldots,q-1\) | Color-class sizes in the three-lobe assembly, colors \(0,\ldots,5\) |
|---:|---|---|
| 7 | `345345` | \((21,21,6,7,7,7)\) |
| 9 | `34534534` | \((27,27,6,10,10,7)\) |
| 11 | `3425345345` | \((33,33,9,10,10,10)\) |

**Certificate.** Color \(xu_0\) ordinary \(0\) and \(xv_0\) ordinary \(1\). Give \(u_0u_1\) and \(v_0v_2\) strong color \(2\). On the remaining outer path, from \(u_1\) forward to \(u_0\), alternate \(0,1\); on the remaining inner path, from \(v_2\) forward by steps of two to \(v_0\), alternate \(1,0\). Both paths have even length, so their last edges have colors \(1\) and \(0\), respectively. Thus both ordinary classes are matchings, and the only strong color incident to \(\{x,u_0,v_0\}\) is \(2\). At least one is necessary because \(u_0\) has degree three.

For the spoke word, take the first \(q-1\) symbols of `345345…` unless \(q\equiv2\pmod3\). In that case take the first \(q-2\) symbols and insert `2` as the third symbol. Two distinct spokes conflict exactly when their indices differ by \(\pm1\) or \(\pm2\) modulo \(q\). Equal symbols from `345` are at least three positions apart, and the only additional pair to check across the wrap is \(1,q-1\). Their symbols differ: the unmodified word would fail this check exactly when \(q\equiv2\pmod3\), and then the insertion makes the last symbol `5` rather than `3`. Color \(2\) is also induced: the endpoints of \(u_0u_1\) and \(v_0v_2\) have no joining edge because \(u_0v_0\) was subdivided; when \(u_3v_3\) also receives \(2\), neither endpoint is adjacent to any of those four endpoints.

Finally, use the same certificate on all three lobes and color the three hub bridges \(3,4,5\), respectively. Each of these colors occurs internally only on spokes of nonzero index. No endpoint of such a spoke is adjacent to the hub or to a root, so adding its bridge preserves each induced matching. This rules out the proposed obstruction, not counterexamples outside this family.
