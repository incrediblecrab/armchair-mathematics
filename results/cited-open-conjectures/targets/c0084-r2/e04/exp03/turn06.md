REPORT:

**No counterexample.** The five-point construction fails before the degree test: for every jointly hidden pair \((H,x)\) found, \(rsrx\) is the **Bruhat join** of \(rsx\) and \(srx\). Any top containing both therefore contains the sixth point, even without requiring \(w\in M_J\).

In the requested bounds, 22 nonstandard conjugates and 12 starts gave 33 coset minima for which both \(rx\) and \(sx\) lost a required right descent. Of the 376 maximal tops through length 14, 267 contained both second-layer points for at least one such pair. All 1,970 resulting triples contained \(rsrx\); their full base defects ranged from 4 to 27. None had \(d_w(x)=\ell(w)\).

Extending to \(\ell(g)\le9\) and \(\ell(x)\le12\) gave **1,347 jointly hidden pairs**, with no separating top of **any** length. The exact test starts with \((rsx,srx,rsrx)\) and reads a top word from right to left, replacing each residual \(u\) by \(uj\) if letter \(j\) shortens it. By Bruhat lifting, scanning a reduced word for \(w\) exhausts a target exactly when it lies below \(w\). No pair admitted a reachable state \((e,e,z)\) with \(z\ne e\).

**Rebuildable minimum-defect example:** in product order, take \(g=ac\), \(H=g\langle a,b\rangle g^{-1}\), \(r=acaca\), \(s=abcba\), \(x=aba\), and \(w=acabacaba\). Here \(\ell(w)=9\), \(|I_w|=90\), and \(d_w(x)=13\). Direct left-reflection enumeration gives \(d_w(rx)=9\) at `acacba` and \(d_w(sx)=10\) at `abca`; both lose descent \(b\). The sixth point `acabacba` lies below \(w\), and all six slice degrees are 3. The complete eligible upward list, as **(endpoint, full degree)**, is **(`caba`, 12), (`cacaba`, 9), (`cabacaba`, 9)**.

The tested mechanism is ruled out for these subgroup–start pairs. The general parabolic assertion remains unresolved.
