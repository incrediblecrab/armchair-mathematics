REPORT:
**No reversal occurred.** The 11-, 12-, and 13-vertex orders had respectively 44, 117, and 295 noncomplete seeds of maximum degree 5, up to isomorphism. All 456 lost to the complete tree before expansion, and all **2,280** comparisons after \(h=1,2,4,8,16\) rounds remained strictly in its favor.

The comparisons used exact integer distance-matrix products, with one coordinate per nonempty seed-vertex/depth cell. Let \(L_t,U_t\) be the minimum and maximum coordinate ratios of \(D^{t+1}\mathbf1\) to \(D^t\mathbf1\). Every expanded rival \(T\) satisfied \(L_2(T)>U_{13}(C)\): the rival lower bound separated by iteration 2, the baseline upper bound used at most 13 iterations, and these bounds are nested.

The **smallest expanded gap** occurred at \(m=12,h=1,n=50\). Give the root five children. Give those children respectively \((3,3,0,0,0)\) leaves for the rival seed and \((4,2,0,0,0)\) for the complete seed, then fill every unused degree slot once. The exact bounds were
\[
\frac{129094101}{10^8}<\rho(T)-\rho(C)<\frac{129094104}{10^8}.
\]

At each seed order, the same rival stayed closest at every tested height. Its absolute gap **grew** with expansion, although its gap relative to \(\rho(C)\) shrank. This rules out the reversal hypothesis on the specified grid; it supports but does not prove the conjecture.
