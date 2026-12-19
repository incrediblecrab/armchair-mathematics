REPORT:
No counterexample. Of **133,342** legal neighborhoods on 73 unequally weighted cores, **18,740** allowed a positive initial derivative of the Gram witness, and **4,243** even allowed \(Z>4/9\). Yet none passed the finite-mass crossing test for any new vector \(y\) or mass \(x>0\), with the old Gram fixed. Every core admitted a novel neighborhood improving its witness. Extending eight improving seeds a second time gave genuine spectral improvements on all eight, but exact upper certificates bounded \(s^+/n^2\le109/250<4/9\) for all **13,452** legal second neighborhoods and every second-cell mass.

The strongest near-equality test varied the old masses too. On nine cores, for all **13,047** legal neighborhoods, adding mass \(t\) to each cell of a designated triangle and mass \(x\) to the new cell gave the exact bound
\[
\frac{s^+}{n^2}\le\frac49-\frac{B}{8192n},\qquad n=B+3t+x,
\]
where \(B\) is the original total mass. This bounds the **actual spectrum**, not just the chosen lower witness: rational PSD matrices \(C\) give \(s^+/n^2\le\sum_{ij}w_iw_j(A_{ij}+C_{ij})^2\), and the quadratic upper bounds were checked over entire mass regions.

One reproducible family has ten-cell edge code `12608878368396` (edge \(ij\), \(i<j\), at bit \(j(j-1)/2+i\)), masses \((101,3,2,107,1,6,8,113,6,8)\), and designated triangle \(\{0,3,7\}\). Here \(B=355\), and the bound holds for all 314 legal neighborhoods. At fixed positive integer \(x\), the graph contains \(K_{t,t,t}\), so \(s^+/n^2\ge4t^2/n^2\to4/9\): **the threshold is approached but never crossed**. At the original masses, even two adjacent new cells of arbitrary masses were excluded for all 40,991 legal unordered neighborhood pairs, with \(s^+/n^2\le29127/65536=4/9-1/589824\).

The extension mechanism produces real gains, but the tested near misses favor (3). These exclusions do not cover arbitrary old weights or prove the conjecture.
