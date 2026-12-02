REPORT:

No counterexample was found. The exact searches rule out a strict violation for **retained boxes modulo 8** at \(N=64,128,256,512,1024\), and for **deleted boxes modulo 16** at \(N=64,128,256\). Deleted boxes were not tested at the two larger orders.

| \(N\) | First violating size | Exact obstruction |
|---:|---:|---|
| 64 | 41 | Only one cube-free even core reached the required size of 20. Its maximum odd extension had size 8 in both families; the deleted-box catalog at this order includes every fiber mask. |
| 128 | 81 | A violation required a cube-free \(D=\{x:4x\in A\}\subseteq\mathbb Z_{32}\) with at least 17 elements, at least 7 of them even. None existed, even without box restrictions. |
| 256 | 161 | The single-lane capacity test left 211 candidate \(8\)-divisible cores for retained boxes and 20 unit orbits for deleted boxes. None extended to a qualifying \(4\)-divisible core. |
| 512 | 321 | Only 1 of 545 eligible retained-core unit orbits passed the capacity test; it had no qualifying extension. |
| 1024 | 641 | Only 10 of 4,977 eligible retained-core unit orbits passed; none had a qualifying extension. |

The decisive capacity test comes directly from the seven subset sums: if \(8x,8y,8(x+y)\in A\), no other lane can contain a translate of \(\{0,x,y,x+y\}\) in fiber coordinates. Such a translate would supply the other four entries of a cube. The test includes \(x=y\); it does not assume seven distinct residues.

As an equality control, \(A=\{1,3,4,5,7\}\subseteq\mathbb Z_8\) gave **zero cube witnesses among all 512 ordered generator triples**. Its inverse image modulo every tested \(N\) therefore has size exactly \(5N/8\) and remains cube-free. The box hypothesis looks unpromising as a route to exceeding that bound: even the few cores that passed the lane-capacity test failed at the next layer. This supports the conjecture but does not establish it in general.
