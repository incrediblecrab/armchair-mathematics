REPORT:
No counterexample. All **2,187 labelled annular fillings** admit a coloring in which both triples are already rainbow, so neither apex needs the shared vertex \(x\) to supply a third color. This rules out the hypothesis for all **\(48^7=587{,}068{,}342{,}272\)** labelled filling-and-marking choices.

For each filling, the exact SAT test required every markable triangle to be rainbow and checked \(|\phi(N(v))|\ge3\) on every vertex **before** adding tips, including the colors of \(u,v\) in their neighbors’ tests. Each filling admitted **11–37** double-rainbow rim traces up to color permutation under these requirements. Every such witness survives every marking: give each new tip the missing color of its face. The tip sees three colors, and no existing vertex loses a neighbor color.

The proposed conflict was real but conditional. With all pre-fan triangles marked, **1,256** fillings extended the fixed triples `010` and `232` both at \(x=1\) and at \(x=3\): one choice satisfies only \(v\), the other only \(u\). But once the rim was freed, every fully marked filling had **37–70** joint passing rim traces up to color permutation.

For an explicit witness, use diagonal \(o_i s_{i+1}\) in every square, with \(o_i,s_i\) the outer and inner vertices indexed modulo seven in the stated rim order. Color the outer rim `3013132`, the inner rim `0120201`, the hub `3`, and \(u,v\) both `0`. The two triples see \(\{0,1,3\}\) and \(\{1,2,3\}\), respectively. The shared-witness obstruction is therefore excluded for this family, not for near-triangulations in general.
