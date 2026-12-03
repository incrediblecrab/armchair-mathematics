REPORT:

The one-vertex-too-high hypothesis is ruled out for both \(k=8\) and \(k=9\). The SAT solver found avoiding colourings on 22 and 25 vertices, and direct enumeration verified both. Thus \(R_{\mathrm{ord}}(\mathrm{MC}_8,\mathrm{AP}_4)\ge23\) and \(R_{\mathrm{ord}}(\mathrm{MC}_9,\mathrm{AP}_4)\ge26\). These match the conjectured values as **lower bounds**; neither equality is established.

**Colourings.** For either \(k\), partition \([N]\), where \(N=3k-2\), into consecutive blocks of sizes \(2,\underbrace{3,\ldots,3}_{k-2},2\). Colour all within-block edges blue. Set \(s=1\). Process the triples \((x,y,z)\) from left to right: colour \(sx,sy\) blue, then set \(s=z\). Finally colour \(sN,(1,N-1),(2,N-1),(2,N)\) blue. All remaining edges are red.

| \(k,N\) | Blue edges | Blue \(\mathrm{AP}_4\) | Red \(\mathrm{MC}_k\) | Red increasing \(k\)-paths by endpoint pair \((1,N-1),(2,N-1),(2,N)\) |
|---|---:|---:|---:|---|
| 8, 22 | 36 | 0 | 0 | 1, 127, 64 |
| 9, 25 | 41 | 0 | 0 | 1, 255, 128 |

The check tested every \(a<b<c<d\) for the three blue edges \(ad,bd,bc\), and every increasing \(k\)-tuple for red consecutive edges. No red \(k\)-path had endpoints outside the three listed pairs. All three pairs are blue, so none of those paths closes to a red monotone cycle.
