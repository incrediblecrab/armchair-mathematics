REPORT:

**The degree-10 checksum hypothesis is ruled out.** The exact maximum weight of a collision-free union of fibers is **2,143**, attained by the single signature \((1,0,9)\). A tiling requires \(1,814,400/45=40,320\) even permutations.

I enumerated all \(1,814,400\) odd permutations \(g\). In every row, swapping each of the 45 pairs of entries gave **45 distinct signatures**. Two signatures in the same row cannot both be selected: if they come from \(tg\) and \(ug\), then \(g=t(tg)=u(ug)\) has two factorizations. After 2,520 odd rows there were 744,252 distinct conflict edges; by 57,960 rows, **all \(\binom{1331}{2}=885,115\) edges** had appeared. Thus no two distinct fibers can coexist.

The exhaustive even-fiber counts, written as `fiber size: number of signatures`, were `572: 5, 812: 55, 1350: 550, 1353: 550, 1377: 110, 1380: 1, 1903: 5, 2143: 55`. A largest fiber therefore covers exactly \(45\cdot2,143=96,435\) odd permutations without duplication. This rejects the entire proposed family, not the conjecture for all \(n\ge4\).
