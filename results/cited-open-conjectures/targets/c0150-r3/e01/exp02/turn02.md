REPORT:

**No counterexample in the prescribed interleaving scan.** The 324 parameter tuples remaining after skipping equal or reversed spines gave 81 distinct unordered pairs of nonisomorphic trees, of orders 20 to 70. All 81 pairs had unequal stable principal specializations. This rules out the hypothesis in the tested range, not Conjecture 2.11 in general.

The first difference appeared early. Starting at the smallest weight supported by either tree, **40 pairs differed at that weight, 39 one degree later, and 2 two degrees later**. These are exact integer coloring counts: through weight \(D\), only colors \(0,\ldots,D\) can contribute. For the 20-vertex seed, the coefficients of \(q^9\) were **2** for `01001101` and **0** for `01101001`. A longest-agreeing example was \((u,v,a,b)=(001,0010,1,3)\): the two 50-vertex trees agreed through degree 21, then had coefficients **700** and **702** at degree 22, respectively.

The run calculation identified where the interval argument stops: for every pair, the aggregate inclusion–exclusion contributions agreed for zero and one selected spine-edge run, but **already differed for exactly two runs** at \(q=2\bmod 1{,}000{,}000{,}007\). The product of the squared differences of the **total** specialization residues over all 81 pairs was \(46{,}075{,}370\) modulo that prime, independently certifying that no pair tied.
