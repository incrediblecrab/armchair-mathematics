REPORT:

**No counterexample exists for any primitive step \(8193\le q\le262144\), at any length \(N\ge6\).** Together with the previously reported sweep through \(8192\), this means a counterexample would require reduced step \(q>262144\). The result supports the conjecture but does not prove it.

All **253,952** steps satisfied \(2q\ge3R^2\), so the root-span bound ruled out \(k>R\) throughout. That left 121,461 steps with \(R<5\), and another 19,695 had no primitive pair close enough to occur in a winning cluster. For the remaining 112,796 steps, the CRT sweep tested **2,197,452,128** clusters across 2,789,204 anchored residue classes, including period crossings. None had index span below \(H(k)\).

The smallest **tested** margin was \(+9\): \(5041+9240n\) has consecutive square hits at indices \(0,3,8,15,16\), with roots \(71,181,281,379,391\). Its fifth hit requires **17 terms**; the benchmark’s fifth requires **8**. Thus even the closest tested cluster was a loss, and the proposed step range is exhausted.
