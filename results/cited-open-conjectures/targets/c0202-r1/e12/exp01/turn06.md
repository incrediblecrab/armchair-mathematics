REPORT:

**No nonexempt counterexample occurred.** For every \(40\le n\le128\), I tested every cut \(C=j2^{n-p}\) with odd \(1\le j<2^p\) and \(1\le p\le14\). Of 1,458,087 cuts, 207,945 had nonconstant first occurrences in both children. All **192,228** even-rank-to-odd-rank pairs satisfied \(a+b=2C-1\): their displayed words differed in exactly one bit.

The other **15,717** pairs were all exempt. Each predecessor was \(k>1\) copies of an odd-weight primitive root. Checking all relative rotations gave minimum distance exactly \(k\), equal to both the displayed distance and the absolute weight difference. The endpoint search used exact open-interval jumps, switching to an exact cyclic-prefix automaton for long chains. Both methods were cross-checked against direct rotation minima through \(n=12\).

The widest target gap was at \(n=128,\ C=2^{126}\), with ranks `72917650054486813599294558735378902454` and `97223533405982418132392744980505203273`. Their Gray words differ only at bit 2 from the left. An independent count found respectively `562882766124611619513723775` and `562882766124611619513723647` labeled words whose minimum rotation rank was at least each endpoint. The difference is 128, exactly the predecessor’s 128 distinct rotations, certifying that no necklace intervenes.

This rules out a reflection mismatch throughout the requested shallow splits. The evidence favors the conjecture but does not settle deeper splits or other lengths.
