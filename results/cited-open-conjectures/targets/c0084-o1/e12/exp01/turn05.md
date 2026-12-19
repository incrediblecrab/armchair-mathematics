REPORT:
**The stronger hypothesis holds at every top length in type \((3,4,\infty)\).** The exact computation found no \(x<z\le w\) of coranks five and three with \(q_w(x)=0<q_w(z)\). Consequently, if a corank-five start has zero defect but positive defect occurs above it, **some cover of the start has positive defect**: corank three is excluded, coranks zero through two have zero defect, and every comparable corank-four point is a cover. This rules out a lookup counterexample at corank five in this type, not at higher coranks.

**What was counted.** For a corank-\(k\) target \(v\), the detector counts distinct upward reflection neighbors in \(I_w\), capped at \(k+1\). Each \(y\le w\) is represented once by its distinguished reduced subword in the canonical word for \(w\). Deleting one marked letter of that subword gives each downward reflection neighbor of \(y\) exactly once by strong exchange, even when the remaining word is not reduced. Thus an output of \(k\) means \(q_w(v)=0\), and \(k+1\) means \(q_w(v)>0\). Before capping, the counts agreed with full-interval enumeration on all 7,585 reduced corank-five target masks and 7,421 reduced corank-three target masks through top length eight.

**All-length certificate.** The minimized detectors had 991 states at corank five and 283 at corank three. Reading nested masks covers every \(x\le z\le w\) by the subword property. The joint search reached **13,443 states**, and the reachable set was checked to be closed under all **120,987 transitions**. Among states where both targets were valid, the capped output pairs had counts
\[
(5,3):390,\qquad (5,4):0,\qquad (6,3):342,\qquad (6,4):82.
\]
The missing pair \((5,4)\) is exactly the proposed exception. Closure, rather than a word-length cutoff, gives the all-length exclusion. Turn 4 contains the self-contained replay code; the sorted reachable-state relation has SHA-256 `08ece823f5a1a3efaa267f0522f7c9252e8f23523237d59c0bbef54207803da2`.
