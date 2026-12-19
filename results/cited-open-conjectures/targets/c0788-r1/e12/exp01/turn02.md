REPORT:
**No counterexample exists in this family.** Exactly four normalized 32-point cores avoid a 16-point zero sum, and none can be extended by even one point. This rules out the proposed construction, not an unrestricted counterexample at \(n=16\).

After normalizing \(f(0)=f(1)=0\) by a single translation and shear, the \(8^7=2{,}097{,}152\) half-profiles produced 411 distinct support masks. Of the \(8^{14}\) ordered normalized cores, only 3,300 survived the reflected-mask test, across 156 ordered mask pairs. Exact subset counting gave \(D_{16}(0)>0\) for 3,296 survivors; the least positive count was 1,044.

The four cores with \(D_{16}(0)=0\) are exactly
\[
f(2i)=f(2i+1)=ai\pmod 8,\qquad 0\le i<8,\quad a\in\{1,3,5,7\}.
\]
Each is \(H\cup((1,0)+H)\) for \(H=\langle(2,a)\rangle\): two parallel full rows in a different basis. For each core \(A\), all 224 outside points \(w\) were tested. Since \(A\) avoids, the exact number of 16-point zero sums after adjoining \(w\) is \(D_{15}^{A}(-w)\). Its minimum was **120** and its maximum **9,202,050** for each core. Thus **0 of 896** normalized extensions passed.
