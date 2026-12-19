REPORT:

**The extension hypothesis fails.** Adjoining \(9\) by the specified modular cut preserves \((\deg D^3,-\chi_M([L_D^{-1}]))=(32,-1)\), but the class is not nef. The extended matroid has \(1,9,36,60,1\) flats by rank. Of its 672 strict flat intervals, exactly one fails: \([5,E\cup\{9\}]\), where the exact minimum required weight is \(13\) against a budget of \(12\).

The dual certificate assigns weight \(1/2\) to each of \(245,1256,356,3579,14589\). Every element outside \(5\) occurs in at most two of these planes, but their weighted demand is
\[
\tfrac12(6+10+2+2+6)=13>12.
\]

**No further rank-preserving extension can repair this class with the prescribed trace heights.** Above the closure of \(5\), the lines \(15\) and \(25\) each require weight \(4\), leaving residual budget \(A=4\). After subtracting these compulsory weights, exactly five planes have residual demand \(t_H=2\): the closures of \(245,1256,356,357,1458\). Every new line has zero compulsory weight, and every new plane has zero residual demand because its old trace is at most a line.

Nefness would require residual line weights \(z_i\ge0\) totaling \(A\), with \(\sum_{i<H}z_i\ge t_H\). It would also require \(\sum_{H>i}t_H\le A\) for each line \(i\), by the interval test on \([i,E']\): the planes above \(i\) partition the elements outside it. Thus
\[
20=\sum_H t_H^2
\;\le\;\sum_i z_i\sum_{H>i}t_H
\;\le\;A^2=16,
\]
a contradiction independent of the extension.

The same \(20>16\) obstruction occurred in all five tested \((32,-1)\) cores on the seed line support and all 22 tested relabeled-support profiles, including seven with \((24,-1)\). These near misses give no counterexample to Conjecture 1.2.
