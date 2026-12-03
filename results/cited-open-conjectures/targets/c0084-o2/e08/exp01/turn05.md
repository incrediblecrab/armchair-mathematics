REPORT: No counterexample. In both groups, every tested cover \(w\lessdot v\) that preserved \(q_v(x)=0\) left **at least two positive upward reflection neighbors** of \(x\). In no case did all the old detectors disappear.

| Group, \(J=\varnothing\) | Lower-top bound | Lower tops | Eligible seeds \((w,x)\) | Seed extensions \((w,x,v)\) | Extensions preserving \(q_v(x)=0\) |
|---|---:|---:|---:|---:|---:|
| Affine \(B_3\) | \(\ell(w)\le 41\) | 38,213 | 2,528 | 18,816 | 7,360 |
| \((m_{ab},m_{bc},m_{ac})=(4,6,2)\) | \(\ell(w)\le 31\) | 201,317 | 768 | 10,900 | 2,924 |

The search included **every Bruhat cover** of each seed top: 6,400 affine \(B_3\) extensions and 8,180 triangle extensions were neither left nor right simple ascents. None of those 6,400 preserved the zero source in affine \(B_3\); some did in the triangle. Degrees used all single-letter deletion products from reduced words, including nonreduced products. Only the top-cover test required a length-one drop.

An independently checked **nonsimple triangle near miss** shows exactly where the mechanism fails:
```text
x = bcbabcbacbcbabcba
z = acbacbabcbacbacbabcbacb
w = acbcbacbacbcbacbcbacbacbcbacb
v = abcbcbacbacbcbacbcbacbacbcbacb
```
Here \(x\le z\le w\lessdot v\), with \(\ell(w)=29\) and \(\ell(v)=30\). The source stays at defect zero, and \(q_w(z)=2\) drops only to \(q_v(z)=1\), as intended. But only **two of the four** old detectors disappear. Rebuilding \(I_v\) by subwords and its edges by deletion gave \(|I_v|=11{,}520\), \(d_v(x)=30\), and \(d_v(z)=31\). Of the 13 upward neighbors of \(x\), `bcbabcbacbacbabcba` and `bcbabcbacbcbacbcba` both have degree 31; the other 11, including the unique new neighbor, have degree 30.

The one-cover mechanism looks unpromising: it can preserve both the zero source and the positive witness while removing detectors, but it never removed the last detector in these exhaustive ranges. This is bounded evidence, not a proof of the general assertion.
