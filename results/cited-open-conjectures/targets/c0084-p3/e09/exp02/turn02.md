REPORT:

**No counterexample in the prescribed range.** For affine \(C_3\) with \(p=(\tfrac12,0,0)\) and \(J=\{s_0,s_2,s_3\}\), I tested all 227 full-support maximal tops with \(\ell(w)-5\le16\). Among 15,392 comparable maximal pairs \((x,w)\), 6,308 had \(q_w(x)=0\), and 62 of those had a positive-defect witness above \(x\). **All 62 had a positive-defect eligible cover**; 17 had exactly one eligible positive detector, even counting noncovers.

The proposed obstruction occurred at 28 starts: a positive upward quotient neighbor moved the half-integral coordinate to another axis but failed to connect the maximal lifts. None lost all eligible detectors. The exact counts below are **edge occurrences**, not starts:

| Effect on half-integral coordinate | All starts: failed lift | All starts: lifted | Zero starts: failed lift | Zero starts: lifted |
|---|---:|---:|---:|---:|
| Moved to another axis | 18,896 | 11,901 | 38 | 84 |
| Changed value on the same axis | 1,768 | 5,100 | 0 | 4 |
| Unchanged | 10,865 | 12,091 | 11 | 35 |

**Shortest example of the obstruction.** Write words in the stated generator numbering, acting rightmost first. Take \(w=\texttt{01231012320}\) and \(x=X_p=\texttt{32320}\). Here \(|I_w|=176\) and \(d_w(x)=\ell(w)=11\). Swapping coordinates 1 and 3 sends \(p\) to \(\nu=(0,0,\tfrac12)\), where \(X_\nu=\texttt{2312320}\) has degree 12. But the swap sends \(x\) to \(\texttt{231230}\ne X_\nu\). The **complete** eligible upward list is:

| Left reflection | Maximal endpoint \(y\) | \(\ell(y)-\ell(x)\) | \(d_w(y)\) |
|---|---|---:|---:|
| Swap coordinates 1 and 2 | `312320` | 1 | 12 |
| Reflect in \(x_2=\tfrac12\) | `31012320` | 3 | 11 |

I tested comparability by reduced-word subwords and eligibility by the literal equality \(rX_\mu=X_\nu\). At every element of every tested interval, the degree from Lemma 6.1 also agreed with an independent full Bruhat-graph count by single-letter deletion, retaining nonreduced endpoints. Thus the missing-lift mechanism is real, but it does not falsify the assertion anywhere in this bounded family.
