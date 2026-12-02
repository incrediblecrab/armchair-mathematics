REPORT:
**The entire proposed family is ruled out.** Every admissible matrix \(A\) and every \(q=3^n\ge9\) gives a sequence of length \(10q-5\) containing a zero-sum subsequence of length \(5q\). This does not settle Conjecture 1.1 outside the family.

For the unmarked terms, the exact ternary carry search tested whether there are multiplicity vectors \(x,y\in\{0,\ldots,m-1\}^5\) with \(x+Ay\equiv0\pmod m\) and \(\sum_i(x_i+y_i)=5m\). The exhaustive results were:

| First unmarked witness | Cyclic classes | Labeled matrices |
|---|---:|---:|
| \(m=3\) | 8,098 | 40,470 |
| \(m=9\) | 118 | 590 |
| Neither: \(A=-I\) | 1 | 1 |

These are all 41,061 matrices with \(3\nmid\det A\). Every witness at \(m=3\) or \(9\) lifts to every requested \(q\): multiply all multiplicities by \(q/m\). The length becomes exactly \(5q\), the coordinate sum is divisible by \(q\), and no multiplicity exceeds \(q-1\).

For the sole exception \(A=-I\), take **all five marks**, \((q-3)/2\) copies of each \(e_i\), and \((q+1)/2\) copies of each \(-e_i\). The marks contribute \(2\) in each coordinate, so every coordinate sum is exactly \(2+(q-3)/2-(q+1)/2=0\). The length is \(5+5(q-1)=5q\). Thus there is no untested exponent at which this construction could become a counterexample.
