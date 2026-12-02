REPORT:

**No primitive-predecessor counterexample exists at \(n=38,39,40,41\).** At all four lengths, every primitive predecessor with a successor in \(D_n\) differed from that successor in one bit **as displayed**, without rotation.

| \(n\) | Consecutive pairs with primitive predecessor | Pairs at displayed distance \(>1\), including periodic predecessors |
|---:|---:|---:|
| 38 | 7,233,615,333 | 13,797 |
| 39 | 14,096,302,709 | 316 |
| 40 | 27,487,764,474 | 26,286 |
| 41 | 53,634,713,549 | 0 |

The unrestricted SAT runs timed out and supplied no exclusions. The exhaustive result came from a rank-prefix decision diagram: at each split, the last accepted word on the left and the first on the right form the only new consecutive pair. Every pair at displayed distance greater than one was retained; the residual SAT query requiring a primitive predecessor and rotational distance greater than one was **UNSAT** at each length. The \(n=9\) control recovered \((001)^3\to(011)^3\), with rotation minima \(113,146\), \(C(114)=C(146)=75\), and minimum rotational distance \(3\). Enforcing primitivity excluded it.

**The wording of the exception matters.** If the first sentence is read as applying to *all lengths* and allowing only *odd-prime exponents*, there is an explicit counterexample:
\[
n=38,\qquad x=(0^{18}1)^2,\qquad y=(0^{17}11)^2.
\]
Their rotation-minimum ranks are \(u=1{,}048{,}574\) and \(w=1{,}048{,}578\). The three intervening BRGC words have rotation minima \(1,\ 2,\ 1{,}048{,}573\), respectively, so none is a first occurrence. Independently, counting indexed nonconstant words gave
\[
C(u+1)=C(w)=274{,}857{,}984{,}017,\qquad C(w+1)=274{,}857{,}983{,}998.
\]
The minimum rotational distance is exactly \(2\): the weights differ by two, and the displayed words attain that bound.

This pair has exponent **two**, but its primitive root has **odd weight**. It therefore does **not** refute an exception for *powers of odd-weight primitive words*, nor does it refute prime-length Conjecture 1. The primitive-witness hypothesis is ruled out at the four tested lengths, not in general.
