REPORT:

Neither `answer_P` nor `answer_notP` is proved. **The proposed search from padded majority-seven cannot reach \(85/32\) by any sequence of neutral or improving face switches.** Its exact best reachable score is \(70/32\), and the exact best one-switch gain after the specified first switch is zero.

The Turn 5 Lean block compiled without `sorry`. Its main specialization in `SepticPlateau` is:

```lean
theorem majorityPlateau {g : Cube (Fin 16) → ℝ}
    (path : Relation.ReflTransGen Move majority g) :
    Corners g ∧ singletonSum g = singletonSum majority :=
  plateauClosed majorityCorners path
```

The invariant `Corners` says that the output is \(-1\) at every point with at most three positive signs, and \(+1\) at every point with at most three negative signs. Padded majority-seven has this property. To see why it persists, let a face pin \(p\) positive and \(m\) negative signs, with label \(a\chi_T\), and put \(r=|T|\). Assume \(p+m+r\le8\).

- **Nonconstant label.** If \(p\le2\), start with every free sign negative and toggle one coordinate in \(T\). Both points have at most three positives, so their outputs agree, but their labels are opposite. Thus \(p\ge3\), and symmetrically \(m\ge3\). If \(r\ge2\), the budget forces \(p=m=3,\ r=2\). The all-negative and all-positive free assignments then have the same parity label but opposite corner outputs. Hence \(r=1\). At least one of \(p,m\) equals three; the corresponding extremal assignment forces \(a=+1\). Switching therefore **loses** \(4\cdot2^{-(p+m)}\) in singleton sum.
- **Constant label.** The gain is \(-4a\,2^{-(p+m)}(p-m)\). If \(p\le3\), the all-negative free assignment forces \(a=-1\); this also forces \(m\ge4\), since otherwise the opposite free assignment would force \(a=+1\). The gain is strictly negative. The symmetric argument covers \(m\le3\). Thus every nondecreasing switch has **exactly four pins of each sign**. Its gain is zero, and neither switched face meets a protected corner.

This proves closure by induction, including for faces that cross arbitrarily many earlier switches.

**Replay and exact score.** Take voters \(0,\ldots,6\), pin \(0,1,2,3\) positive and \(7,8,9,10\) negative, and switch this face and its antipode. Each original voter has singleton coefficient \(\binom63/2^6=20/64\): it is pivotal exactly when the other six split evenly. The switch subtracts \(1/64\) from each positive pin’s coefficient and adds \(1/64\) to each negative pin’s coefficient, leaving the others unchanged. The resulting sum is
\[
\frac{4\cdot19+3\cdot20+4\cdot1}{64}=\frac{70}{32}.
\]
Undoing the switch attains gain zero, so the one-switch upper bound is attained.

Nor can a neutral path win by **lowering the degree** instead. This last observation is on paper: under independent signs of common mean \(t\), a four-positive, four-negative face has exactly the same probability as its antipode. Every neutral switch therefore preserves the entire biased expectation polynomial, whose \(t^7\) coefficient for majority-seven is \(-5/16\). Since that coefficient is the sum of the level-seven Fourier coefficients, the degree cannot fall below seven. Any escape from this starting table using the proposed moves must first accept a strict score loss; the proof does not rule out such paths or settle \(P\).
