REPORT:
No counterexample. **The 17-word hypothesis is ruled out for every modulus, even or odd.** On eight active coordinates, the maximum is 16 words whenever those coordinates contain a translate of \(B\): the star attains 16, and the computation excludes 17.

I enumerated all **5,959,709 labelled 17-member downsets of holes** satisfying \(|H_1\cup H_2|\le4\) for every pair, including self-pairs. Here a hole is the complement of a word within the eight labels. This enumeration suffices: any larger compatible family can be closed upward in words and then trimmed to a 17-member upset. Whenever \(|H_1\cup H_2|=4\), its four-label complement is a **forced translate** of \(B\).

- **5,773,313** candidates forced more than eight distinct translates. This is impossible: fixing \(b\in B\), distinct shifts must send \(b\) to distinct active labels.
- **185,388** more forced one label \(x\) into more than four distinct translates. This is impossible because each such shift is \(x-b\) for some \(b\in B\).
- The remaining **1,008** formed two relabelling orbits, of sizes **840** and **168**, with the same obstruction. Both force all five four-subsets of \(\{3,4,5,6,7\}\). Each of those five labels already lies in four translates, and only three other labels remain, so no additional four-label translate is possible. Yet both families contain singleton holes \(\{3\}\) and \(\{4\}\), and none of the five forced translates avoids their union.

No witness system reached the Smith normal form step. This supports the conjectured density \(1/16\) for the eight-active-coordinate construction; it does not settle the conjecture for unrestricted families.
