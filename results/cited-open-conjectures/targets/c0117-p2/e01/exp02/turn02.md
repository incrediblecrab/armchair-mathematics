REPORT:
**No counterexample occurs in the tested range.** For all 84 pairs with \(18\le n\le45\) and \(m\in\{n-2,n-1,n\}\), exact convolution gave 4,956 strictly positive coefficients of \(P_{m-1}P_{n+1}-P_mP_n\). The other 168 coefficients on the product support were zero: equality occurred exactly at \(d=2\) and \(d=m+n\) for each pair. The rows through size 46 were computed by Young-lattice branching, summing \((f^\lambda)^2\) by first-row length; each row summed to \(s!\).

Within four degrees of a right-product mode, the smallest left/right ratio was \(L/R\approx1.0208874283\), at \((m,n,d)=(45,45,25)\). The unique mode of \(P_{45}^2\) was 21. The exact coefficients are:

```text
L = [x^25](P_44 P_46) = 487652228731911414377471261874568260983409613601545672499781824537161753282533009848790963616901649153136561370
R = [x^25](P_45^2)     = 477674829975889829762015618393423698000486448735140524879760530654473201513344935818534995891637943056893642656
```

For each gap \(n-m=0,1,2\), the near-mode minimum decreased at every step from \(n=18\) to \(45\). Even in the closest case, \(1<L/R<46/45\): the normalized probability dropped, as hypothesized, but not enough to reverse the coefficient inequality. This rules out the proposed finite family as a source of counterexamples, not counterexamples to Conjecture 1.3 elsewhere.
