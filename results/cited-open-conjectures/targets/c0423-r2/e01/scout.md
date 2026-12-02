I know of **no counterexample for \(n>1\)**. The excluded value \(n=1\) has an exact certificate directly from \(P\). Three classical techniques sharpen the proposed searches; I have not run them, so I cannot claim verification through \(10^6\).

1. **Direct search: Jacobi’s two-square formula gives an independent check on the bitset.** Write \(A(k)=k(5k+1)/2\). For \(m\ge0\), the number of ordered pairs with \(A(y)+A(z)=m\) is exactly
   \[
   \frac{r_2(40m+2)}4=\sum_{d\mid 20m+1}\chi_4(d),
   \]
   where \(\chi_4\) is the nonprincipal character modulo \(4\). Indeed, \(40m+2=(10y+1)^2+(10z+1)^2\). Conversely, in every two-square representation both coordinates are odd and both squares are \(1\bmod5\), so each coordinate has exactly one sign making it \(1\bmod10\). Thus a compact **omission certificate** for any candidate \(n\) is one prime \(q\equiv3\bmod4\) of odd valuation in \(20(n-2A(x))+1\) for each \(x\) with \(2A(x)\le n\). For \(n=1\), only \(x=0\) qualifies, and \(21=3\cdot7\).

2. **Prime family: Gauss’s three-square formula and reduced binary forms give an exact control.** For the specified primes, \(r_3(2p)=12h(-8p)\). At \(p=11\), the reduced forms of discriminant \(-88\) are precisely \([1,0,22]\) and \([2,0,11]\), giving \(24\) triples. The signs and permutations of \((2,3,3)\) give all \(24\), so the proposed gap is exactly zero. For larger \(p\), a small class number means fewer triples to account for, but says nothing by itself about whether any coordinate is divisible by \(5\).

3. **Composite family: a Chinese-remainder refinement blocks a tenth slice.** At \(w=9\), the base residual is
   \[
   22702-25\cdot9^2=20677=23\cdot29\cdot31.
   \]
   Restricting to \(k=529j\) leaves this residual unchanged modulo \(23^2\), so its \(23\)-adic valuation stays exactly one. Thus \(j=1,\ldots,19\) gives parameters in the proposed window where **every \(|w|\le9\) fails**, before applying the squarefree and composite filters. This is a stronger test family, not a counterexample: each retained parameter still needs an obstruction for every remaining \(|w|\le\lfloor\sqrt t/5\rfloor\).
