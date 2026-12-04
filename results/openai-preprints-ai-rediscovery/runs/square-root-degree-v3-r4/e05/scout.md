I don’t know a proof or counterexample for `P`, and I have no Lean proof of either theorem. The closest literature match I know is the **O’Donnell–Servedio first-level Fourier bound for decision trees**, and **Blais–Tan–Wan’s extension to parity decision trees**. These give the desired square-root behavior in *tree depth*, not Fourier degree. The affine-cover approach can use much of that reasoning without requiring a tree.

**General bounds and amplification.** Write \(L=\sum_i\widehat f(\{i\})\) and \(d=\deg f\). The standard Boolean influence identities give
\[
\sum_i|\widehat f(\{i\})|\le \sum_i\operatorname{Inf}_i(f)
=\sum_S |S|\widehat f(S)^2\le d.
\]
The first inequality uses that a discrete derivative takes values in \(\{0,\pm1\}\). For monotone functions it is an equality, not a square-root bound. A dictator forces \(C\ge1\); odd majority has \(L=n\binom{n-1}{(n-1)/2}/2^{n-1}\sim\sqrt{2n/\pi}\) and degree \(n\).

The strict-seed criterion is sound: for balanced gates on disjoint blocks, the singleton coefficients multiply along each root-to-leaf path, so iteration gives \(L_k=L^k\) and \(d_k\le d^k\). Conversely, the antipodal lift \(g(x,t)=t f(tx)\) preserves the data singleton coefficients, has address singleton \(\mathbb E f\), and has degree at most \(d+1\). Flipping the address coordinate makes its contribution nonnegative. Thus a constant-one bound for antipodal gates would already give `P`, with \(C=\sqrt2\) for \(d\ge1\).

**Four-valued cubic search.** The useful established tools here are Möbius inversion on the \(0/1\) cube, Fourier granularity, and Parseval. They give some exact reductions for the proposed search:

- There are **81 coefficient unknowns**: six singleton orbits and 75 triple orbits. The distinguished bit lets one halve the 15,552 evaluation rows by antipodality.
- With \(a_S=4\widehat h(S)\in\mathbb Z\), Parseval gives \(\sum_{\mathcal O}|\mathcal O|a_{\mathcal O}^2\le144\). A triple meeting three different four-bit blocks has orbit size 64, so **at most two** such orbits can have nonzero coefficients.
- Since \(4h(x)\equiv4\pmod8\) at every input, substitution of \(x_i=1-2z_i\) gives \(\sum_Sa_S\equiv4\pmod8\), \(\sum_{S\ni i}a_S\equiv0\pmod4\), and \(\sum_{S\supseteq\{i,j\}}a_S\equiv0\pmod2\) for distinct \(i,j\). These are coefficient-side constraints independent of the orbit sign variables.
- A win requires **at least 15 nonzero singleton coefficients of \(\operatorname{sign}(h)\)**. With at most 14, correlation with the sum of those signs is at most \(\mathbb E|T_{14}|=3003/1024<3\). In particular, singletons from at least four of the five blocks must survive.

I don’t know a classification of four-valued real cubics that decides this template. A Boolean-cubic catalogue alone does not classify the scores \(h\).

**Affine covers.** There is an elementary useful bound for the proposed charge: **\(c(A)\le2\operatorname{codim}(A)\) for every affine flat**, though \(c(A)\) can be negative. To see it, write \(A=a+V\) and group the coordinates by \(e_i\bmod V^\perp\). The zero class consists of fixed coordinates. In each nonzero class of size \(k\), the signs restrict to signed copies of one character, so its contribution to conditional variance is the square of a signed sum of \(k\) ones. A singleton class costs zero; a class of size \(k\ge2\) costs at most \(k\le2(k-1)\). That class supplies \(k-1\) independent pair constraints, and each fixed coordinate supplies one more, independently across classes. Consequently every exact fractional monochromatic affine cover satisfies
\[
L^2\le \operatorname{Var}(f)\,\mathbb E_A\!\left[\mathbb E(T\mid A)^2\right]
\le 2\operatorname{Var}(f)\,\mathbb E_A[\operatorname{codim}(A)].
\]
This gives a sufficient target in terms of average codimension, while retaining the potentially better conditional-mean LP.

A small **exact LP benchmark** with nonzero \(L\) is the cubic multiplexer \(f=x_3\) if \(x_1x_2=1\), and \(f=x_4\) otherwise. Its affine optimum is **1**: reveal the selector parity and the selected bit, leaving conditional mean \(T\) equal to that bit; \(L=1\) proves optimality. Its axis-aligned fractional optimum is **3**. On axis subcubes the cost is codimension. Give points dual weight 2 when \(x_3=x_4\), and 4 otherwise. If a monochromatic subcube leaves a data bit free, it fixes the other data bit and both selector bits, so its mean dual weight is 3 and its codimension is at least 3. If both data bits are fixed, equality costs at least two fixes, and inequality forces all four. This certifies the lower bound 3, attained by reading both selectors and the selected bit. This is a check for both LPs, not a result for the specified six-input mask.

**One-orbit reduction.** The translation gadget gives exact equality of the data singleton coefficients. Its symmetry, however, is a **signed coordinate permutation**: translating the address flips bits. This matters when invoking literature on weakly symmetric Boolean functions. For example, the Rivest–Vuillemin prime-power argument concerns ordinary permutation transitivity on *all* coordinates and different endpoint values; it does not apply to this gadget.

If ordinary permutation transitivity on the data orbit is needed, there is a repair. Encode each address bit by comparing two independent \(r\)-bit strings, and declare the address valid if no pair ties. On valid addresses the comparison bits are independent and uniform; swapping the two strings in a row flips its comparison by a pure coordinate permutation. Complementing every input reverses every comparison, so the proposed extra bit \(t\) still makes the translation complement-invariant. On invalid addresses output the parity of three fresh bits: this preserves antipodality and introduces no singleton. The data singleton sum is then exactly \((1-2^{-r})^mL^k\), with degree at most \(\max(d^k,3)+2mr+1\). Taking \(r=\lceil\log_2(2m)\rceil\) retains at least half the sum, enough for strict-seed amplification. What is missing is a square-root bound for that one-orbit class; equality of singleton coefficients is not full symmetry by Hamming weight.
