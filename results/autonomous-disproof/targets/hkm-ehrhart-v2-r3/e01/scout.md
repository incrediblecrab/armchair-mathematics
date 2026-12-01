I don’t know a pre-paper counterexample to either part. The closest earlier source I know is Matsui, Higashitani, Nagazawa, Ohsugi and Hibi, *Roots of Ehrhart polynomials arising from graphs* (2011). I can’t attribute a counterexample in the proposed families to that work. Three older techniques give useful exact tests:

1. **Tripartite graphs: Hall matching and the interlacing Wronskian.** Hall’s theorem applied to positive and negative mass units gives the transport criterion in the question. It also simplifies the count: when \(M\le s\), the total absolute mass is \(2M\le 2s\), so **at most one part** can violate \(L_B\le s\). Consequently, with \(N=\sum_i a_i\),
   \[
   H_{a_1,\ldots,a_k}
   =H_{K_N}-\sum_i\bigl(H_{K_N}-H_{a_i,1^{N-a_i}}\bigr).
   \]
   Each subtraction counts exactly the violations for that one part; singleton parts impose no restriction. For the resulting rotated polynomials \(F,G\) of the larger and smaller graphs, normalize both to be monic. Interlacing requires \(F'G-FG'\ge0\) everywhere on \(\mathbb R\): after common factors cancel, \(G/F\) has simple poles with positive residues, so its derivative is nonpositive. Thus **one negative Wronskian value at a rational cut disproves (ii)** without having to isolate the outermost roots.

2. **Deleted matchings: separate the type-\(A\) root polytope from the cross-polytope.** Ardila, Beck, Hoşten, Pfeifle and Seashore, *Root polytopes and growth series of root lattices* (2011), is a pre-paper source for the complete-graph baseline. Let \(d=N-1\) and let \(X_d(s)=\sum_j2^j\binom dj\binom sj\) be the Ehrhart polynomial of the lattice cross-polytope. The proposed numerator correction gives the exact pencil
   \[
   H_{N,r}=H_{K_N}-\frac r2(X_d-X_{d-2}),
   \qquad
   H_{K_N}(s)=\sum_{j=0}^d\binom dj\binom{d+j}{j}\binom sj .
   \]
   The first identity follows from \(4t(1+t)^{d-2}=(1+t)^d-(1-t)^2(1+t)^{d-2}\). This puts the classical Laguerre test \(F'^2-FF''\) directly in a binomial basis: at each rational cut, only three polynomials need evaluation and differentiation for **all** matching sizes. A negative value certifies failure; nonnegative samples do not certify real-rootedness.

3. **Elongated bipartite graphs: use simplex slices as an independent count.** The two oriented edge sets of \(K_{a,b}\) span opposite copies of \(\Delta_{a-1}\times\Delta_{b-1}\). Slice by the coordinate sum \(j\) in the first part, and put \(p=\lfloor(s+j)/2\rfloor,\ q=\lfloor(s-j)/2\rfloor\). Then
   \[
   B_k(p,q)=[u^pv^q]\frac{(1-uv)^{k-1}}{(1-u)^k(1-v)^k},
   \qquad
   H_{a,b}(s)=\sum_{j=-s}^{s}B_a(p,q)B_b(q,p).
   \]
   Indeed, one signed coordinate contributes \((1-uv)/((1-u)(1-v))\); multiplying its \(k\)-th power by \(1/(1-uv)\) allows equal unused positive and negative mass. This checks the proposed dynamic program without using its recurrence. After interpolation, a quick exact rejection test precedes Sturm: if monic \(Q\) has **any negative coefficient**, its roots cannot all be nonpositive, since a product of factors \(x+\lambda\), \(\lambda\ge0\), has nonnegative coefficients. If the signs pass, the multiplicity-weighted Sturm count is still needed.

These are routes to certificates, not certificates for a particular parameter; they leave both parts undecided.
