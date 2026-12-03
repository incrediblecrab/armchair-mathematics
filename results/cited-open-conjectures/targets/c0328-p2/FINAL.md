NO COUNTEREXAMPLE CONFIRMED: 3 epochs, 4 sandbox runs.

LOG:
The mathematical statement is true: the latest KOH comparison covers every remaining rank for a=3. It also works when the other side is 4, so that family needs no separate midpoint argument.

Exact test. Write G(r,s)=[r+s choose r]_q and g(r,s;k)=[q^k](1−q)G(r,s). Both rectangles have area N=ad=bc. Their difference is symmetric about N/2 and has constant coefficient zero, so nonnegativity and unimodality together are equivalent to g(b,c;k)≥g(a,d;k) for 1≤k≤floor(N/2). A negative gain difference, not a plateau, would certify failure. If either b or c equals a, the difference is zero.

Proof tool. In the KOH identity for G(n,s), the summand for a partition λ of n has shift 2Σ_i binom(λ_i,2). At each drop λ_i>λ_{i+1} its factor is G(λ_i−λ_{i+1}, i(s+2)−2Σ_{h≤i}λ_h). Each nonzero summand is symmetric and unimodal about ns/2, so omitted summands cannot reduce a gain through the midpoint.

a=1,2. For a=1, subtracting G(1,d) subtracts one from every coefficient of G(b,c), preserving unimodality and nonnegativity. For a=2, write the sides as 2m and s, so d=ms. Through d, G(2,d) gains one at even ranks and zero at odd ranks. At positive even k<2m the product for (1−q)G(s,2m) counts partitions using parts 2 through s, including the all-twos partition. At even 2m≤k≤d the KOH summand for (2^m), namely q^(2m)G(2,m(s−2)), supplies gain one by the same two-row formula. Odd ranks are safe by Gaussian unimodality.

a=3: exact residual. In every nontrivial case one side is divisible by 3; write the sides as 3m and s with m≥2, s≥4, and d=ms. Let p(k) count nonnegative solutions of 2u+3v=k, zero for negative k, and put F(x)=max(0,floor((x+1)/2)). Through the midpoint, g(3,L;k)=p(k)−F(k−L): no pair of numerator corrections enters, and (q+q²+q³)/((1−q²)(1−q³))=q/((1−q)(1−q²)). The (3^m) summand of G(3m,s) is q^(6m)G(3,d−4m), with the same midpoint as G(3,d). After subtracting its gain, the required gain is exactly
R(k)=Σ_{r=0}^{m−1}(1_{k=6r}+1_{6r+2≤k≤d+2r}).
Indeed, p(k)−p(k−6m) counts v<2m. Pairing v=2r and 2r+1 gives one solution at k=6r and one at each k≥6r+2. The correction F(k−d)−F(k−d−2m)=Σ_r 1_{k>d+2r} truncates each interval at its stated endpoint.

Covering R(k). For each r, the partition (3^r,1^{3(m−r)}) supplies gain one at its first rank 6r. For the interval use (3^r,2^j,1^t), where 1≤j≤m−r and t=3(m−r)−2j. Its KOH term is q^e G(1,A)G(1,B)G(1,C), with e=6r+2j, A=r(s−4), B=A+j(s−2), C=B+ts. For 0≤n≤B its gain at e+n is [q^n]G(1,A)G(1,B)≥1: multiplication by 1−q cancels the last factor to 1−q^(C+1), and C≥B. Thus j covers [6r+2j,(r+j)s+2r]. The starts advance by two, B≥2 even for s=4, and the last endpoint is d+2r. There is no gap. At a fixed rank only one covering term per required r is needed; different r use distinct partitions, all distinct from (3^m). This proves the gain inequality throughout the first half, hence the claim by symmetry.

Search evidence and dead ends. Strict increase alone was insufficient since g(3,d;6j)=j+1 for 6j≤d. The earlier scan of 212,663 selected multiples of six had minimum surplus 4 but missed k>d. The latest restricted-KOH scan reported minimum surplus 1 over 5,835,960 tested ranks for 2≤m≤40, 5≤s≤120. For (m,s)=(2,5), the full gain differences are (10−7)−(7−5)=1 at k=6 and (25−23)−(15−14)=1 at k=11. These are positive margins, not counterexamples. The interval proof, rather than extrapolation from either scan, closes the question; no parameter range remains to search.
