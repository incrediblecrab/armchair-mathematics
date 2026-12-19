{
  "reduction": "The coefficient statement is true: there is no failing size for a=1,2,3. Write G(r,s)=[r+s choose r]_q and E(r,s;k)=[q^k](1−q)G(r,s). Both rectangles have area N=ad=bc, so their difference is symmetric and has constant coefficient zero. Thus failure is equivalent to S(k)=E(b,c;k)−E(a,d;k)<0 at some k≤N/2. Order b≤c. For k≤c, the two statistics simply count partitions of k into parts in [2,b] and [2,a], respectively, so S(k)≥0. Tied rectangles give zero; a=1 follows by subtracting 1 from every Gaussian coefficient. The first nontrivial setting is therefore (a,b)=(2,3), with c even, N≥12 and only k>c needing comparison. In fact all of a=2 follows from (23): choose an even side r=2m of the larger rectangle and call the other side s. The partition (2^m) supplies q^r G(2,d−r). For r≤k≤d its first difference is exactly E(2,d;k)=1 if k is even and 0 otherwise. Every other nonzero summand of (23) is symmetric unimodal about N/2, hence cannot decrease this margin. Ranks k<r are already covered by k≤c. The last family below gives a uniform certificate for a=3.",
  "extreme_profiles": "The sharp lower margin is zero, attained at central ranks even for arbitrarily large, unequal rectangles. To see where leading-order analysis loses the sign, take k=floor(xt) and write y₊=max(y,0). In the first family, E(3,2t;k)=(x/6−(x−2)₊/2)t+O(1) for 0<x<3, against a parity indicator. In the second, E(4,3t;k)=(x²/48−(x−3)₊²/12)t²+O(t), against E(3,4t;k)=(x/6−(x−4)₊/2)t+O(1), for 0<x<6. The larger rectangle wins in both interiors. At the midpoint its displayed leading coefficient vanishes; the exact offset and parity then decide whether the margin grows or is exactly zero.",
  "families": [
    {
      "idea": "(a,b,c,d)=(2,3,2t,3t), t≥2. Read the rank as k=3t−h.",
      "why": "At fixed h, two partition counts each have leading term t/2. Their bounded difference must still dominate the parity indicator; a one-unit deficit would disprove unimodality.",
      "compute": "Put f(n)=floor(n/2)+1−ceil(n/3), the number of solutions of 2u+3v=n, and P₂(n)=floor(n/2)+1; set both to zero for n<0. The Gaussian product gives E(3,2t;k)=f(k)−P₂(k−2t−1) throughout the lower half. Subtracting E(2,3t;k) gives exactly S(3t−h)=floor(h/3) for 0≤h≤t.",
      "progress_signal": "The last three lower-half ranks h=0,1,2 attain equality for every t≥2. The cancellation is exact, not an asymptotic sign ambiguity."
    },
    {
      "idea": "(a,b,c,d)=(3,4,3t,4t), t≥2. This is the narrowest unequal comparison for a=3.",
      "why": "At k=6t−h with h fixed, two counts of order 3t²/4 cancel. Even the residual linear term vanishes at one specific offset.",
      "compute": "Let P(n)=floor(((n+3)²+3)/12) for n≥0 and zero otherwise; this counts u+2v+3w=n by summing f. For k≤6t, E(4,3t;k)=P((k−3(k mod 2))/2)−P(k−3t−1), while E(3,4t;k)=f(k)−P₂(k−4t−1). The first formula follows by fixing the parity of the number of 3-parts in 2u+3v+4w=k; the four single numerator corrections sum to P(k−3t−1), and no double correction reaches the lower half.",
      "progress_signal": "For h=2u fixed, the larger increment is (u+1)t/2+O(1); for h=2u+1 it is ut/2+O(1). The smaller increment is exactly floor(h/3) plus 1 if h is even, once h≤2t. At h=1 the two P arguments coincide and both rectangle increments are exactly zero. At h=0 the margin instead equals floor(t/2)."
    },
    {
      "idea": "(a,b,c,d)=(3,s,3m,ms), m≥2, s≥4, allowing b and c to be exchanged. Since 3 divides bc, this covers every unequal a=3 comparison.",
      "why": "Formula (23) lets one compare first differences one unit at a time, including where all leading growth cancels. Set r=3m and d=ms. For width 3, (23) reads G(3,D)=G(1,3D)+q²G(1,D−2)G(1,2D−2)+q⁶G(3,D−4). Iterate m times. Besides the tail q^(6m)G(3,d−4m), the required lower-half increments are, for each 0≤g<m, one unit at k=6g and one unit throughout [6g+2,d+2g].",
      "compute": "In (23) for G(r,s), the partition (3^m) supplies the identical tail. For each g, (3^g,1^(r−3g)) supplies the unit at 6g. For 1≤j≤m−g, take (3^g,2^j,1^(r−3g−2j)). Its summand starts at L=6g+2j and is q^L times G(1,A)G(1,B)G(1,C), where A=g(s−4), B=(g+j)s−4g−2j and C=(r−2g−j)s−4g−2j. Since C≥B≥2, multiplying by 1−q shows directly that its increment is at least one on [L,L+B]. These intervals start two ranks apart and their last endpoint is d+2g, so they cover the entire required interval without a gap.",
      "progress_signal": "Distinct g use distinct partitions, so overlapping demands are covered with their full multiplicity. All unused summands have nonnegative lower-half increments by centered Gaussian unimodality. Thus S(k)≥0 at every rank for every m,s, not just asymptotically."
    }
  ]
}
