{
  "action": "deepen",
  "reason": "The A6 midpoint test rules out one high-power binomial factor in the family tested. Two compatible flips give two independently adjustable weights, so we can search arbitrarily large, unequal powers without expanding them.",
  "hypothesis": {
    "idea": "In the A8 seed T=(02,24,04,46,68,48,08,(8,10)), test M=p28^r p47^s N. Ptolemy gives p04 p28=p02 p48+p08 p24 and p68 p47=p46+p48. The diagonals 28 and 47 are nested, so M is a cluster monomial whenever the factors of N are mutually compatible and compatible with both.",
    "why": "The two exchange binomials both involve p48. If distinct contributions to a slice peak at different exponents, two weights may expose a dip that neither weight exposes alone. A strict dip in the limiting calculation guarantees a finite witness; the limit itself is not the certificate.",
    "compute": "Set d=exp(p02 p48/(p08 p24)) and h=exp(p46/p48). Start with compatible squarefree N of degree at most four. For each j, group its exact coefficients by cosets of Z e_j+Z d+Z h and form H_q(t,v)=sum_{u,w} [x^(beta+q e_j+u d+w h)]N t^u v^w, retaining missing q as zeros. Search positive rational t,v for H_q^2<H_(q-1)H_(q+1), testing j=48 first. At a hit, choose m/(r-m)=t and k/(s-k)=v and scale these integers together. After a common monomial shift, the exact finite slice replaces t^u v^w by binom(r,m-u)binom(s,k-w); normalized by binom(r,m)binom(s,k), these weights converge to t^u v^w. Scale until the exact inequality fails, then report T, M, the fixed exponents and the three integer coefficients, contrasting with the singleton slices in a cluster containing M."
  }
}
