{
  "action": "extremes",
  "reason": "Two planes sharing a line give a new test that needs only nine small computations per base matroid. Along large-multiplicity rays, two mixed terms can compete; testing either plane alone misses that competition.",
  "hypothesis": {
    "idea": "Start with the graphic matroid of the wheel on hub 0 and rim 1,...,r, plus chord 13, for r=9,10,11. Let F and Q be the flats induced by {0,1,2,3} and {0,2,3,4}. Add m generic points on F and n on Q. The chord breaks the symmetry exchanging the planes while preserving their common triangle line.",
    "why": "Before a flag contains a whole plane, it can mark at most two of that plane's new points. A flat containing one plane and even one new point of the other contains both. Thus a flag marking two points of each type would have to contain all four before either plane saturates, but those four generically span F∪Q. Consequently the binomial-basis coefficient C22 vanishes, and on (m,n)=(ak,bk) the cubic term is k³ab(aC21+bC12)/2. A nonreal root of this mixture would persist at sufficiently large finite k.",
    "compute": "Recover the exact gamma polynomial G(m,n) by binomial differences on {0,1,2}². Test aC21+bC12 over positive ratios a:b using the univariate discriminant and exact Sturm counts. If a mixture fails, choose an integer ray and double k until the actual G fails. If the leading terms are proportional or all mixtures pass, test the full bivariate polynomial at finite multiplicities using discriminant cells rather than treating the limit as an exclusion. For any failing integer pair, independently compute H* by signed reversed characteristic-kernel inversion and give its exact Sturm certificate."
  }
}
