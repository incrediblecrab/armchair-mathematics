{
  "action": "synth",
  "reason": "A doubling identity can turn the verified odd seeds of lengths 7, 9 and 11 into all-field certificates at half-lengths 14, 18 and 22. It also identifies a precise limitation of that construction, making (q,n)=(7,16) a better target for an unrestricted counterexample search.",
  "hypothesis": {
    "idea": "For an odd-length monomial seed z of length m, choose nonzero a_i with a_i a_(i+1)=s z_i cyclically. Then (a_1,-a_1,...,a_m,-a_m) is a monomial seed of length 2m.",
    "why": "Take a_1=1 and s=(product of even-indexed z_i)/(product of odd-indexed z_i); the recurrence closes because m is odd. In the basis (X,1),(0,1), the pair T(a_i)T(-a_i) becomes [[X²,-a_i],[-a_i,0]]. Its cyclic product therefore has matching weights a_i a_(i+1)=s z_i and trace X^(2m). For even m in odd characteristic, the recurrence would require equal alternating products, whereas the seed's zero constant trace requires opposite products. This rules out the construction, not a circuit.",
    "compute": "Verify the even-half boundary sign z_(2m)=-1/(w_(2m)w_1) and replay the doubled seeds using (1). Then test (q,k)=(7,28), target length 32: enumerate D(0)=1 of degree 7 and a≠0, factor (D(D+aY^8)-1)/Y, and try every monic degree-7 divisor as B/X, retaining multiplicities. Set C/X to the quotient and peel. One legal word settles this pair positively; only an exhaustive zero count certifies a counterexample."
  }
}
