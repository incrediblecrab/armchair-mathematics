{
  "action": "deepen",
  "reason": "Buryak’s Gaussian n-point formula offers a coefficientwise test that does not rely on sampled evaluations. If the denominator bound below holds, it rules out excess at every genus and proves equality at (55,11) and (50,5) using the existing lower witnesses. Only a shortfall could then falsify the conjecture.",
  "hypothesis": {
    "idea": "For every prime p≥5, the genus-g part of Buryak’s formula has coefficient denominators of p-exponent at most floor(2g/(p−1)).",
    "why": "The term of degree 2r+1 in ζ(z)=2sinh(z/2) has denominator 2^(2r)(2r+1)!. Legendre’s formula gives ν_p((2r+1)!)≤2r/(p−1). The order-k term of exp(S³/24), with S=Σxᵢ, costs only ν_p(k!). With weights wt(aᵢ)=1 and wt(xᵢ)=2, Gaussian moments preserve weight, so genus g selects k+Σr=g. These factorials therefore fit within the predicted exponent.",
    "compute": "Verify the exact prefactors and polynomiality in Buryak’s theorem. For R=Σr, multiply the homogeneous piece of P_n by p^floor(2R/(p−1)) and clear its determinant denominators before taking Gaussian moments. Their product is primitive, so Gauss’s lemma should give a polynomial over the p-local integers after cancellation. Gaussian even moments multiply by integer double factorials; apply the same primitivity argument to the final division by S. Check the one- and two-point conventions separately, then apply the bound to the two witnessed pairs."
  }
}
