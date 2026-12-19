{
  "action": "deepen",
  "reason": "Skip directly to n=8194. At n=8193, a deficit-four profile would have degree at most 8189. Its 8190th difference therefore vanishes on each window of 8191 weights. Since 8191 is prime, (−1)^k C(8190,k) ≡ 1 mod 8191, so the number of ones in each window is either 0 or 8191. The windows overlap, forcing the whole profile to be constant.",
  "hypothesis": {
    "idea": "Test n=8194 unrestricted by combining the 8191 endpoint ties with sparse power-of-two constraints that reach the center before any shell search.",
    "why": "A hit has degree at most 8190. Its 8191st differences modulo 8191 give F(i)=F(i+8191) for i=0,…,3; its 8192nd differences modulo 2 give F(i)=F(i+8192) for i=0,…,2. Together these force the first and last four bits to equal F(0), normalized to zero. Modulo 4 the same 8192nd differences then force F(4096+i)=0 for i=0,1,2; modulo 8 they force F(2048+i)=F(6144+i) at those shifts.",
    "compute": "Carry the three shifted 8192nd-difference equations modulo successive powers of two into the folded M₀,M₂ shell search. For modulus 2^b, generate only interior offsets with 13−v₂(k)<b, the exact valuation of C(8192,k). Preserve ties without expanding their orientations, and stream surviving shells into the odd-prime joins. For every full survivor, recover the oriented support and compute all four integer moments; only four exact zeros on a nonconstant support certify a hit."
  }
}
