{
  "action": "deepen",
  "reason": "No counterexample has emerged, and the reported exclusions through 8200 favor the conjecture without proving it. At n=8201, combining the stride and parity constraints leaves only four normalized tail seeds for an unrestricted search.",
  "hypothesis": {
    "idea": "Test every profile at n=8201 extending the aligned tail 0000abc0000, where a+b+c is even. No reflection assumption is needed.",
    "why": "Let D_i=F(i)−F(8191+i) for 0≤i≤10. Modulo 8191, the four order-8198 windows force the seventh differences of D to vanish exactly, since their magnitudes are at most 128. Thus D interpolates to degree at most six. Reducing those differences modulo 7 gives D_h=D_{h+7} for h=0,…,3. The 2·4099 stride gives F(h)=F(4099+h)=F(8198+h), so D_h=D_{h+7} implies 2F(h)=F(8191+h)+F(h+7). Booleanity forces both terms to equal F(h). Hence D has eight roots and is identically zero. The 9·911 stride masks are palindromes, so F(h)=F(8199+h)=F(h+8)=F(h+1) for h=0,1,2. Complement to set these first four bits to zero. Finally, modulo 2 the order-8198 window at zero reduces on the aligned tails to the seventh difference of F at zero, giving a+b+c even.",
    "compute": "Run the odd-n oriented prime-prefix join on the four seeds abc=000,011,101,110. Enforce F(4099+h)=0 for h=0,…,3 and retain all three 911-stride palindrome constraints. For each nonconstant completion, compute the four exact order-8198 differences at shifts 0,…,3. Output its support and all four integers if they vanish; if none survive, report exclusion at 8201 only."
  }
}
