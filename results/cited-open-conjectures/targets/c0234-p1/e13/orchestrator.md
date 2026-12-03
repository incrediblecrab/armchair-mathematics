{
  "action": "synth",
  "reason": "No counterexample has been found; the exact certificates favor the conjecture. The verified n=11 seeds give a shorter route to n=22 than a new rational peel, leaving n=23 as the next independent test.",
  "hypothesis": {
    "idea": "Double the n=11 transfer seeds uniformly across fields, then test the odd repeated-root construction at n=23 (k=41,42).",
    "why": "For cyclic seed weights z_i, set s=∏z_i, a_0=∏_{i odd}z_i, and a_i=s z_i/a_{i−1}. Since 11 is odd, a_11=a_0. Pair the weights as (a_i,−a_i). Eliminating every other term of the transfer recurrence gives variable X² and weights a_{i−1}a_i=s z_i. Scaling all seed weights preserves vanishing of each lower trace coefficient, so the doubled trace is X²². The product of even weights is minus the product of odd weights, as required for the even wrap.",
    "compute": "Recover the doubled words and replay (1) at k=40. For n=23 set A=(1−Y)¹¹ and P=bY¹¹−(b+1)c. For b=−3,1,2,3 solve 1+YcP≡0 mod A with c(1)=1 and deg c<11; the derivative at Y=c=1 is −(b+2), so each rational lift is unique. Peel (A,P), replay successful words at k=42, and compute their common bad primes. A failed peel is not a counterexample: only an exhaustive zero count of legal length-46 closures at a specified field would exclude that length."
  }
}
