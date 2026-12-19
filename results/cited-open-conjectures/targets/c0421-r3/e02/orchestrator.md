{
  "action": "deepen",
  "reason": "The tested families favor the conjecture, but they were selected by congruence conditions. An unrestricted sweep can test whether even the necessary incidence threshold for a counterexample is ever reached.",
  "hypothesis": {
    "idea": "For n=(p−1)/2 and H=Z^n+1, the total incidence count I=Σ_{r=0}^n deg gcd(H,Q_r) is strictly less than n for every odd prime p.",
    "why": "A counterexample needs at least one hit for each of the n nonresidues, hence I≥n. If I≥n occurs, counting distinct hits at that prime separates a genuine cover from repeated hits.",
    "compute": "For every odd prime p≤3000, scan every nonresidue c with s_0=s_1=1 and s_{r+1}=(2r+1)c^{r mod 2}s_r−r²s_{r−1} mod p. Since s_r=r!Q_r(c), count all zeros for I and retain the first zero index for each c. Report the maximum I/n and minimum survivor fraction, with their primes. Extend the unrestricted counterexample search through p≤100000, rejecting each prime as soon as one c survives. For any apparent cover, output p and the full c-to-index map, independently checking each assigned zero by the explicit Legendre coefficient formula."
  }
}
