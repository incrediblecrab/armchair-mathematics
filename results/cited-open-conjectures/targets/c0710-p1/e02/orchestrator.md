{
  "action": "deepen",
  "reason": "The searches at large steps mostly fixed the starting residue. An exhaustive search at moderate steps can test every primitive residue and translation for every length, so a negative result would exclude a whole range of steps.",
  "hypothesis": {
    "idea": "A primitive square residue other than 1 contains a short cluster of roots that beats the benchmark despite having lower long-run density.",
    "why": "For a fixed residue modulo q, shifting both endpoint roots forward by q preserves the number of hits but increases their squared span. Thus only starting roots in the first period need testing; periodicity also reduces the infinitely many hit counts to finitely many quadratic tests.",
    "compute": "Allocate up to 30 runs. Sweep q=1 through 8192 in disjoint batches. Group the integers u in [1,q] coprime to q by u² mod q. For each sorted group of size R, extend its root list by r[i+R]=r[i]+q. For every start i and k0=5,...,4+B, where B=lcm(R,2), put k=k0+tB and test whether D(t)=(r[i+k-1]²-r[i]²)/q-H(k) is negative for any integer t≥0. D is an exact quadratic: check the boundary and integers bracketing the vertex when convex, and handle linear or downward cases directly. For a negative value, set a=r[i]² and N=H(k); independently enumerate all square hits in both N-term progressions and report their indices and roots. If none wins, report the fully exhausted step range, not a proof of the conjecture."
  }
}
