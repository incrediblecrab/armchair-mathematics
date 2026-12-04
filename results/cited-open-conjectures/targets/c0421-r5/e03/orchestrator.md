{
  "action": "deepen",
  "reason": "The global incidence count does not show where hits concentrate. Splitting the nonresidues by multiplicative order gives a sharper test: a deficit in just one class rules out a counterexample, even if the total incidence reaches (p−1)/2.",
  "hypothesis": {
    "idea": "For every odd prime p, at least one of the order classes d=p+1 or d=(p+1)/2, omitting d≤2, has fewer full-range incidences than candidates.",
    "why": "For t of order d>2 dividing p+1 in F_{p²}, set x=(1+t)/(1−t). Then x^p=−x, so c=x² is a nonresidue. The pair {t,t⁻¹} gives exactly one c, and every nonresidue arises from exactly one such pair. Thus class d has φ(d)/2 candidates. When p+1=2q with q an odd prime, the two proposed classes exhaust all candidates; for general p the hypothesis is a genuinely stronger test.",
    "compute": "Test every odd prime through 16384, retaining separate results for the previously unscanned range p>8192. Enumerate inverse pairs in each proposed class and use A_r=r!Q_r(c) through m=(p−1)/2. Count both zero incidences and distinct candidates hit. If neither class has an incidence deficit, check actual coverage: a repeated hit can still leave a survivor. If both classes are covered, test every remaining class. Report a counterexample only with p and a vanishing row r for every nonresidue c; otherwise record the tightest class deficits and exact survivor certificates."
  }
}
