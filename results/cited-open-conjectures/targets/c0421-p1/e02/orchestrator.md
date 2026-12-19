{
  "action": "deepen",
  "reason": "The evidence favors the conjecture. Before extending the prime scan, test whether most primes fail a simpler necessary condition for a counterexample: do all rows together even have enough nonresidue roots, counted with repetition?",
  "hypothesis": {
    "idea": "With m=(p−1)/2, test whether T(p)=Σ_{r=0}^m deg gcd(C^m+1,Q_r(C)) is always less than m.",
    "why": "Each gcd degree counts the distinct nonresidues hit by one row. Thus m−T(p) is a rigorous lower bound on the number of survivors, without estimating overlaps. A prime with T(p)≥m refutes only this stronger hypothesis; it is not itself a counterexample.",
    "compute": "For every odd prime p≤5000, use the stated recurrence at each nonresidue c to count its vanishing rows k(c). Record T=Σ_c k(c) and the deficit from coverage, m−T+Σ_c max(k(c)−1,0). Rank primes by T/m and identify which rows drive the largest values. If an arithmetic pattern recurs among the outliers, target primes p>100000 with that pattern; certify a cover only by recording a vanishing row for every nonresidue."
  }
}
