{
  "action": "deepen",
  "reason": "The mixed-cap and page exclusions rely on a flag encountering at most one defect that needs a correction. Two-sided lattice path matroids allow several defects along one flag while retaining an exact computation with only a few block sizes.",
  "hypothesis": {
    "idea": "Test matroids on five ordered blocks with both lower and upper quotas on prefixes. For a concrete rank-12 starting family, let F_i be the union of the first i blocks. Take as bases the 12-sets B satisfying (1,3,6,9)_i ≤ |B∩F_i| ≤ (3,6,8,11)_i for i=1,…,4. Start with block sizes (3,5,5,5,3) and enlarge them independently.",
    "why": "The upper quotas constrain nested prefixes; the lower quotas constrain nested suffixes. Neither chain of constraints makes the other redundant. Unequal block growth can separate root scales, so examining only the leading polynomial at fixed gamma variable could miss a nonreal pair.",
    "compute": "Represent slot j by its interval of allowed block indices: from the first i with upper quota ≥ j to the first i with lower quota ≥ j, appending quota 12 at i=5. Compute ranks by matching, group flats by block counts, and count flags with binomial multiplicities. Test individual and joint enlargements n_i=n_i^0+a_i m^{w_i}. For the resulting G_m(t), inspect every upper Newton edge by rescaling t=m^s z so the terms on that edge tie; prioritize edges with a nonreal zero or a repeated negative zero. For any lead, specialize to an explicit integer m, recompute H* by the defining incidence inverse, and give the exact polynomial and square-free Sturm count. An edge degeneracy alone is not a counterexample."
  }
}
