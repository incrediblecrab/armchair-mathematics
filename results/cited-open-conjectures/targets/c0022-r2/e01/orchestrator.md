{
  "action": "swarm",
  "reason": "Diameter 5 is the first possible failure: for d ≤ 4 every eligible distance is already an endpoint. A parallel search can test small realized graphs exactly while probing infinite families for failures beyond catalogued diameters.",
  "hypothesis": {
    "idea": "Search for a realized intersection array where 1−u_i grows fast enough after an interior distance that both endpoint scores are strictly smaller.",
    "why": "The score is proportional to i²/(1−u_i). At d=5 there is only one possible witness, i=3, so this gives a simple exhaustive test over known diameter-5 arrays before moving to larger diameters.",
    "compute": "Split the search across catalogued realized arrays, bipartite and antipodal families, and classical-parameter families. For each array, isolate the second-largest eigenvalue θ of the intersection matrix and compute its cosine sequence by the three-term recurrence. For each floor(d/2)<i≤d−2, test i²(1−u_e)−e²(1−u_i)>0 for both e=d−1 and e=d. Certify both signs at the same algebraic root and identify the graph realizing the array; a merely feasible array does not count."
  }
}
