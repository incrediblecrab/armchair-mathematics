{
  "action": "swarm",
  "reason": "There is no candidate yet. The first round should test both ways the conjecture could fail: a different placement of the last-level vertices, or a different degree sequence with the same maximum degree. Also check whether a later theorem settles this exact conjecture.",
  "hypothesis": {
    "idea": "Redistributing leaves from a full branch to a sparse branch might lower the distance spectral radius even if it increases the sum of pairwise distances.",
    "why": "The Perron eigenvector weights vertex pairs unequally. The distinction is worth testing when the last level is partially filled and different root branches have substantially different sizes.",
    "compute": "Enumerate nonisomorphic trees through n=16, grouping by (n, actual maximum degree), and compare each with the specified breadth-first, left-filled tree C. Independently test larger trees by moving leaves or whole subtrees between dense and sparse branches, retaining n and maximum degree. Use numerical eigenvalues only for screening. For any apparent winner T, record both edge lists or explicit constructions and certify the strict gap using a rational t and positive rational vectors x,y with D(T)x < t x and D(C)y > t y coordinatewise. For symmetric families these inequalities can be checked on exact distance row-sum quotients."
  }
}
