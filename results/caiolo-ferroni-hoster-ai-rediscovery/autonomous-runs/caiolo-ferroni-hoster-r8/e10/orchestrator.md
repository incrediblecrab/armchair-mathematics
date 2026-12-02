{
  "action": "deepen",
  "reason": "The evidence favors the conjecture. The latest 324 shared-mark cases stayed well away from a collision, but masking a hyperplane narrowed a root gap in some rank-14 quadrics at q=3,5. Deleting one point tests a perturbation the mask grid did not cover.",
  "hypothesis": {
    "idea": "In a gap-narrowing masked quadric, deleting a retained point may move two negative roots off the real axis. Test one point from every orbit of the subgroup preserving the form, marked hyperplane, and mask; points inside and outside the hyperplane need not have the same effect.",
    "why": "The flat test after deletion is exact and local. If N(U) counts retained points in an ambient subspace U, then deleting p gives N'(U)=N(U)−1_{p∈U}. The remaining points span U exactly when every hyperplane W of U satisfies N'(W)<N'(U). Thus the computation can reuse the quadric counts without assuming the old flat orbits survive deletion.",
    "compute": "At q=3,5, select the rank-14 masks that narrowed the minimum adjacent root-magnitude ratio relative to the unmasked quadric. For each deletion representative p, refine ambient subspace orbits by the stabilizer of p. Compute interval multiplicities before filtering to spanning subspaces, then apply BH*=R on the surviving flats. Check the pointed recurrence against direct flat enumeration at rank 6, q=3. For any hit, report the form, hyperplane, mask, coordinates of p, exact H*, and a Sturm count on (−∞,0) strictly below the degree of the square-free part after removing factors of x. A smaller gap alone is not a hit."
  }
}
