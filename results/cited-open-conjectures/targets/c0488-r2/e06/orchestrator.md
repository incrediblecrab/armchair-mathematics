{
  "action": "team",
  "reason": "The excess tests at r=10 and 11 share the same small residual obstructions. A hyperplane link turns one quadratic branch into the other, so the two cases are worth testing together.",
  "hypothesis": {
    "idea": "Test (d,m)=(3,4) at (r,|Z|)=(10,40) and (11,38), splitting into three branches: a quadric through Z, a quadric through its (3,3,3,3)-residual Y, or neither.",
    "why": "In the stated order, Y has length 41 or 43 and H_Y(4)≤35 or 36. If Y lies on a quadric, a (2,3,3,3)-link gives (length,H(2))=(13,≤8) or (11,≤7). If Z lies on a quadric, the same link gives (length,H(3))=(14,≤12) or (16,≤13). When this latter residual lies in a hyperplane, linking there by three cubics gives exactly the first pair of obstructions again.",
    "compute": "Team 1: prove or refute the length-13 and length-11 quadratic Hilbert bounds for schemes in a finite cubic base, allowing nonreduced residuals. Team 2: handle the nondegenerate length-14 and length-16 residuals; three regular quadrics would give a (2,2,2,3)-residual of length 10 with H(1)≤3 or length 8 with H(1)≤2, both impossible by the plane and line cubic caps. Focus on quadratic kernels of height at most two. Team 3: when neither Z nor Y lies on a quadric, enumerate linked h-vectors against (1,4,10,16,19,16,10,4,1) and test the surviving multiplication ranks. A surviving profile is not a counterexample: require distinct points, exact cubic evaluation rank, and a finite-base certificate."
  }
}
