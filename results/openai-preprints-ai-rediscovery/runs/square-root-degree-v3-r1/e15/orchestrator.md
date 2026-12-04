{
  "action": "deepen",
  "direction": "notP",
  "reason": "Search beyond disjoint subcube packings by allowing overlapping, signed corrections. A pair factor such as (x_i+x_j)/2 involves two inputs but costs only one degree. Several corrections can cancel on overlaps, so only their final sum needs to be Boolean.",
  "hypothesis": {
    "idea": "Start with a Boolean seed f₀ of degree at most an odd d. Search for f=f₀+2Σⱼ cⱼhⱼ, where cⱼ∈{−1,0,1} and each hⱼ is a product of at most d factors chosen from (1±x_i)/2 and (x_i±x_k)/2. Enforce f(x)∈{−1,1} pointwise, without requiring the corrections to be individually legal.",
    "why": "The degree bound holds before imposing any Boolean constraints. The target is exact: if singletonSum(f)+|average(f)|>√d, then g(x,z)=z f(zx) is balanced, still has degree at most d because d is odd, and attains that gain after orienting z. Iteration on disjoint blocks then refutes P.",
    "compute": "Begin at (n,d)=(15,7),(17,9),(21,11), seeded with majority on d inputs. Solve two integer linear objectives, singletonSum(f)±average(f). Add violated truth-table rows lazily; enlarge the correction dictionary with pair factors joining seed inputs to unused inputs. Check any strict hit by an exact Walsh transform and retain the signed product list as the Lean certificate. An infeasible dictionary excludes only that dictionary."
  }
}
