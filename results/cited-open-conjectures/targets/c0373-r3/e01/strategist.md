[
  {
    "idea": "A modest row, n ≤ 60, first fails at iterate 5–12, beyond the paper's fourth-iterate check.",
    "why": "Four positive iterates do not settle the fifth. But a whole row can often be ruled out permanently: if a nonnegative iterate satisfies a_k² ≥ 3a_{k-1}a_{k+1} everywhere, L preserves that condition.",
    "compute": "Build all rows through n=60 by the Young-lattice recurrence: start with f(empty)=1, sum f over removable-corner predecessors, and accumulate f(λ)² by first-row length λ₁. By RSK these are exactly P_{n,k}. Iterate L with zero boundary values until a negative entry, the factor-3 condition, or depth 12.",
    "progress_signal": "For a failure, report (n,k,r) and the three exact entries of L^(r-1) giving the negative difference. For each row reaching the factor-3 condition, record the depth: this proves infinite log-concavity for that n, not merely positivity through depth 12."
  },
  {
    "idea": "A shallow failure, at order 2–4, occurs on a shoulder of the LIS peak for 61 ≤ n ≤ 144.",
    "why": "Near 2√n the distribution spreads over more integer bins as n grows. The relevant weakness is not just flatness but uneven curvature: writing c_k=L(a)_k/a_k², the second iterate is negative exactly when c_k² < (1-c_k)²c_{k-1}c_{k+1}.",
    "compute": "Test k from floor(2√n)-8 through floor(2√n)+4, retaining four extra coefficients on each side so every iterate has its true neighbors. Gessel's determinants through size 32 suffice. Compute their leading principal minors together modulo x^289 over primes greater than 320. Multiply the x^(2n) coefficients by (n!)² before CRT reconstruction; a prime product exceeding 144! uniquely recovers every cumulative count. Difference adjacent counts, then apply L over the integers.",
    "progress_signal": "A curvature dip identifies a candidate, but only a negative integer L^r(P_n)_k is a witness. If none occurs, the entire specified shoulder is excluded through order four without relying on a limiting density."
  },
  {
    "idea": "Finite-n corrections in the far right tail produce a failure at k=n-d for some 4 ≤ d ≤ 12, n ≥ 32, and 1 ≤ r ≤ 4.",
    "why": "For fixed d, P_{n,n-d} has leading term n^(2d)/d!, so its central-square to neighbor-product ratio tends to (d+1)/d. The subtraction in L remains significant even far from the peak. Unlike a bulk search, this family admits an exact polynomial test in n.",
    "compute": "For every needed deficit e ≤ 16, sum the squared hook-length dimensions of (n-e,μ) over μ partitioning e. Since n ≥ 32 ≥ 2e, all these shapes are valid and each dimension is a polynomial in n of degree e. Thus Q(n)=L^r(P_n)_{n-d} has degree at most D=2^(r+1)d. Compute Q at D+1 consecutive integers starting at 32 and form its exact forward-difference table.",
    "progress_signal": "If Q(N)<0, report N, k=N-d, r, and the exact difference. If all forward differences at N, including Q(N), are nonnegative, Newton's formula excludes every integer n ≥ N. Otherwise advance the table, checking each value up to N=4096; a finite cutoff alone excludes only the checked range."
  }
]
