{
  "action": "team",
  "reason": "At k=1 the scalar product is the Hall scalar product, so P_mu=s_mu and the normalized integral factor is a product of q-integers. Start at k=2 and test three regimes: small size, large size with few rows, and large k.",
  "hypothesis": {
    "idea": "Search off-diagonal Schur coefficients for a negative term, without assuming that either the partition or k must be small.",
    "why": "The diagonal Schur coefficient is the positive normalized cell product by unitriangularity. A negative term must therefore occur at lambda strictly below mu in dominance order. For large k, its q-degree may grow with k, so a fixed low-degree search can miss it.",
    "compute": "1. For n<=10 and k=2,3,4,5, form the Schur Gram matrix from (2.1) using symmetric-group characters. Orthogonalize in increasing dominance-compatible order and multiply each row by the normalized cell product. 2. Search larger three-row shapes in three variables using the Macdonald difference operator; extract Schur coefficients by multiplying by the Vandermonde. This restriction preserves every coefficient indexed by a partition of length at most three. 3. For small mixed shapes compute A(q,t)=[s_lambda]J_mu=sum a_ij q^i t^j exactly. Test large k near and between the breakpoints d=i+kj using the exact coefficient sum over i+kj<=d of a_ij binom(d-i-kj+n-1,n-1). Return any negative hit as (mu,lambda,k,d,value) for independent verification."
  }
}
