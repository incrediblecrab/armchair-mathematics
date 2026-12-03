**The alternating-group search has no counterexample.** For \(8\le n\le16\) and \(H<A_n\) primitive on the \(n\) letters, the minimum of \(\delta(A_n\text{ on }A_n/H)\) is **\(13/45\)**, attained by \(\operatorname{AGL}_3(2)<A_8\). I do not have verified fractions for the exceptional or orthogonal actions, so this does not settle Question 2.24.

**Alternating groups.** Jordan’s prime-cycle theorem gives a shortcut that does not require a catalogue of embeddings. Suppose a cycle length \(k\) occurs just once in \(g\) and is coprime to every other cycle length. Some power of \(g\) is then a single \(k\)-cycle. If \(k\) is prime and \(k\le n-3\), Jordan’s theorem rules out \(g\) in every conjugate of \(H\). In this range the same test works for *all* \(2\le k\le n-3\): a single even-length cycle is odd, and the only odd composite length to check is 9. By the Jordan–Marggraff theorem, a primitive group containing a 9-cycle fixing at least three letters is at least 4-transitive. In degrees 12–16 the only proper 4-transitive possibility inside \(A_n\) is \(M_{12}\), which has no element of order 9.

Here is the reproducible finite sum for the resulting **lower bound**. It counts both halves of a split type only when the power test excludes both.

```gap
Lower := function(n)
  local p, z, s;
  s := 0;
  for p in Partitions(n) do
    if (n-Length(p)) mod 2 = 0 and ForAny(p, k ->
       2 <= k and k <= n-3 and Number(p, x -> x=k) = 1 and
       ForAll(p, x -> x=k or GcdInt(x,k)=1)) then
      z := Product(Collected(p), a -> a[1]^a[2] * Factorial(a[2]));
      s := s + 2/z;
    fi;
  od;
  return s;
end;
Minimum(List([8..16], Lower));  # 13/45
```

For **attainment**, use \(A_8\cong\mathrm{GL}_4(2)\): the affine subgroup is a nonzero-vector stabilizer under a choice of this isomorphism. A derangement has no eigenvalue 1. Its characteristic polynomial is either one of three irreducible quartics (centralizer order 15 each), or the square of the irreducible quadratic (two rational canonical forms, centralizer orders 12 and 180). Thus the exact proportion is \(3/15+1/12+1/180=13/45\). The missed \(A_8\)-classes are the two halves of \((5,3)\), size 1344 each, and \((5,1^3),(3,2^2,1),(3,1^5)\), sizes 1344, 1680, 112. Hence \(D=5824\) and **\(325D-89|A_8|=98{,}560>0\)**. The degree-seven control gives \(70+210+504=784\) as stated.

**\(^{2}E_6(2)\).** The useful sources are the *ATLAS of Finite Groups* for group and class identification, and the GAP Character Table Library for the **embedding-specific fusion**. For a stored fusion \(f\) into the simple ambient table \(T\), the exact proportion is \(\sum_{j\notin\operatorname{im}f}1/|C_T(j)|\): a coset is fixed exactly when the ambient class meets the stabilizer. This also explains why counting missed primes cannot answer the question. I do not know the three fusion images from memory.

**Odd orthogonal groups.** G. E. Wall’s *On the conjugacy classes in the unitary, symplectic and orthogonal groups* is the classical source for class data. One useful simplification is that **\(SO\)-classes suffice**: retain only those with trivial spinor norm, sum their full class sizes, and divide by \(|\Omega|\). Even if a retained class splits in \(\Omega\), its two pieces have identical fixed-line tests because an \(SO\)-conjugator preserves the quadratic form. On each of the two eigenspaces, use the restricted **quadratic form** to label rank one; rank at least two represents both types because even an anisotropic binary form is a scaled finite-field norm, surjective on nonzero values. This avoids both coset construction and resolving class splits, but I have no exact six proportions to report.
