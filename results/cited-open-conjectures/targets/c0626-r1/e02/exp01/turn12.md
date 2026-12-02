```python
from itertools import combinations_with_replacement
from math import comb

# Odd-exponent cases: allow the replacement terms to have arbitrary
# coordinates on the clean axes, as well as arbitrary displayed cyclic
# tags. No assumption that the displayed projection is the winning map.
#
# H = F_p^r x F_p x C_m. Keep p-1 copies of each of
# (e_i,0,1), (-e_i,1,1) on h=r-d clean axes. For any quotient taking
# them all to 1, its mod-p value on (0,1,0) is 2. Translate the fiber
# by (0,1/2,1). In its kernel the clean pairs are now +/- independent
# basis elements. The other k terms, after translation, are arbitrary.
# A projected zero sum modulo the h clean directions can be completed
# whenever its cardinality j makes EVERY clean target reachable at M-j.

def divisible_possible(p, length, D, allowed):
    # For any sequence over F_p^d, its indexed zero-sum enumerator
    # f(X) is divisible mod p by (1+X)^(length-D+1). Indeed, expand
    # each group-ring factor as (1+X)+X*([g]-1); products of D
    # augmentation elements vanish since (Y_i-1)^p=0.
    # Check exactly whether an enumerator supported on allowed lengths
    # can meet this condition with constant coefficient 1.
    e = length-D+1
    if e <= 0:
        return True
    basis = {}
    def reduce(v):
        for i in sorted(basis):
            if v[i]:
                t = v[i]
                v = [(x-t*y)%p for x,y in zip(v,basis[i])]
        return v
    for j in allowed:
        v = reduce([comb(j,i)*(-1 if (j-i)%2 else 1)%p if i<=j else 0
                    for i in range(e)])
        if any(v):
            i = next(i for i,x in enumerate(v) if x)
            inv = pow(v[i],-1,p)
            basis[i] = [x*inv%p for x in v]
    return not any(reduce([1]+[0]*(e-1)))

for p in (3,5):
    r,m = 2*p+1,2*p-1
    M,L = p*m,2*p*m-1
    for d in range(1,p+2):
        h = r-d
        D = d*(p-1)+1
        k = 2*D-1
        B = 2*h*(p-1)
        assert B+k == L

        # Exact intersections of clean-axis length sumsets; no bound
        # on lift costs or assumption about the replacement coordinates.
        common = (1<<(B+1))-1
        for profile in combinations_with_replacement(range(p),h):
            reach = 1
            for delta in profile:
                nxt = 0
                for a in range(p):
                    b = (a-delta)%p
                    nxt |= reach<<(a+b)
                reach = nxt
            common &= reach
        good = {j for j in range(1,k+1) if 0<=M-j<=B and (common>>(M-j))&1}
        goodmask = sum(1<<j for j in good)

        # If a j-term projected zero sum exists, factor it into minimal
        # zero sums, then greedily factor further disjoint minimal zero
        # sums until the remainder is zero-free. Every atom has length
        # at most D, and at most D-1 terms remain. The original j is
        # a subset sum of the resulting atom lengths. Enumerate these
        # integer partitions, forbidding every directly completable union.
        possible = 0
        packs = 0
        def visit(lo,used,sums):
            global possible,packs
            if used>=k-D+1:
                possible |= sums
                packs += 1
            for a in range(lo,min(D,k-used)+1):
                nxt = sums | (sums<<a)
                if not nxt&goodmask:
                    visit(a,used+a,nxt)
        visit(1,0,1)
        allowed = [j for j in range(1,k+1) if (possible>>j)&1]
        # The same support restriction holds on every subsequence of the
        # k replacements, so test all lengths where divisibility is nontrivial.
        cert = next((t for t in range(D,k+1)
                     if not divisible_possible(p,t,D,[j for j in allowed if j<=t])),None)
        print("p,d,h",p,d,h,"replacement terms",k,"universally usable j",sorted(good),
              "avoiding atom partitions",packs,"surviving odd j",[j for j in allowed if j%2],
              "first inconsistent enumerator length",cert,flush=True)
        if cert is not None:
            # At L-1, use p-1 copies of both signs of EVERY basis vector.
            # A zero sum must use equal counts at each opposite pair,
            # hence its length is even, whereas M is odd.
            poly = [1]
            for _ in range(r):
                nxt = [0]*(len(poly)+2*(p-1))
                for i,v in enumerate(poly):
                    for a in range(p):
                        nxt[i+2*a] += v*comb(p-1,a)**2
                poly = nxt
            assert len(poly)-1==L-1 and poly[M]==0
            print("sharp fiber-only maximum",L-1,"indexed N_M",poly[M],
                  "; no strict T can retain L terms including these clean pairs",flush=True)
        else:
            print("inconclusive for this many punctures; no candidate inferred",flush=True)
```
