```python
from itertools import combinations_with_replacement, product
from collections import Counter, defaultdict
from functools import lru_cache
from math import comb, factorial, prod

# Remove one term from the L-1 paired core, then append TWO arbitrary
# elements of H, with unrestricted short coordinates and cyclic tags.
# Negative appends X,Y are valid exactly when X,Y,X+Y are all holes in
# the core subset sumset. There are two deletion orbits: at the pivot
# or off it. The automorphism (x,z)->(z*e_0-x,z) exchanges both signs.
for n in (3,4,5):
    r, M = 2*n+1, n*(2*n-1)
    L, W = 2*M-1, 2*M
    for cut in (0,1):
        A = [n-1-int(i==cut) for i in range(r)]
        B = [n-1]*r
        dirty = int(cut!=0)
        h = r-1-dirty
        mask = (1<<(W*n))-1
        layer = (1<<W)-1
        residues = (1<<M)-1

        # For a fixed off-pivot target, track (length,pivot sum) as bits.
        # Site i contributes (a+b,b), constrained by a-b=target_i.
        def step(S,edges):
            R = 0
            for k,v in edges:
                off = k+v*W
                R |= ((S<<off)&mask) | (S>>(n*W-off))
            return R

        initial = step(1,[(a+b,a) for a in range(A[0]+1) for b in range(B[0]+1)])
        U = defaultdict(list)
        counts = Counter()
        for ds in product(range(n),repeat=dirty):
            for tail in combinations_with_replacement(range(n),h):
                S = initial
                for i,v in enumerate(ds+tail,1):
                    S = step(S,[(a+b,b) for b in range(B[i]+1)
                                if (a:=(v+b)%n)<=A[i]])
                hist = tuple(tail.count(v) for v in range(n))
                ways = factorial(h)//prod(factorial(k) for k in hist)
                for x0 in range(n):
                    R = (S>>(x0*W))&layer
                    missing = residues & ~(R | (R>>M))
                    while missing:
                        t = (missing&-missing).bit_length()-1
                        missing &= missing-1
                        key = (t,x0)+ds+(sum(tail)%n,)
                        U[key].append(hist)
                        counts[t] += ways

        # Compatible iff healthy coordinates can be permuted so A+B=C.
        # Fix A in sorted order; choose a symbol of B and consume its
        # required output from C. Memoization retains exact feasibility.
        @lru_cache(None)
        def compatible(a,b,c):
            if not any(a):
                return True
            i = next(i for i,k in enumerate(a) if k)
            aa = a[:i]+(a[i]-1,)+a[i+1:]
            for j,k in enumerate(b):
                v = (i+j)%n
                if k and c[v]:
                    bb = b[:j]+(k-1,)+b[j+1:]
                    cc = c[:v]+(c[v]-1,)+c[v+1:]
                    if compatible(aa,bb,cc):
                        return True
            return False

        def align(a,b,c):
            if not any(a):
                return (),()
            i = next(i for i,k in enumerate(a) if k)
            aa = a[:i]+(a[i]-1,)+a[i+1:]
            for j,k in enumerate(b):
                v = (i+j)%n
                if k and c[v]:
                    bb = b[:j]+(k-1,)+b[j+1:]
                    cc = c[:v]+(c[v]-1,)+c[v+1:]
                    if compatible(aa,bb,cc):
                        x,y = align(aa,bb,cc)
                        return (i,)+x,(j,)+y
            raise AssertionError

        keys = sorted(U)
        def find(gain):
            for ix,X in enumerate(keys):
                if int(X[0]==M-1)>gain or int(X[0]==M-1)+1<gain:
                    continue
                for Y in keys[ix:]:
                    if int(X[0]==M-1)+int(Y[0]==M-1)!=gain:
                        continue
                    Z = ((X[0]+Y[0])%M,)+tuple((a+b)%n for a,b in zip(X[1:],Y[1:]))
                    if Z not in U:
                        continue
                    for a,b,c in product(U[X],U[Y],U[Z]):
                        if compatible(a,b,c):
                            x,y = align(a,b,c)
                            return (X[1:-1]+x,X[0]),(Y[1:-1]+y,Y[0])

        print("n,cut",n,cut,"holes by cyclic tag",sorted(counts.items()),
              "hole orbits",sum(map(len,U.values())),flush=True)
        for gain in (2,1,0):
            pair = find(gain)
            if pair is None:
                continue
            # Verify with indexed binomial coefficients, independently of
            # hole bitsets and orbit matching. Include the empty subsequence.
            def coeff(x,t):
                dp = Counter()
                for a,b in product(range(A[0]+1),range(B[0]+1)):
                    dp[(a+b)%M,a%n] += comb(A[0],a)*comb(B[0],b)
                for i in range(1,r):
                    nxt = Counter()
                    for b in range(B[i]+1):
                        a = (x[i]+b)%n
                        if a>A[i]:
                            continue
                        mult = comb(A[i],a)*comb(B[i],b)
                        for (j,w),k in dp.items():
                            nxt[(j+a+b)%M,(w+b)%n] += mult*k
                    dp = nxt
                return dp[t,x[0]]
            (x,t),(y,v) = pair
            N = (coeff((0,)*r,0)+coeff(x,t)+coeff(y,v)
                 +coeff(tuple((a+b)%n for a,b in zip(x,y)),(t+v)%M)-1)
            assert N==0
            # All but ANY ONE of the paired site types determine the
            # displayed projection uniquely: use (0,1),(e_i,1), or recover
            # the one missing constraint from the opposite type and e_0.
            # Thus every other hom misses >=2(n-1)-1 core terms, more
            # than the two it can gain. Only tag-1 appends affect the max.
            appends = [(tuple(-a%n for a in x),(-t)%M) for x,t in pair]
            print("strict length",L,"max over all strict completions and all pi",
                  L-2+gain,"appends",appends,"indexed nonempty H-zero count",N,flush=True)
            if gain==2:
                print("COUNTEREXAMPLE: drop the cyclic coordinate; indexed N_M =",N)
            break
        else:
            print("no strict two-term completion anywhere in H",flush=True)
        compatible.cache_clear()
```
