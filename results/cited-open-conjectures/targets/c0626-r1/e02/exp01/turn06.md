```python
from itertools import combinations_with_replacement as multisets, product
from collections import Counter
from math import comb, factorial, gcd, lcm, prod

# In H=C_n^r x C_M start with L-1 terms in one fiber. For 1<=i<r
# take n-1 copies each of (e_i,1) and (c_i*e_0-e_i,1), allowing
# every slope independently. The last 2n-2 terms are (v_j*e_0,1),
# with completely arbitrary v_j. Test every one-term extension anywhere
# in H and every quotient that could retain the whole extended sequence.
for n in (3,4,5):
    r,m = 2*n+1,2*n-1
    M,L = n*m,2*n*m-1
    R,b = r-1,2*n-2
    P = 2*R*(n-1)
    assert P+b == L-1
    pivots = {}
    for V in multisets(range(n),b):
        W = [{0}]+[set() for _ in range(b)]
        for v in V:
            for j in range(b,0,-1):
                W[j].update((a+v)%n for a in W[j-1])
        pivots[V] = W
    cores = []
    for C in multisets(range(n),R):
        # To sum to zero off the pivot, both selections at each pair
        # site must be equal. Track their number and their pivot sum.
        reach = {(0,0)}
        for c in C:
            reach = {(t+k,(s+c*k)%n) for t,s in reach for k in range(n)}
        forbidden = {w:{(-s)%n for t,s in reach if 2*t+w==M}
                     for w in range(M%2,b+1,2)}
        for V,W in pivots.items():
            if all(W[w].isdisjoint(S) for w,S in forbidden.items()):
                cores.append((C,V))
    nc = comb(R+n-1,n-1)*len(pivots)
    print("n",n,"tested slope/pivot multisets",nc,"strict cores",len(cores),
          "by slope multiset",dict(Counter(C for C,V in cores)),flush=True)

    # For equal slopes, all target differences off the pivot can be
    # compressed by row permutations. For a profile d, at a fixed pair
    # length k, tabulate all possible totals of second terms modulo n.
    # This can be reused across every pivot multiset and equal slope.
    # Nonconstant slopes, if any survive, are explicitly reported.
    totals = Counter()
    best_example = None
    profiles = []
    for d in multisets(range(n),R):
        sd = sum(d)
        base = sum(min(a,n-a) for a in d)
        f0 = sum(2*a>n for a in d)%2
        flip = min((abs(n-2*a) for a in d if a),default=P+1)
        Y = [set() for _ in range(P+1)]
        for parity in (0,1):
            cost = base + (flip if parity!=f0 else 0)
            for k in range(cost,P-cost+1,2):
                v = k-sd+n*parity
                assert v%2==0
                Y[k].add((v//2)%n)
        ways = factorial(R)//prod(factorial(k) for k in Counter(d).values())
        profiles.append((d,sd,ways,Y))

    for C,V in cores:
        if len(set(C))!=1:
            totals["nonconstant cores not extension-tested"] += 1
            continue
        c,W = C[0],pivots[V]
        # All quotients retaining the core: their mod-m component is
        # identity on the cyclic coordinate. Their mod-n component is
        # A*x_0+(1-beta)*sum(x_i, i>0)+beta*z.
        maps = [(A,beta) for A,beta in product(range(n),repeat=2)
                if (c*A+2*beta-2)%n==0
                and all((A*v+beta-1)%n==0 for v in V)]
        holes = full = hits = 0
        for d,sd,ways,Y in profiles:
            attained = [set() for _ in range(M)]
            for k,B in enumerate(Y):
                if not B:
                    continue
                for w,Z in enumerate(W):
                    S = attained[(k+w)%M]
                    if len(S)!=n:
                        S.update((c*y+z)%n for y in B for z in Z)
            for t,S in enumerate(attained):
                for x0 in set(range(n))-S:
                    # Append the negative of this missing subset sum.
                    holes += ways
                    order = lcm(M//gcd(M,t),n//gcd(n,x0),
                                *(n//gcd(n,v) for v in d))
                    full += ways*int(order==M)
                    fits = t%m==m-1 and any(
                        (A*x0+(1-beta)*sd+beta*t+1)%n==0 for A,beta in maps)
                    hits += ways*int(fits)
                    priority = (fits,order==M,t%m==m-1)
                    if best_example is None or priority>best_example[0]:
                        best_example = priority,(c,V,x0,d,t,order)
        totals["cores with strict extension"] += int(holes>0)
        totals["strict (core,append) pairs"] += holes
        totals["pairs with order-M append"] += full
        totals["pairs retaining all L in some fiber"] += hits
    print("extension totals, cores modulo permutations, appends indexed by H:",
          dict(totals),flush=True)
    if best_example:
        priority,(c,V,x0,d,t,order) = best_example
        # Independent indexed subset coefficient, without minimum-cost
        # lifting or row-profile compression.
        def indexed(target0,ds,res):
            F = Counter({(0,0):1})
            for a in ds:
                N = Counter()
                for y in range(n):
                    x = (a+y)%n
                    B = comb(n-1,x)*comb(n-1,y)
                    for (k,z),v in F.items():
                        N[(k+x+y)%M,(z+c*y)%n] += v*B
                F = N
            for v in V:
                N = F.copy()
                for (k,z),cnt in F.items():
                    N[(k+1)%M,(z+v)%n] += cnt
                F = N
            return F[res,target0]
        corezero = indexed(0,(0,)*R,0)-1
        through_append = indexed(x0,d,t)
        assert corezero==through_append==0
        print("example c,V",c,V,"append (pivot,other coordinates,cyclic)",
              ((-x0)%n,tuple((-v)%n for v in d),(-t)%M),"order",order,
              "indexed nonempty H-zero count",corezero+through_append,
              "exact maximum fiber",L if priority[0] else L-1,flush=True)
```
