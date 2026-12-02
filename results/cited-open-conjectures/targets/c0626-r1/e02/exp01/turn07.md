```python
from itertools import product, combinations, combinations_with_replacement
from collections import Counter
from math import comb, gcd, prod
import numpy as np

# Complete the two-relation experiment: compute actual C_M fiber maxima,
# not just mod-m bounds. Include ALL filler counts giving length >= L.
for n in (3, 4, 5):
    m, M, S = 2*n-1, n*(2*n-1), 2*n+3
    F0, L = M-2*(n-1), 2*M-1
    units = [s for s in range(1,m) if gcd(s,m)==1]
    points = list(product(range(n),repeat=2))
    C = points[1:]
    if n==5:
        blocks = [[(j*x%n,j*y%n) for j in (1,-1,2,-2)]
                  for x,y in [(1,i) for i in range(n)]+[(0,1)]]
    else:
        blocks = [[v] for v in C]
    keep = [v for B in blocks for v in (B[:3] if n==5 else B)]
    A = np.array([[(i*x+j*y)%n for x,y in keep] for i,j in C],dtype=int)
    E = np.eye(len(C),dtype=int)
    R = A.copy()
    for j in range(len(keep)):
        i = next(i for i in range(j,len(C)) if gcd(int(R[i,j]),m)==1)
        R[[i,j]], E[[i,j]] = R[[j,i]], E[[j,i]]
        t = pow(int(R[j,j]),-1,m)
        R[j], E[j] = R[j]*t%m, E[j]*t%m
        col = R[:,j].copy()
        col[j] = 0
        R, E = (R-col[:,None]*R[j])%m, (E-col[:,None]*E[j])%m
    left = E[:len(keep)]
    assert np.array_equal(left@A%m,np.eye(len(keep),dtype=int))

    shift = {v:np.array([[((i-d*v[0])%n)*n+(j-d*v[1])%n for i,j in points]
                         for d in range(1,n)]) for v in points}
    p = 2 if n==4 else n
    global_best, witness = -1, None
    for e in ([0,1,2] if n==4 else [0,1]):
        best, profiles = {}, Counter()
        allowed = [[z for z in range(1,M-F0) if z%n==e*i%n] for i,j in C]
        for z in product(*allowed):
            y = left@z%m
            if tuple(A@y%m)!=z:
                continue
            # Nonzero relation prefiller sums are exactly z. Hence every
            # F in [F0,M-1-max(z)] works, and no larger F works.
            Fs = range(F0,M-max(z))
            if n==5:
                opts = [[tuple(x%m for x in (a-t,b-t,c+t,t)) for t in range(m)]
                        for a,b,c in y.reshape(-1,3).tolist()]
            else:
                opts = [[(int(h),)] for h in y]
            mins = [min(sum(x!=0 for x in H) for H in B) for B in opts]
            def aggregates(i,remaining,chosen):
                if i==len(blocks):
                    yield chosen
                    return
                for H in opts[i]:
                    cost = sum(x!=0 for x in H)
                    if cost+sum(mins[i+1:])<=remaining:
                        yield from aggregates(i+1,remaining-cost,chosen+(H,))
            for agg in aggregates(0,S,()):
                H = {v:h for B,J in zip(blocks,agg) for v,h in zip(B,J) if h}
                for extra in combinations_with_replacement(points,S-len(H)):
                    K = Counter(H.keys())
                    K.update(extra)
                    for F in Fs:
                        profiles[F] += 1
                    V = tuple(v for v,k in sorted(K.items()) for _ in range(k))
                    geom = None
                    for s in units:
                        # For each row type its mod-m aggregate is fixed.
                        # If k*s != H_v, one discrepancy is necessary and
                        # sufficient. With a fixed homomorphism, place it on
                        # an already missed site if possible. Identical-row
                        # sites are interchangeable in the optimization.
                        tags = []
                        for v,k in sorted(K.items()):
                            h = H.get(v,0) if v!=(0,0) else k*s
                            tags += [s]*(k-1)+[(h-(k-1)*s)%m]
                        upper = (n-1)*tags.count(s)
                        if all(upper+F*int(s==1)<=best.get((F,s),-1) for F in Fs):
                            continue
                        if geom is None:
                            i,j = next((i,j) for i,j in combinations(range(S),2)
                                       if gcd(V[i][0]*V[j][1]-V[i][1]*V[j][0],n)==1)
                            det = V[i][0]*V[j][1]-V[i][1]*V[j][0]
                            inv = pow(det,-1,n)
                            yn = [0]*S
                            yn[i],yn[j] = e*V[j][1]*inv%n,-e*V[i][1]*inv%n
                            words = {tuple((a*x+b*y)%n for x,y in V) for a,b in points}
                            assert len(words)==n*n
                            # Site i has n-primary order below n exactly
                            # when (n/p)e_i is a relation and (n/p)y_i=0.
                            full_n = [((n//p)*yn[i])%n!=0 or
                                      tuple((n//p)*int(i==j) for j in range(S)) not in words
                                      for i in range(S)]
                            geom = yn,full_n
                        yn,full_n = geom
                        good = [f and gcd(t,m)==1 and t==s for f,t in zip(full_n,tags)]
                        # Mod n write pi(x,z)=alpha.x+beta*z, V^T alpha=0.
                        # The site values delta_i have V^T delta=(beta*e,0).
                        # Starting from all ones, changing delta_i costs
                        # one site iff that site was eligible. DP is exact.
                        cnt = sum(good)
                        dp = np.full(n*n,1000,dtype=int)
                        dp[0] = 0
                        for v,g in zip(V,good):
                            dp = np.minimum(dp, dp[shift[v]].min(axis=0)+int(g))
                        X,Y = map(sum,zip(*V))
                        for beta in range(n):
                            loss = int(dp[((beta*e-X)%n)*n+(-Y)%n])
                            short = (n-1)*(cnt-loss)
                            for F in Fs:
                                val = short+F*int(s==1 and beta==1)
                                best[F,s] = max(best.get((F,s),-1),val)
                                if val>global_best:
                                    global_best = val
                                    witness = (e,V,tuple(yn),tuple(tags),F,s,beta)
        print("n,e",n,e,"F: (strict aggregate/row profiles, exact C_M maxima by unit tag)")
        for F in sorted(profiles):
            print(F,profiles[F],{s:best[F,s] for s in units},flush=True)

    e,V,yn,tags,F,s,beta = witness
    crt = lambda x,y: next(j for j in range(x,M,n) if j%m==y)
    cyclic = tuple(crt(x,y) for x,y in zip(yn,tags))
    indexed = 0
    for a,b in points:
        counts = [(a*x+b*y)%n for x,y in V]
        f = (-sum(k*t for k,t in zip(counts,cyclic)))%M
        if f<=F:
            indexed += comb(F,f)*prod(comb(n-1,k) for k in counts)
    assert indexed==1
    print("best actual fiber",global_best,"required",L,"strict length",F+S*(n-1),
          "indexed nonempty H-zero sums",indexed-1,
          "rebuild (row list, cyclic site tags, F, winning mod-m tag, beta)",
          (V,cyclic,F,s,beta),flush=True)
```
