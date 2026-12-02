```python
from functools import cache
from math import comb, gcd
from collections import Counter

@cache
def gb(n, k, q):
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    return gb(n-1, k-1, q) + q**k * gb(n-1, k, q)

def add(row, p, c):
    for i, x in enumerate(p):
        row[i] += c*x

def finish(rows, r, augmented):
    # F*=D^{-1}, H*=F*A. Eliminating the top diagonal term gives
    # sum_{s<top} (-1)^(h+1) F*(0,s) [h+augmented]_x.
    length = r + int(augmented)
    diff = [0]*(length+1)
    for m in range(r):
        h = r-m
        sign = 1 if h%2 else -1
        for i, x in enumerate(rows[m]):
            y = sign*x
            diff[i] += y
            diff[i+h+int(augmented)] -= y
    for i in range(1, length):
        diff[i] += diff[i-1]
    return tuple(diff[:length])

@cache
def open_F(i, j, q):
    if i+j == 0:
        return (1,)
    rows = [[0]*(m+1) for m in range(i+j)]
    for f in range(i+1):
        for v in range(j+1):
            if (f,v) != (i,j):
                add(rows[f+v], open_F(f,v,q), gb(i,f,q)*comb(j,v))
    return finish(rows, i+j, True)

def gamma(H):
    R = len(H)-1
    assert H == H[::-1]
    g = []
    for k in range(R//2+1):
        g.append(H[k] - sum(g[j]*comb(R-2*j,k-j) for j in range(k)))
    assert all(c > 0 for c in g)
    return tuple(g)

def primitive(p):
    while p and not p[-1]:
        p.pop()
    if not p:
        return []
    d = gcd(*p)
    return [c//d for c in p]

def variations(seq):
    s = [x > 0 for x in seq if x]
    return sum(a != b for a,b in zip(s,s[1:]))

def sturm(p):
    # Positive scaling at every pseudo-division, including for negative LC.
    A = primitive(list(p))
    B = primitive([i*p[i] for i in range(1,len(p))])
    chain = [A]
    while B:
        chain.append(B)
        rem = A
        while len(rem) >= len(B):
            shift = len(rem)-len(B)
            lc = B[-1]
            c = rem[-1] if lc > 0 else -rem[-1]
            rem = [abs(lc)*v for v in rem]
            for j, v in enumerate(B):
                rem[shift+j] -= c*v
            rem = primitive(rem)
        A, B = B, [-v for v in rem]
    vm = variations([(-1)**(len(s)-1)*s[-1] for s in chain])
    vz = variations([s[0] for s in chain])
    vp = variations([s[-1] for s in chain])
    return len(p)-len(chain[-1]), vm, vz, vp

def hosts(a, q, Q, maxb):
    # E[k][j] counts j-subsets spanning one specified rank-k second flat.
    J = a+maxb-1
    E, closed = [], []
    for k in range(maxb+1):
        n = (Q**k-1)//(Q-1)
        E.append([comb(n,j)-sum(gb(k,l,Q)*E[l][j] for l in range(k))
                  for j in range(J+1)])
        assert min(E[k]) >= 0
        R = a+k
        rows = [[0]*(m+1) for m in range(R)]
        counts = [0]*R
        for i in range(a):
            first = gb(a,i,q)
            for j in range(R-i):
                lo = max(0, j-a+i+1)
                c = first*sum(gb(k,l,Q)*E[l][j]
                              for l in range(lo, min(j,k)+1))
                if c:
                    counts[i+j] += c
                    add(rows[i+j], open_F(i,j,q), c)
        for l in range(k):
            c = gb(k,l,Q)
            counts[a+l] += c
            add(rows[a+l], closed[l], c)
        closed.append(finish(rows,R,True))
        if k >= 2:
            yield k, rows, counts

rates = [(1,1),(1,2),(2,1),(1,3),(3,1)]
closest = {}
for t in (2,4,16):
    stats = Counter()
    for u,v in rates:
        q,Q = t**u,t**v
        for a in range(2,11):
            for b,rows,counts in hosts(a,q,Q,10):
                for r in range(a+2,a+b+1):
                    H = finish(rows,r,False)
                    G = gamma(H)
                    d = len(G)-1
                    sf,vm,vz,vp = sturm(G)
                    key = (t,u,v,a,b,r)
                    stats["tested"] += 1
                    stats["simple_negative_full_degree"] += (sf == d and vm-vz == d)
                    if vm-vz != sf:
                        print("LEAD (t,u,v,a,b,r)",key,"H ascending",H,
                              "G ascending",G,"G sqfree degree/variations", (sf,vm,vz,vp),
                              "H sqfree degree/variations",sturm(H),flush=True)
                        raise SystemExit
                    if key == (2,1,2,3,5,7):
                        print("checkpoint",key,"flat counts",counts[:r]+[1],
                              "H",H,"G",G,"direct H Sturm",sturm(H),flush=True)
                    for j in range(1,d):
                        # Newton ratio after binomial normalization; RR requires >=1.
                        N = G[j]**2 * comb(d,j-1)*comb(d,j+1)
                        D = G[j-1]*G[j+1] * comb(d,j)**2
                        if t not in closest or N*closest[t][1] < D*closest[t][0]:
                            closest[t] = N,D,key,j
    N,D,key,j = closest[t]
    print("base",t,dict(stats),"smallest normalized Newton ratio in",
          (N*10000//D,(N*10000//D)+1),"/10000 at",key,"coefficient",j,flush=True)
```
