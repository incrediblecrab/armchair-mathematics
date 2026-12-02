```python
from collections import Counter
from functools import cache
from itertools import product
from math import comb, gcd, prod
from time import monotonic

started = monotonic()
R = 21

def ordinary(gamma, degree):
    return [sum(a * comb(degree - 2*j, i-j)
                for j, a in enumerate(gamma) if j <= i <= degree-j)
            for i in range(degree+1)]

def primitive(a):
    while a and not a[-1]:
        a.pop()
    g = gcd(*a)
    return [v//g for v in a] if g > 1 else a

def sturm(coeff):
    a = primitive(list(coeff))
    d = len(a)-1
    b = primitive([i*a[i] for i in range(1, d+1)])
    signs = []
    while True:
        signs.append(((-1)**(len(a)-1)*a[-1], a[0], a[-1]))
        if not b:
            break
        rem = a[:]
        L = abs(b[-1])
        while len(rem) >= len(b):
            shift = len(rem)-len(b)
            k = rem[-1] if b[-1] > 0 else -rem[-1]
            g = gcd(k, L)
            scale, k = L//g, k//g
            if scale != 1:
                rem = [scale*v for v in rem]
            for i, v in enumerate(b):
                rem[shift+i] -= k*v
            while rem and not rem[-1]:
                rem.pop()
        a, b = b, primitive([-v for v in rem])
    def variations(col):
        s = [v > 0 for v in col if v]
        return sum(x != y for x, y in zip(s, s[1:]))
    return (d-(len(a)-1), *(variations(col) for col in zip(*signs)))

class Family:
    def __init__(self, q):
        self.q = q
        G = [[1]]
        for n in range(1, R+1):
            G.append([1]+[G[n-1][i-1]+q**i*G[n-1][i]
                          for i in range(1,n)]+[1])
        self.G = G
        # By Thm 4.9 each gamma coefficient is at most the number of
        # maximal flags, itself at most the complete flag count in F_q^R.
        self.bits = prod(G[n][1] for n in range(1,R+1)).bit_length()+1
        self.B = 1 << self.bits
        # K[e] is the gamma polynomial of 1+x+...+x^e evaluated at B.
        K = [1,1]
        for e in range(2,R+1):
            K.append(K[-1]-self.B*K[-2])
        self.K = K
        self.pgF = [1]
        for n in range(1,R+1):
            self.pgF.append(sum((-1)**(n-i+1)*G[n][i]*K[n-i]*self.pgF[i]
                                for i in range(n)))

    @cache
    def branches(self, u):
        G = self.G
        counts = Counter()
        for v in product(*(range(n+1) for n in u)):
            if any(v):
                counts[tuple(sorted(n for n in v if n))] += prod(
                    G[n][i] for n,i in zip(u,v))
        return tuple((v,sum(v),m) for v,m in counts.items())

    @cache
    def base(self, c, u):
        # No retained core points; u is nonempty, sorted, and positive.
        r = c+sum(u)
        sums = [0]*(r+1)
        sums[r] = 1  # the only pure-core flat is the bottom
        for v,s,m in self.branches(u):
            for p in range(c+1-(v == u)):
                sums[r-p-s] += (m*self.G[c][p]*self.q**((c-p)*s)
                                *self.base(p,v)[0])
        F = H = 0
        for e in range(1,r+1):
            z = sums[e] if e%2 else -sums[e]
            F += z*self.K[e]
            H += z*self.K[e-1]
        return F,H

    def gamma(self, c, h, u):
        # Split each incidence chain at its last pure-core flat J.
        # Below J is PG; above J all strict successors have a branch.
        # Quotienting by J gives exactly the no-retained-core chain sum.
        z = sum(self.G[h][j]*self.pgF[j]*self.base(c-j,u)[1]
                for j in range(h+1))
        assert z > 0
        out = []
        for _ in range((c+sum(u)-1)//2+1):
            out.append(z & (self.B-1))
            z >>= self.bits
        assert z == 0 and out[0] > 0
        return out

    def predicted(self, c,h,u):
        ans = Counter()
        for hp in range(h+1):
            for a in range(c-h+1):
                p = hp+a
                for v in product(*(range(n+1) for n in u)):
                    if not any(v) and p != hp:
                        continue
                    ans[p,hp,v] = (self.G[h][hp]*self.G[c-h][a]
                        *self.q**((h-hp)*a+(c-p)*sum(v))
                        *prod(self.G[n][i] for n,i in zip(u,v)))
        return ans

def binary_check(f,w,h,dims):
    r = w+sum(dims)
    W = (1<<w)-1
    W0 = (1<<h)-1
    masks, shift = [],w
    for d in dims:
        masks.append(W | (((1<<d)-1)<<shift))
        shift += d
    points = [v for v in range(1,1<<r) if
              (v & ~W0) == 0 or
              ((v & ~W) and any((v & ~m) == 0 for m in masks))]
    zero = frozenset([0])
    seen, todo = {zero},[zero]
    for S in todo:
        for v in points:
            if v not in S:
                T = S.union(v^x for x in S)
                if T not in seen:
                    seen.add(T)
                    todo.append(T)
    flats = sorted(seen,key=len)
    def dim(S,m):
        n = sum((x & ~m) == 0 for x in S)
        assert n & (n-1) == 0
        return n.bit_length()-1
    types, ranks, mu, H = [],[],[],[]
    X = 1<<64
    for t,T in enumerate(flats):
        c = dim(T,W)
        typ = (c,dim(T,W0),tuple(dim(T,m)-c for m in masks))
        types.append(typ)
        ranks.append(len(T).bit_length()-1)
        assert ranks[t] == c+sum(typ[2])
        down = [s for s in range(t) if flats[s] <= T]
        assert Counter(types[s] for s in down+[t]) == f.predicted(*typ)
        # Independent literal mu, reversed sign-twisted chi, reduced
        # kernel and negative inverse, evaluated at one packing integer.
        mt, ht = {t:1}, int(t == 0)
        for s in down:
            mids = [k for k in down if s in mu[k]]
            mt[s] = -sum(mu[k][s] for k in mids)
            e = ranks[t]-ranks[s]
            rev = mt[s]*X**e + sum(mu[k][s]*X**(ranks[k]-ranks[s]) for k in mids)
            red, remainder = divmod((-1)**e*rev,X-1)
            assert not remainder
            ht += H[s]*red
        mu.append(mt)
        H.append(ht)
    coeff = ordinary(f.gamma(w,h,dims),r-1)
    assert max(coeff) < X and H[-1] == sum(a*X**i for i,a in enumerate(coeff))
    return len(flats),coeff

fields = (2,3,4,5,8)
families = {q:Family(q) for q in fields}
for dims in ((1,2),(1,1,1)):
    for h in range(3):
        print("binary direct: w=2, h, branches, (#flats,H ascending) =",
              h,dims,binary_check(families[2],2,h,dims),flush=True)

def shapes(s):
    for a in range(1,s//2+1):
        if a < s-a:
            yield (a,s-a)
    for a in range(1,s//3+1):
        for b in range(a,(s-a)//2+1):
            if a < s-a-b:
                yield (a,b,s-a-b)

def minratio(g):
    best = None
    for j in range(1,len(g)-1):
        n,d = g[j]**2,g[j-1]*g[j+1]
        if d and (best is None or n*best[1] < best[0]*d):
            best = (n,d)
    return best

def less(a,b):
    return a[0]*b[1] < b[0]*a[1]

def run():
    totals, comparison = Counter(), Counter()
    completed = []
    for r in (9,15,21,10,11,12,13,14,16,17,18,19,20):
        for q in fields:
            f = families[q]
            cases = 0
            for w in range(2,8):
                for u in shapes(r-w):
                    ratios = []
                    for h in range(w+1):
                        g = f.gamma(w,h,u)
                        sf,vm,vz,vp = sturm(g)
                        m = max(j for j,a in enumerate(g) if a)
                        group = "empty" if h == 0 else "full" if h == w else "partial"
                        totals[group] += 1
                        cases += 1
                        if vm-vz != sf:
                            H = ordinary(g,r-1)
                            print("CANDIDATE q,w,h,u =",q,w,h,u,
                                  "Gamma ascending",g,"Gamma Sturm",(sf,vm,vz,vp),
                                  "H ascending",H,"H (sqfree degree,V-,V0,V+)",sturm(H),
                                  flush=True)
                            return
                        if sf != m or r-1-2*m > 1:
                            totals["repeated H root"] += 1
                        ratios.append(minratio(g))
                        if ratios[-1] and ratios[-1][0] <= 4*ratios[-1][1]:
                            totals["ratio <= 4: "+group] += 1
                        if (q,r,w,u) == (2,9,3,(1,2,3)):
                            print("rank-nine comparison: h,Gamma,(sf,V-,V0,V+) =",
                                  h,g,(sf,vm,vz,vp),flush=True)
                    comparison["profiles"] += 1
                    if all(ratios) and any(less(v,ratios[0]) and less(v,ratios[-1])
                                           for v in ratios[1:-1]):
                        comparison["interior ratio strictly below both endpoints"] += 1
                    if monotonic()-started > 266:
                        print("TIME BOUND; complete (r,q) blocks",completed,
                              "last profile inclusive",(r,q,w,u),
                              "totals",dict(totals),"comparisons",dict(comparison),flush=True)
                        return
            completed.append((r,q))
            print("complete r,q,cases",r,q,cases,"elapsed",round(monotonic()-started,1),flush=True)
    print("ALL COMPLETE",dict(totals),dict(comparison),flush=True)

run()
```
