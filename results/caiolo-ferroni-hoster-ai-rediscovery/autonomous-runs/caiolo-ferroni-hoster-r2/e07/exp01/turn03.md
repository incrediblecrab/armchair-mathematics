```python
from collections import Counter
from functools import cache
from itertools import product
from math import gcd, prod
from time import monotonic

# Compare the actual ordered Gamma roots as W0 grows. A signed
# Euclidean sequence for (P,Q mod P) gives the Cauchy index of Q/P.
# Index +m means that all m residues Q(z)/P'(z) are positive:
# the roots of Q strictly alternate with, and are to the left of,
# the corresponding roots of P. Index -m gives the reverse order.
R = 21
start = monotonic()

def primitive(a):
    while a and not a[-1]:
        a.pop()
    d = gcd(*a)
    return [v//d for v in a] if d > 1 else a

def rem(a,b):
    a = a[:]
    L = abs(b[-1])
    while len(a) >= len(b):
        k = a[-1] if b[-1] > 0 else -a[-1]
        g = gcd(k,L)
        shift = len(a)-len(b)
        if g != L:
            a = [(L//g)*v for v in a]
        k //= g
        for i,v in enumerate(b):
            a[shift+i] -= k*v
        while a and not a[-1]:
            a.pop()
    return primitive(a)

def index(p,q):
    a = primitive(list(p))
    b = rem(primitive(list(q)),a)
    vm = vp = 0
    prev = None
    while True:
        signs = ((a[-1] > 0) ^ bool((len(a)-1)%2), a[-1] > 0)
        if prev is not None:
            vm += signs[0] != prev[0]
            vp += signs[1] != prev[1]
        if not b:
            return vm-vp, len(a)-1
        prev = signs
        a,b = b,[-v for v in rem(a,b)]

class Family:
    def __init__(self,q):
        self.q = q
        G = [[1]]
        for n in range(1,R+1):
            G.append([1]+[G[-1][i-1]+q**i*G[-1][i] for i in range(1,n)]+[1])
        self.G = G
        self.bits = prod(G[n][1] for n in range(1,R+1)).bit_length()+1
        B = 1 << self.bits
        self.mask = B-1
        K = [1,1]
        for n in range(2,R+1):
            K.append(K[-1]-B*K[-2])
        self.K = K
        self.pg = [1]
        for n in range(1,R+1):
            self.pg.append(sum((-1)**(n-i+1)*G[n][i]*K[n-i]*self.pg[i]
                               for i in range(n)))

    @cache
    def branches(self,u):
        z = Counter()
        for v in product(*(range(d+1) for d in u)):
            if any(v):
                z[tuple(sorted(i for i in v if i))] += prod(
                    self.G[d][i] for d,i in zip(u,v))
        return [(v,sum(v),n) for v,n in z.items()]

    @cache
    def base(self,w,u):
        r = w+sum(u)
        sums = [0]*(r+1)
        sums[r] = 1
        for v,s,m in self.branches(u):
            for p in range(w+1-(u == v)):
                sums[r-p-s] += (m*self.G[w][p]*self.q**((w-p)*s)
                                *self.base(p,v)[0])
        F = H = 0
        for e in range(1,r+1):
            a = sums[e] if e%2 else -sums[e]
            F += a*self.K[e]
            H += a*self.K[e-1]
        return F,H

    def gamma(self,w,h,u):
        z = sum(self.G[h][j]*self.pg[j]*self.base(w-j,u)[1] for j in range(h+1))
        g = []
        for _ in range((w+sum(u)-1)//2+1):
            g.append(z & self.mask)
            z >>= self.bits
        assert not z and all(v > 0 for v in g)
        return g

def shapes(s):
    for a in range(1,(s-1)//2+1):
        yield (a,s-a)
    for a in range(1,s//3+1):
        for b in range(a,(s-a)//2+1):
            if a < s-a-b:
                yield (a,b,s-a-b)

def describe(result,m):
    i,d = result
    if d:
        return "shared root"
    if i == m:
        return "strictly left"
    if i == -m:
        return "strictly right"
    return "not alternating"

counts = Counter()
profiles = Counter()
examples = {}
for q in (2,3,4,5,8):
    M = Family(q)
    for r in range(9,22):
        for w in range(2,8):
            for u in shapes(r-w):
                gs = [M.gamma(w,h,u) for h in range(w+1)]
                if (q,r,w,u) == (2,9,3,(1,2,3)):
                    assert gs[1] == [32772096,1531581328,9353124676,10302822229,1092189087]
                m = (r-1)//2
                adj = []
                for h,k in [*((j,j+1) for j in range(w)),(0,w)]:
                    result = index(gs[h],gs[k])
                    s = describe(result,m)
                    group = "adjacent" if k == h+1 else "endpoints"
                    counts[group,s] += 1
                    if group == "adjacent":
                        adj.append(s)
                    if s != "strictly left" and (group,s) not in examples:
                        examples[group,s] = (q,r,w,u,h,k,result,gs[h],gs[k])
                if all(t == adj[0] for t in adj) and adj[0] in ("strictly left","strictly right"):
                    profiles["monotone by strict alternation"] += 1
                    if adj[0] == s:
                        profiles["monotone and strict common interlacer via endpoints"] += 1
                else:
                    profiles["not certified monotone by alternation"] += 1
    print("finished field",q,"elapsed",round(monotonic()-start,1),flush=True)

print("Cauchy-index comparisons:",dict(counts))
print("whole profiles:",dict(profiles))
for label,ex in examples.items():
    print(label,"first (q,r,w,u,h,k,(index,gcd degree),Gamma_h,Gamma_k):",ex)
```
