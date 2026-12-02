```python
import math
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
import networkx as nx
import sympy as sp

# Scan all 17-vertex hosts to include the fork without assuming a labeling
# or an attachment convention. Scan order 16 as well to close the gap.
M = 17
deg = lambda k: k*(k-1)//2
Q = 1 << (2 + max(2*math.comb(M,k)*2**k*math.comb(deg(k)+k-1,k-1)
                   for k in range(1,M+1)).bit_length())
D = [1]
for j in range(1,M+1):
    D.append(D[-1]*(1-Q**j))
G = [[D[n]//(D[i]*D[n-i]) for i in range(n+1)] for n in range(M+1)]
q = sp.Symbol("q")
cyclo = {}
for r in range(17, 1 + deg(M)*210//48):
    if sp.totient(r) <= deg(M):
        f = tuple(map(int,reversed(sp.Poly(sp.cyclotomic_poly(r,q),q).all_coeffs())))
        cyclo[r] = f, sum(v << j for j,v in enumerate(f))

@cache
def unpack(v):
    a = []
    while v:
        s = v % Q
        if 2*s > Q:
            s -= Q
        a.append(s)
        v = (v-s)//Q
    while not a[0]:
        a.pop(0)
    g = math.gcd(*a)
    return tuple(s//g for s in a)

@cache
def factors(a):
    val = sum(v << j for j,v in enumerate(a))
    hits = []
    for r,(f,f2) in cyclo.items():
        if len(f)>len(a) or val%f2:
            continue
        b = list(a)
        for j in range(len(b)-len(f),-1,-1):
            s = b[j+len(f)-1]
            if s:
                for i,c in enumerate(f):
                    b[j+i] -= s*c
        if not any(b):
            hits.append(r)
    return tuple(hits)

def batch_tools():
    cs, sz, ids = [], [], {}
    def intern(c):
        if c not in ids:
            ids[c] = len(cs)
            cs.append(c)
            sz.append(1+sum(sz[i] for i in c))
        return ids[c]
    @cache
    def A(a,k):
        if not k:
            return 1
        n = sz[a]
        if k == n:
            return sum((-1)**(n-i-1)*A(a,i)*G[n][i]*D[n-i-1] for i in range(n))
        c = cs[a]
        b = c[-1]
        if len(c) == 1:
            return A(b,k)
        e = intern(c[:-1])
        return sum(G[k][i]*A(b,i)*A(e,k-i)
                   for i in range(max(0,k+1-sz[e]),min(k,sz[b])+1))
    return intern,A

def scan(m):
    gaps, large = Counter(), Counter()
    polys, zeros, large_examples = set(), [], {}
    deepest, nr = None, 0
    for h,H in enumerate(nx.nonisomorphic_trees(m)):
        if h % 1024 == 0:
            if h:
                A.cache_clear()
            intern,A = batch_tools()
        @cache
        def rooted(v,p):
            return intern(tuple(sorted(rooted(w,v) for w in H[v] if w!=p)))
        reps = {rooted(v,-1):v for v in H}
        rooted.cache_clear()
        nr += len(reps)
        groups = [list(reps)]
        for k in range(1,m):
            new = []
            for group in groups:
                buckets = defaultdict(list)
                for a in group:
                    buckets[A(a,k)].append(a)
                for (y,ys),(w,ws) in combinations(buckets.items(),2):
                    cnt = len(ys)*len(ws)
                    gaps[k] += cnt
                    poly = unpack(abs(y-w))
                    assert len(poly)-1 <= deg(k)
                    polys.add((k,poly))
                    if deepest is None or k>deepest[0]:
                        deepest = (k,h,reps[ys[0]],reps[ws[0]],sorted(H.edges()))
                    for r in factors(poly):
                        t = r-(m-k)
                        if r>m and m+t>=22:
                            large[k,t] += cnt
                            large_examples.setdefault((k,t),(h,reps[ys[0]],reps[ws[0]],
                                                              sorted(H.edges()),poly))
                new.extend(b for b in buckets.values() if len(b)>1)
            groups = new
            if not groups:
                break
        for group in groups:
            zeros.extend((h,reps[a],reps[b],sorted(H.edges())) for a,b in combinations(group,2))
        if (h+1)%12000==0:
            print("progress",m,h+1,sum(gaps.values()),flush=True)
    A.cache_clear()
    print("order, hosts, rooted orbits, site pairs:",m,h+1,nr,sum(gaps.values())+len(zeros))
    print("pairs by gap:",sorted(gaps.items()),"primitive polynomials by gap:",
          sorted(Counter(k for k,a in polys).items()))
    print("R<=m: pairs by t:",[(t,sum(cnt for k,cnt in gaps.items() if k>=t))
                                for t in range(22-m,max(gaps)+1)])
    print("R>m qualifying (gap,t):",sorted(large.items()),"examples:",large_examples)
    print("zero differences:",len(zeros),zeros[:5],"deepest:",deepest,flush=True)

for m in (17,16):
    scan(m)
```
