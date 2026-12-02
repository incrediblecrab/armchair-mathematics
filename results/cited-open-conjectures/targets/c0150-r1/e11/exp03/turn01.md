```python
import math
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
import networkx as nx
import sympy as sp

# A[a,k] = D_k (-1)^(m-k-1) [z^(m-k)] B_a, evaluated by
# lossless integer packing. The extra entry A[a,m] is D_m S_a.
M = 17
deg = lambda k: k*(k-1)//2
bound = max(2*math.comb(M,k)*2**k*math.comb(deg(k)+k-1,k-1)
            for k in range(1,M+1))
Q = 1 << (bound.bit_length()+2)
D = [1]
for j in range(1,M+1):
    D.append(D[-1]*(1-Q**j))
G = [[D[n]//(D[i]*D[n-i]) for i in range(n+1)] for n in range(M+1)]

children, size, ids = [], [], {}
def intern(cs):
    if cs not in ids:
        ids[cs] = len(size)
        children.append(cs)
        size.append(1+sum(size[x] for x in cs))
    return ids[cs]

@cache
def A(a,k):
    if not k:
        return 1
    n = size[a]
    if k == n:
        return sum((-1)**(n-i-1)*A(a,i)*G[n][i]*D[n-i-1]
                   for i in range(n))
    cs = children[a]
    b = cs[-1]
    if len(cs) == 1:
        return A(b,k)
    c = intern(cs[:-1])
    return sum(G[k][i]*A(b,i)*A(c,k-i)
               for i in range(max(0,k-size[c]+1),min(k,size[b])+1))

def site_reps(H):
    @cache
    def code(v,parent):
        return intern(tuple(sorted(code(w,v) for w in H[v] if w != parent)))
    reps = {code(v,None):v for v in H}
    code.cache_clear()
    return reps

@cache
def unpack(v):
    a = []
    while v:
        r = v % Q
        if 2*r > Q:
            r -= Q
        a.append(r)
        v = (v-r)//Q
    while a and not a[0]:
        a.pop(0)
    g = math.gcd(*a)
    return tuple(i//g for i in a)

# If phi(r)<=136 then r has at most four distinct prime factors:
# five would give phi(r)>=480. Thus r/phi(r)<=210/48.
x = sp.Symbol('q')
cyc = {}
for r in range(9,1+210*deg(M)//48):
    if sp.totient(r) <= deg(M):
        f = tuple(map(int,reversed(sp.Poly(sp.cyclotomic_poly(r,x),x).all_coeffs())))
        cyc[r] = (f,sum(c << i for i,c in enumerate(f)))

@cache
def cycfactors(a):
    val = sum(c << i for i,c in enumerate(a))
    hits = []
    for r,(f,f2) in cyc.items():
        if len(f)>len(a) or val%f2:
            continue
        rem = list(a)
        for j in range(len(rem)-len(f),-1,-1):
            t = rem[j+len(f)-1]
            if t:
                for i,c in enumerate(f):
                    rem[j+i] -= t*c
        if not any(rem):
            hits.append(r)
    return tuple(hits)

def scan(m,hosts):
    gaps, polys, small, large = Counter(), set(), Counter(), Counter()
    zero, examples, deep = [], {}, None
    nr = nh = 0
    for h,H in enumerate(hosts):
        nh += 1
        reps = site_reps(H)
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
                    if deep is None or k>deep[0]:
                        deep = (k,h,reps[ys[0]],reps[ws[0]],poly)
                    for t in range(max(1,22-m),k+1):
                        small[k,t] += cnt
                    for r in cycfactors(poly):
                        t = r-(m-k)
                        if r>m and m+t>=22:
                            large[k,t] += cnt
                            examples.setdefault((k,t),(h,reps[ys[0]],reps[ws[0]],poly))
                new.extend(b for b in buckets.values() if len(b)>1)
            groups = new
            if not groups:
                break
        for group in groups:
            zero.extend((h,reps[a],reps[b]) for a,b in combinations(group,2))
    print("m hosts rooted_orbits site_pairs:",m,nh,nr,sum(gaps.values())+len(zero))
    print("  pairs by m-d:",sorted(gaps.items()),"primitive polynomials by gap:",
          sorted(Counter(k for k,_ in polys).items()))
    print("  R<=m exceptions (gap,t):",sorted(small.items()))
    print("  R>m exceptions (gap,t):",sorted(large.items()))
    print("  zero rooted differences:",len(zero),zero[:3],"deepest:",deep,
          "factor examples:",list(examples.items())[:5],flush=True)

for m in range(8,16):
    scan(m,nx.nonisomorphic_trees(m))
print("packing base bits:",Q.bit_length()-1)
```
