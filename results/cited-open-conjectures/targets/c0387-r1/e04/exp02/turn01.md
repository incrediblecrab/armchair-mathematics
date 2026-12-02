```python
from collections import Counter, defaultdict
from functools import cache, lru_cache
from itertools import product
from math import comb, gcd
from random import Random

# Entry i of a word is the edge on which vertex i+2 is attached.
base = ((0, 1), (0, 1), (0, 2), (1, 2))

def triangles(W):
    return [(u, v, w) for w, (u, v) in enumerate(W, 2)]

def incidence(W):
    D = defaultdict(list)
    for u, v, w in triangles(W):
        for a, b, c in ((u, v, w), (u, w, v), (v, w, u)):
            D[a, b].append(c)
    return D

def edge_code(W, canonical=True):
    D = incidence(W)
    @cache
    def branch(a, b, parent):
        return tuple(sorted((branch(a, c, b), branch(c, b, a))
                            for c in D[min(a,b), max(a,b)] if c != parent))
    # With an ordered root edge, its incident triangles are unordered,
    # but the two descendant edges of each triangle are ordered.
    # This code reconstructs the graph. Minimizing removes the root choice.
    if canonical:
        ans = min(branch(a, b, -1) for u, v in D for a, b in ((u,v),(v,u)))
    else:
        ans = branch(0, 1, -1)
    branch.cache_clear()
    return ans

@lru_cache(maxsize=24000)
def table(code, k):
    T = [[1]*(k+1-a) for a in range(k+1)]
    for left, right in code:
        A, B = table(left, k), table(right, k)
        for a, row in enumerate(T):
            for b in range(len(row)):
                row[b] *= sum(A[a][c]*B[c][b] for c in range(k-a-b+1))
    return tuple(map(tuple, T))

def lattice_count(code, k):
    return sum(map(sum, table(code, k)))

def coefficients(W):
    d = len(W)+2
    s = d-3
    b = s//2
    C = edge_code(W, False)
    L = tuple(lattice_count(C, k) for k in range(b+2))
    h = [sum((-1)**j*comb(d+1,j)*L[i-j] for j in range(i+1))
         for i in range(len(L))]
    assert h[b+1] == h[s-b-1], (W,L,h)
    g = []
    for i in range(b+1):
        g.append(h[i]-sum(x*comb(s-2*j,i-j) for j,x in enumerate(g)))
    return L, tuple(g)

def brute(W,k):
    ts = triangles(W)
    return sum(all(x[u]+x[v]+x[w] <= k for u,v,w in ts)
               for x in product(range(k+1), repeat=len(W)+2))

cal = base+((0,1),)
L,g = coefficients(cal)
assert L[:3] == tuple(brute(cal,k) for k in range(3)) == (1,24,200)
assert g == (1,12,6)
print("calibration", L, g, flush=True)

def trim(p):
    while p and p[-1] == 0:
        p.pop()
    return p

def variations(signs):
    s = [x > 0 for x in signs if x]
    return sum(x != y for x,y in zip(s,s[1:]))

def sturm_negative(g):
    a = trim(list(g))
    b = [i*a[i] for i in range(1,len(a))]
    st = [a]
    while b:
        st.append(b)
        r = a[:]
        while len(r) >= len(b):
            shift = len(r)-len(b)
            c, m = r[-1]*(1 if b[-1]>0 else -1), abs(b[-1])
            r = [m*x for x in r]
            for i,y in enumerate(b):
                r[shift+i] -= c*y
            trim(r)
            if r:
                q = gcd(*r)
                r = [x//q for x in r]
        a,b = b,[-x for x in r]
    return (variations([(-1)**(len(p)-1)*p[-1] for p in st])
            - variations([p[0] for p in st]))

def check_level(d, cases, label):
    distinct = set()
    mins = None
    zero = neg = root_defects = total = 0
    best = None
    for W in cases.values():
        L,g = coefficients(W)
        distinct.add(g)
        mins = g[1:] if mins is None else tuple(map(min,mins,g[1:]))
        zero += g[1:].count(0)
        neg += sum(x<0 for x in g)
        total += len(g)-1
        key = (g[-1],W,L,g)
        if best is None or key < best:
            best = key
        if min(g)<0:
            C = edge_code(W,False)
            subs = set()
            def visit(t):
                if t not in subs:
                    subs.add(t)
                    for a,b in t:
                        visit(a)
                        visit(b)
            visit(C)
            print("NEGATIVE",d,W,L,g,"tables (shape,k,rows)",
                  [(t,k,table(t,k)) for t in sorted(subs)
                   for k in range((d-3)//2+1)], flush=True)
            raise SystemExit
    for g in distinct:
        deg = len(trim(list(g)))-1
        if sturm_negative(g) != deg:
            if not root_defects:
                print("first root defect",d,g)
            root_defects += 1
    print(label,d,"graphs",len(cases),"vectors",len(distinct),"entries",total,
          "zero",zero,"negative",neg,"coordinate minima",mins,
          "vectors not certified simple negative-rooted",root_defects,flush=True)
    if d in (9,20):
        print("min-top witness (top,word,L,gamma)",best,flush=True)

level = {edge_code(base):base}
for d in range(6,12):
    check_level(d, level, "exhaustive")
    if d < 11:
        nxt = {}
        for W in level.values():
            for e in incidence(W):
                V = W+(e,)
                nxt.setdefault(edge_code(V),V)
        level = nxt

def sample(d, mode, rng):
    W = list(base)
    D = incidence(base)
    for w in range(6,d):
        edges = sorted(D)
        if mode == 1:                       # favor reinforced separators
            edges = [e for e in edges for _ in range(len(D[e])**2)]
        elif mode == 2 and rng.randrange(5):
            edges = [e for e in edges if e[1] >= w-2]
        elif mode == 3 and rng.randrange(5):
            edges = [e for e in edges if len(D[e]) == 1]
        elif mode == 4 and rng.randrange(5):
            edges = [e for e in edges if e[0] < 3 and e[1] < 3]
        elif mode == 5 and rng.randrange(5):
            edges = [e for e in edges if 0 in e]
        u,v = rng.choice(edges)
        W.append((u,v))
        D[u,v].append(w)
        D[u,w].append(v)
        D[v,w].append(u)
    return tuple(W)

for d in range(12,21):
    rng = Random(672013+d)
    cases = {}
    for j in range(384):
        W = sample(d,j%6,rng)
        cases.setdefault(edge_code(W),W)
    check_level(d,cases,"sample")
```
