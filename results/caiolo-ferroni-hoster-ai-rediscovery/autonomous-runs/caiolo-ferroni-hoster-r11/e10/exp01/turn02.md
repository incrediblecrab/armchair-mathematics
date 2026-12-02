```python
from functools import cache, lru_cache
from collections import Counter, defaultdict
from itertools import combinations
from math import comb
from time import monotonic
import sympy as sp

start = monotonic()
W = 128
M = 1 << W
X = M**12
K = [(-1)**j * sum(X**i for i in range(j+1)) for j in range(10)]

@cache
def bits(s):
    return tuple(i for i in range(s.bit_length()) if s >> i & 1)

@cache
def subsets(bs):
    a = [0]
    for b in bs:
        a += [s | b for s in a]
    return tuple(a)

@lru_cache(60000)
def canon(G):
    n = len(G)
    def refine(P):
        while True:
            masks = [sum(1 << v for v in C) for C in P]
            Q = []
            for C in P:
                cells = defaultdict(list)
                for v in C:
                    cells[tuple((G[v] & s).bit_count() for s in masks)].append(v)
                Q.extend(tuple(cells[k]) for k in sorted(cells))
            Q = tuple(Q)
            if len(Q) == len(P):
                return Q
            P = Q
    def twins(i,j):
        return not ((G[i]^G[j]) & ~((1 << i) | (1 << j)))
    def search(P):
        P = refine(P)
        for k,C in enumerate(P):
            if len(C) > 1 and not all(twins(C[0],v) for v in C[1:]):
                reps = []
                for v in C:
                    if not any(twins(v,w) for w in reps):
                        reps.append(v)
                return min(search(P[:k]+((v,),tuple(w for w in C if w != v))+P[k+1:])
                           for v in reps)
        order = sum(P, ())
        inv = [0]*n
        for i,v in enumerate(order):
            inv[v] = 1 << i
        return (tuple(sum(inv[w] for w in bits(G[v])) for v in order), tuple(inv))
    return search((tuple(range(n)),))

@lru_cache(1200)
def contribution(n, G, free):
    p = len(G)
    forced = ((1 << p)-1) ^ free
    a = [small(G)[forced | s] for s in subsets(tuple(1 << i for i in bits(free)))]
    step = 1
    while step < len(a):
        for j in range(0,len(a),2*step):
            for i in range(j+step,j+2*step):
                a[i] -= a[i-step]
        step *= 2
    return tuple(-K[n-p]*v for v in a)

def solve(G):
    n = len(G)
    full = (1 << n)-1
    N = [0]*(full+1)
    iso = [0]*(full+1)
    conn = [False]*(full+1)
    parts = [[()]]+[[] for _ in range(full)]
    for s in range(1,full+1):
        v = s & -s
        N[s] = N[s^v] | G[v.bit_length()-1]
        iso[s] = sum(1 << i for i in bits(s) if not G[i] & s)
        u = v
        while u != (u | (N[u]&s)):
            u |= N[u]&s
        conn[s] = u == s
        t = s
        while t:
            if t & v and conn[t]:
                parts[s].extend((t,)+tail for tail in parts[s^t])
            t = (t-1)&s

    a = [(-X)**n-K[n]]+[0]*full
    for s in range(1,full+1):
        z = full^s
        required = iso[z]
        for blocks in parts[s]:
            p = len(blocks)
            if p == n:
                continue
            Q = [0]*p
            freepairs = []
            for j,b in enumerate(blocks):
                nb = N[b]
                for i in range(j):
                    if nb & blocks[i]:
                        Q[j] |= 1 << i
                        Q[i] |= 1 << j
                if b & (b-1) == 0 and not nb & z:
                    freepairs.append((j,b))
            cg,inv = canon(tuple(Q))
            pairs = sorted((inv[j],b) for j,b in freepairs)
            free = sum(c for c,b in pairs)
            orig = subsets(tuple(b for c,b in pairs))
            shift = W*(s.bit_count()-p)
            for u,c in zip(orig,contribution(n,cg,free)):
                a[required | u] += c << shift
    for i in range(n):
        b = 1 << i
        for s in range(full+1):
            if s & b:
                a[s] += a[s^b]
    return tuple(v if mask & iso[full] == iso[full] else 0 for mask,v in enumerate(a))

@cache
def small(G):
    return solve(G)

def digits(z,w):
    half = 1 << (w-1)
    mask = 2*half-1
    a = []
    while z:
        v = ((z+half)&mask)-half
        a.append(v)
        z = (z-v) >> w
    return tuple(a) or (0,)

def gamma(h):
    hs = digits(h,12*W)
    assert len(hs) == 9 and hs == hs[::-1]
    g = []
    for j in range(5):
        g.append(hs[j]-sum(comb(8-2*i,j-i)*v for i,v in enumerate(g)))
    return tuple(g)

def ev(row,v):
    a = 0
    for c in reversed(row):
        a = a*v+c
    return a

def clique(V):
    return list(combinations(V,2))

def path(V):
    return list(zip(V,V[1:]))

families = defaultdict(set)
descriptions = {}
def add(group,desc,edges):
    G = [0]*9
    for i,j in edges:
        assert i != j
        G[i] |= 1 << j
        G[j] |= 1 << i
    G = canon(tuple(G))[0]
    families[group].add(G)
    descriptions.setdefault(G,desc)

# A path attached to a clique by a bridge; allow the path attachment
# vertex to be internal. Also include a path passing through a clique vertex.
for k in range(2,9):
    C = list(range(k))
    P = list(range(k,9))
    for j in range((len(P)+1)//2):
        add('clique-path bridge', (k,j), clique(C)+path(P)+[(0,P[j])])
    for j in range((len(P)+2)//2):
        V = P[:j]+[0]+P[j:]
        add('clique-path vertex sum',(k,j),clique(C)+path(V))

# Two cliques with a connecting path of any feasible positive length.
for a in range(2,8):
    for b in range(2,min(a,9-a)+1):
        A,B = list(range(a)),list(range(a,a+b))
        V = [0]+list(range(a+b,9))+[a]
        add('barbell',(a,b,len(V)-1),clique(A)+clique(B)+path(V))

# Two cliques sharing just one vertex.
for a in range(2,6):
    A,B = list(range(a)),[0]+list(range(a,9))
    add('clique vertex sum',(a,len(B)),clique(A)+clique(B))

# Disjoint cliques joined either by a matching or by a complete
# bipartite graph on any nonempty pair of boundary subsets.
for a in range(1,5):
    A,B = list(range(a)),list(range(a,9))
    for k in range(1,a+1):
        add('matching',(a,9-a,k),clique(A)+clique(B)+list(zip(A[:k],B[:k])))
    for u in range(1,a+1):
        for v in range(1,len(B)+1):
            add('biclique',(a,9-a,u,v),clique(A)+clique(B)+[(i,j) for i in A[:u] for j in B[:v]])

graphs = sorted(descriptions,key=lambda G:sum(v.bit_count() for v in G))
print('rank-9 graphs',len(graphs),'by overlapping family',{k:len(v) for k,v in families.items()},flush=True)

# Prove g_i^2 > 4 g_{i-1}g_{i+1} symbolically in t=m-2. This
# sufficient condition certifies four distinct negative roots, unlike
# positivity of the quartic discriminant alone. Use exact root isolation
# on the parameter line if the sufficient condition is inconclusive.
D = 256
T = 1 << D
t,y = sp.symbols('t y')
def poly(cs):
    return sp.Poly.from_list(list(reversed(cs)),t,domain=sp.ZZ)
def fallback(rows):
    gs = [poly(row) for row in rows]  # variable here is m
    a,b,c,d,e = gs[::-1]
    I = 12*a*e-3*b*d+c*c
    J = 72*a*c*e+9*b*c*d-27*a*d*d-27*b*b*e-2*c**3
    disc27 = 4*I**3-J**2
    if disc27.is_zero:
        return 'identically-zero discriminant',[]
    integers = {2}
    for (l,r),mult in disc27.intervals(eps=sp.Rational(1,4)):
        integers.update(i for i in range(int(sp.floor(l))-1,int(sp.ceiling(r))+2) if i>=2)
    bad = []
    for m in sorted(integers):
        P = sp.Poly.from_list([v.eval(m) for v in gs[::-1]],y)
        cnt = sum(k*p.count_roots(-sp.oo,0) for p,k in P.sqf_list()[1])
        if cnt != 4:
            bad.append((m,P.all_coeffs(),cnt))
    return 'isolated',bad

seen = set()
outcomes = Counter()
mins = None
witness = None
for ix,G in enumerate(graphs):
    hs = solve(G)
    assert len(hs)==512 and all(hs)
    for mask,h in enumerate(hs):
        if h in seen:
            continue
        seen.add(h)
        rows = [digits(v,W) for v in gamma(h)]
        assert all(len(row)<=9 for row in rows)
        shifted = [ev(row,T+2) for row in rows]
        decoded = [digits(v,D) for v in shifted]
        assert all(min(c)>=0 and c[0]>0 for c in decoded)
        assert all(sum(abs(c) for c in row).bit_length()<115 for row in decoded)
        inequalities = [digits(shifted[i]**2-4*shifted[i-1]*shifted[i+1],D) for i in range(1,4)]
        values = tuple(v[0] for v in [decoded[0],*inequalities,decoded[4]])
        mins = values if mins is None else tuple(map(min,zip(mins,values)))
        if all(c[0]>0 and min(c)>=0 for c in inequalities):
            outcomes['factor-four, all real m>=2'] += 1
        else:
            status,bad = fallback(rows)
            outcomes[status] += 1
            if bad or status != 'isolated':
                print('RECHECK',G,mask,rows,bad,flush=True)
        if witness is None and G in families['clique-path bridge'] and sum(v.bit_count() for v in G)>=24 and mask.bit_count()==3:
            witness = ([(i,j) for i in range(9) for j in bits(G[i]) if j>i],bits(mask),[v[0] for v in decoded])
    if (ix+1)%20==0:
        print('completed',ix+1,'distinct quartics',len(seen),'seconds',round(monotonic()-start,1),flush=True)

print('all labeled-on-representative marking choices',512*len(graphs),'distinct symbolic quartics',len(seen))
print('certificates',dict(outcomes),'componentwise minima at m=2 (g0,R1,R2,R3,g4)',mins)
print('asymmetric witness (edges,marked vertices,gamma at m=2)',witness)
print('seconds',round(monotonic()-start,2))
```
