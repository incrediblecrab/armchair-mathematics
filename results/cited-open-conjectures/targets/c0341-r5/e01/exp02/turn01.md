```python
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import gcd, lcm
import random
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver

rng = random.Random(603172)
C6 = tuple((i, (i+1) % 6) for i in range(6))
T = [s for s in range(64) if all(not (s >> u & s >> v & 1) for u,v in C6)]
assert len(T) == 18

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s -= b

def adj(n, edges):
    a = [0]*n
    for u,v in edges:
        assert u != v
        a[u] |= 1 << v
        a[v] |= 1 << u
    return a

def step(a, s):
    z = 0
    for v in bits(s):
        z |= a[v]
    return z

def walks(a, v, k):
    out = [1 << v]
    for _ in range(k):
        out.append(step(a, out[-1]))
    return out

def valid(a):
    # A closed walk of length five exists iff a triangle or five-cycle exists.
    return all(not (walks(a,v,5)[5] >> v & 1) for v in range(len(a)))

def disk(cap, style):
    n, E, faces = 6, list(C6), [tuple(range(6))]
    while True:
        a = adj(n,E)
        W = [walks(a,v,4) for v in range(n)]
        moves, weights = [], []
        for h,f in enumerate(faces):
            for i,j in combinations(range(len(f)), 2):
                u,v = f[i],f[j]
                for d in range(1, min(4,cap-n+1)+1):
                    if d == 1 and a[u] >> v & 1:
                        continue
                    if W[u][5-d] >> v & 1:
                        continue
                    x,y = j-i+d, len(f)-j+i+d
                    wt = (1 + style*((x==7)+(y==7))) * (3 if d==1 else 1)
                    if min(j-i,len(f)-j+i) == 1:
                        wt *= 0.08
                    moves.append((h,i,j,d))
                    weights.append(wt)
        if not moves:
            break
        h,i,j,d = rng.choices(moves,weights)[0]
        f = faces.pop(h)
        m = tuple(range(n,n+d-1))
        path = (f[i],)+m+(f[j],)
        E.extend(zip(path,path[1:]))
        faces.extend((f[i:j+1]+m[::-1], f[j:]+f[:i+1]+m))
        n += d-1
    assert valid(adj(n,E))
    return n,tuple(sorted(tuple(sorted(e)) for e in E))

# Enumerate all (5:2) boundary colorings modulo permutation of the five colors.
# A law is its five independent traces, with multiplicity; each has mass 1/5.
pairs = [s for s in range(32) if s.bit_count()==2]
rep = {}
def boundary(q):
    if len(q)==6:
        if not q[-1]&q[0]:
            key = tuple(sorted(sum(((s>>c)&1)<<i for i,s in enumerate(q))
                               for c in range(5)))
            rep[key] = q
        return
    for s in pairs:
        if not s&q[-1]:
            boundary(q+(s,))
boundary((3,12))  # Every ordered disjoint pair is equivalent to this one.
laws = sorted(rep)
li = {s:i for i,s in enumerate(laws)}
maps = [[sum(1<<((h+sign*v)%6) for v in bits(s)) for s in range(64)]
        for sign in (1,-1) for h in range(6)]
lawmap = [[li[tuple(sorted(p[s] for s in law))] for law in laws] for p in maps]

def profile(D):
    n,E = D
    clauses = []
    for v in range(n):
        X = list(range(5*v+1,5*v+6))
        clauses.extend(list(c) for c in combinations(X,4))
        clauses.extend([-x for x in c] for c in combinations(X,3))
    clauses.extend([-5*u-c-1,-5*v-c-1] for u,v in E for c in range(5))
    ans = 0
    with Solver(name='g3', bootstrap_with=clauses) as sol:
        for i,k in enumerate(laws):
            q = rep[k]
            if sol.solve(assumptions=[5*v+c+1 for v,s in enumerate(q) for c in bits(s)]):
                pos = set(x for x in sol.get_model() if x>0)
                color = [sum(1<<c for c in range(5) if 5*v+c+1 in pos) for v in range(n)]
                assert tuple(color[:6])==q and all(s.bit_count()==2 for s in color)
                assert all(not color[u]&color[v] for u,v in E)
                ans |= 1<<i
    return ans

@lru_cache(None)
def columns(D):
    # For each fixed boundary trace only inclusion-maximal interiors are needed.
    n,E = D
    a = adj(n,E)
    interior = ((1<<n)-1)^63
    sets = [(0,0)]
    for v in range(6,n):
        sets += [(s|1<<v, dom|a[v]|1<<v) for s,dom in sets if not dom>>v&1]
    out = []
    for t in T:
        nt = step(a,t)
        if nt&t:
            continue
        avail = interior & ~nt
        out.extend(s|t for s,dom in sets if not s&~avail and not avail&~dom)
    return out

def coupled(D,H,p):
    n,E = D
    m,J = H
    def vertex(v):
        return p[1<<v].bit_length()-1 if v<6 else v+n-6
    edges = sorted({tuple(sorted(e)) for e in E} |
                   {tuple(sorted((vertex(u),vertex(v)))) for u,v in J})
    N = n+m-6
    assert valid(adj(N,edges))
    left = columns(D)
    right = [p[s&63] | ((s&~63)<<(n-6)) for s in columns(H)]
    common = {s&63 for s in left} & {s&63 for s in right}
    L,R = [[s for s in side if s&63 in common] for side in (left,right)]
    cols = L+R
    U = np.zeros((N,len(cols)),dtype=np.int8)
    Q = np.zeros((18,len(cols)),dtype=np.int8)
    for j,s in enumerate(cols):
        U[list(bits(s if j<len(L) else s&~63)),j] = 1
        Q[T.index(s&63),j] = 1 if j<len(L) else -1
    r = linprog(np.r_[np.ones(len(L)),np.zeros(len(R))], A_ub=-U,
                b_ub=-np.ones(N), A_eq=Q,b_eq=np.zeros(18),method='highs-ds')
    assert r.success, r.message
    # The numerical optimizer proposes witnesses; only integer/rational checks count.
    def rat(x):
        return F(float(x)).limit_denominator(10**6)
    cov = [F(0)]*N
    masses = [Counter(),Counter()]
    for j in np.flatnonzero(r.x>0):
        s,x = cols[j],rat(r.x[j])
        assert x>=0
        side = int(j>=len(L))
        masses[side][s&63] += x
        for v in bits(s if not side else s&~63):
            cov[v] += x
    # Pad the lighter side per trace if needed, then scale to cover every vertex.
    upper = sum(max(masses[0][t],masses[1][t]) for t in common)/min(cov)
    w = [max(F(0),rat(-x)) for x in r.ineqlin.marginals]
    den = lcm(*(x.denominator for x in w))
    w = [int(x*den) for x in w]
    g = gcd(*w)
    assert g>0
    w = [x//g for x in w]
    def weight(s):
        return sum(w[v] for v in bits(s))
    maxima = []
    for side in (L,R):
        z = {}
        for s in side:
            t = s&63
            z[t] = max(z.get(t,0),weight(s))
        maxima.append(z)
    A = max(maxima[0][t]+maxima[1][t]-weight(t) for t in common)
    lower = F(sum(w),A)
    assert lower<=upper
    return lower,upper,dict(edges=edges,w=w,A=A,margin=2*sum(w)-5*A)

star = (7,C6+((0,6),(2,6),(4,6)))
control = tuple(sorted([21,42]+[(1<<i)|(1<<(i+3)) for i in range(3)]))
assert control in li
assert sum(any((s&63)==t and s&64 for s in columns(star)) for t in control)==1
bank = [star]
seen = {star}
while len(bank)<144:
    D = disk(rng.choice((12,14,16,18,18,18)),rng.choice((0,2,12)))
    if D not in seen:
        seen.add(D)
        bank.append(D)
P = [profile(D) for D in bank]
assert not (P[0] >> li[control] & 1)
feas = [bool(x) for x in P]
for i,x in enumerate(P):
    if not x:
        lo,hi,_ = coupled(bank[i],(6,C6),maps[0])
        assert hi<=F(5,2) or lo>F(5,2), (i,lo,hi)
        feas[i] = hi<=F(5,2)

def seam_signature(D):
    a = adj(*D)
    chord = four = 0
    for v in range(6):
        u=(v+3)%6
        chord |= ((a[v]>>u)&1)<<v
        four |= ((walks(a,v,4)[4]>>u)&1)<<v
    return chord,four

# On a crossing odd cycle some excursion between consecutive boundary visits
# has parity different from the boundary distance. Its length is >= 7-distance.
# In a crossing cycle of length <=5 this forces a four-edge antipodal excursion
# plus the other disk's antipodal chord. Thus the signature rechecks odd girth.
sig = [seam_signature(D) for D in bank]
orient = [[(p[sig[j][0]],p[sig[j][1]],sum(1<<lm[i] for i in bits(P[j])))
           for p,lm in zip(maps,lawmap)] for j in range(len(bank))]
counts = Counter()
hard, easy = [], []
overlaps = Counter()
for i in range(len(bank)):
    if not feas[i]:
        continue
    c,f = sig[i]
    for j in range(i,len(bank)):
        if not feas[j]:
            continue
        for h,(d,e,pr) in enumerate(orient[j]):
            if c&d:
                counts['duplicate nonseam chord']+=1
            elif c&e or f&d:
                counts['crossing 5-cycle']+=1
            else:
                z=(P[i]&pr).bit_count()
                overlaps[z]+=1
                (easy if z else hard).append((i,j,h))

print('disks, individually feasible, boundary laws:',len(bank),sum(feas),len(laws))
print('control: exact maximum interior marginal under prescribed law = 1/5')
print('individual extendible-law counts:',sorted(Counter(x.bit_count() for x in P).items()))
print('excluded gluings:',dict(counts))
print('valid gluings by number of common five-atom witnesses:',sorted(overlaps.items()))
print('shared law across entire bank and all orientations:',
      [laws[a] for a in range(len(laws))
       if all(pr>>a&1 for row in orient for _,_,pr in row)],flush=True)

rng.shuffle(hard)
rng.shuffle(easy)
selected = hard[:180] + easy[:36]
if easy:
    zmin = min(z for z in overlaps if z)
    selected += [q for q in easy if (P[q[0]]&orient[q[1]][q[2]][2]).bit_count()==zmin][:24]
optima = Counter()
best = None
for i,j,h in dict.fromkeys(selected):
    lo,hi,cert = coupled(bank[i],bank[j],maps[h])
    optima[str(lo) if lo==hi else f'[{lo},{hi}]']+=1
    if best is None or lo>best[0]:
        best = lo,hi,i,j,h,cert
    if cert['margin']>0:
        print('CERTIFIED COUNTEREXAMPLE:',bank[i],bank[j],maps[h][:1],h,cert,flush=True)
        break
print('coupled LP optima (exact, or certified intervals):',dict(optima))
if best:
    lo,hi,i,j,h,cert=best
    print('highest certified lower bound:',lo,'upper:',hi,'alignment:',h)
    print('disks:',bank[i],bank[j])
    print('integer seam certificate:',cert)
```
