```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import defaultdict, Counter
from time import monotonic
from pysat.solvers import Glucose4

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def attach(H,m):
    return [s | (((m>>v)&1)<<len(H)) for v,s in enumerate(H)] + [m]

def edgecode(H,S):
    return sum(((H[a]>>b)&1)<<j for j,(a,b) in enumerate(combinations(S,2)))

one,two = defaultdict(set),defaultdict(set)
for p in permutations(range(6)):
    if p[0]>p[-1]:
        continue
    H = [0]*6
    for a,b in zip(p,p[1:]):
        H[a] |= 1<<b
        H[b] |= 1<<a
    one[edgecode(H,range(5))].add(H[5]&31)
    two[edgecode(H,range(4)),(H[4]>>5)&1].add((H[4]&15,H[5]&15))

def lifts(S):
    return [sum(1<<v for j,v in enumerate(S) if (m>>j)&1) for m in range(1<<len(S))]

class Arena:
    def __init__(self,H,both=False):
        self.H = H
        h = self.h = len(H)
        M = {m for m in range(1<<h) if m&63}
        for S in combinations(range(h),5):
            V = lifts(S)
            bad = {V[z] for z in one.get(edgecode(H,S),())}
            if bad:
                M = {m for m in M if (m&V[-1]) not in bad}
        self.M = sorted(M)
        self.t = {m:i for i,m in enumerate(self.M,h)}
        n = h+len(M)
        self.full = full = (1<<n)-1
        ext = full ^ ((1<<h)-1)
        R = [s|(1<<i) for i,s in enumerate(H)] + [0]*len(M)
        for i,m in enumerate(self.M,h):
            R[i] = m | ext
            for v in bits(m):
                R[v] |= 1<<i
        self.non = [ext]*n if both else None
        for S in combinations(range(h),4):
            code,V = edgecode(H,S),lifts(S)
            group = defaultdict(int)
            for i,m in enumerate(self.M,h):
                group[m&V[-1]] |= 1<<i
            for e in ((0,1) if both else (1,)):
                arr = R if e else self.non
                for a,b in two.get((code,e),()):
                    ys = group[V[b]]
                    if ys:
                        for x in bits(group[V[a]]):
                            arr[x] &= ~ys
        for i in range(h,n):
            R[i] |= 1<<i
        self.R = R
        self.C = list(combinations_with_replacement(range(h),3))
        self.ix = {c:i for i,c in enumerate(self.C)}
        nb = [list(bits(s|(1<<v))) for v,s in enumerate(H)]
        self.D = [sorted({self.ix[tuple(sorted(d))] for d in product(*(nb[v] for v in c))})
                  for c in self.C]
        self.W = [full & ~(R[a]|R[b]|R[c]) for a,b,c in self.C]

    def settle(self):
        while True:
            cache = {w:sum(1<<r for r,s in enumerate(self.R) if s&w) for w in set(self.W)}
            reply = [cache[w] for w in self.W]
            U = self.W[:]
            for i,ds in enumerate(self.D):
                for d in ds:
                    U[i] &= reply[d]
            if U==self.W:
                return
            self.W = U

def transfer(A,B,vs):
    src = [B.ix[tuple(sorted(vs[v] for v in c))] for c in A.C]
    pre = [0]*len(A.R)
    for r in range(len(B.R)):
        if r in vs:
            t = vs.index(r)
        else:
            nb = B.H[r] if r<B.h else B.M[r-B.h]
            t = A.t[sum(((nb>>v)&1)<<j for j,v in enumerate(vs))]
        pre[t] |= 1<<r
    for j,i in enumerate(src):
        B.W[i] &= sum(pre[t] for t in bits(A.W[j]))
    return src

def name_current(A):
    Bset = {m:Arena(attach(A.H,m)) for m in A.M}
    while True:
        old = A.W[:]
        for m,B in Bset.items():
            src = transfer(A,B,list(range(A.h)))
            B.settle()
            for j,i in enumerate(src):
                if not B.W[i] & (1<<A.h):
                    A.W[j] &= ~(1<<A.t[m])
        A.settle()
        if old==A.W:
            return Bset

cyc = [(1<<((v-1)%6)) | (1<<((v+1)%6)) for v in range(6)]
base = Arena(cyc)
stars = name_current(base)
alt = [(0,2,4),(1,3,5)]
assert [base.W[base.ix[c]] for c in alt]==[1<<base.t[42],1<<base.t[21]]
P = Arena(attach(attach(cyc,42),21|64),True)
transfer(base,P,list(range(6)))
for m,v in ((42,6),(21,7)):
    transfer(stars[m],P,list(range(6))+[v])
P.settle()
def totals():
    return sum(w.bit_count() for w in P.W),sum(map(bool,P.W))
print("forced eight-vertex core before naming current robber:",totals(),flush=True)
children = name_current(P)
print("after naming current robber on eight-vertex core:",totals(),flush=True)
starts = [(P.ix[c],r) for c,r in zip(alt,(6,7))]
print("forced start states remain:",[bool(P.W[i]&(1<<r)) for i,r in starts])
if not all(P.W) or any(not P.W[i]&(1<<r) for i,r in starts):
    print("Necessary condition for a four-cop example fails for the entire class.")
    raise SystemExit

# Unary existential requirements on outside vertices relative to the forced
# core: a survivor for each initial placement, and an actual neighbor reply
# for each cop move from either of the two forced winning states.
raw = []
def need(s):
    if not s&255:
        raw.append(s)
for w in P.W:
    need(w)
for i,r in starts:
    for d in P.D[i]:
        need(P.R[r]&P.W[d])
req = []
for s in sorted(set(raw),key=lambda s:(s.bit_count(),s)):
    if not any((t&s)==t for t in req):
        req.append(s)
print("requirements: raw",len(raw),"inclusion-minimal",len(req),
      "by size",dict(sorted(Counter(s.bit_count() for s in req).items())),flush=True)

# One representative per selected type is WLOG for these unary requirements:
# delete vertices except those representatives. Every requirement only sees
# the representative's mask, and deleting vertices cannot introduce a P6.
def paths(A):
    def go(p,avail):
        if len(p)==6:
            if p[0]<p[-1]:
                yield p
            return
        nb = A[p[-1]]
        for w in bits(avail&nb):
            yield from go(p+(w,),avail&~nb)
    for v in range(len(A)):
        yield from go((v,),((1<<len(A))-1)^(1<<v))

pool = sorted(set(t for s in req for t in bits(s)))
present = {t:i+1 for i,t in enumerate(pool)}
edges,forced = {},set()
top = len(pool)
started = monotonic()
with Glucose4() as sat:
    for s in req:
        sat.add_clause([present[t] for t in bits(s)])
    for a,b in combinations(pool,2):
        yes,no = (P.R[a]>>b)&1,(P.non[a]>>b)&1
        if yes and no:
            top += 1
            edges[a,b] = top
        elif yes:
            forced.add((a,b))
        elif not no:
            sat.add_clause([-present[a],-present[b]])
    sat.set_phases([-v for v in range(1,top+1)])
    cuts,models = 0,0
    while monotonic()-started < 135 and models<12000:
        sat.conf_budget(30000)
        ans = sat.solve_limited()
        if ans is None:
            continue
        if not ans:
            print("UNSAT: simultaneous required witnesses force an induced P6 at every order.",
                  "models checked",models,"lazy clauses",cuts,flush=True)
            break
        models += 1
        pos = set(sat.get_model())
        chosen = sum(1<<t for t in pool if present[t] in pos)
        for t in bits(chosen):
            sub = chosen^(1<<t)
            if all(s&sub for s in req):
                chosen = sub
        ts = list(bits(chosen))
        A = P.H[:]
        for j,b in enumerate(ts):
            m = P.M[b-8]
            for k,a in enumerate(ts[:j]):
                if (a,b) in forced or edges.get((a,b),0) in pos:
                    m |= 1<<(8+k)
            A = attach(A,m)
        bad = False
        for z,p in enumerate(paths(A)):
            bad = True
            T = sorted(ts[v-8] for v in p if v>=8)
            clause = [-present[t] for t in T]
            for pair in combinations(T,2):
                v = edges.get(pair)
                if v:
                    clause.append(-v if v in pos else v)
            sat.add_clause(clause)
            cuts += 1
            if z>=159:
                break
        if not bad:
            print("SAT: witness requirements coexist; not an evasion certificate.",
                  "models",models,"cuts",cuts,"order",len(A),
                  "outside core masks",[P.M[t-8] for t in ts],"adjacency bitsets",A,flush=True)
            break
    else:
        print("Witness feasibility unresolved at cutoff: models",models,"lazy clauses",cuts)
```
