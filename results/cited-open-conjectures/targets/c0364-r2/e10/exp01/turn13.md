```python
from itertools import combinations, combinations_with_replacement
from functools import lru_cache
from collections import Counter
from fractions import Fraction
from math import gcd, lcm
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver

# Classify ACTUAL strict-fiber dimensions. A positive-support witness
# and a dual support-exclusion certificate are both checked over Z.
start = monotonic()
P = [(i,j) for j in range(9) for i in range(9-j)]
ix = {p:k for k,p in enumerate(P)}
inside = [k for k,(i,j) in enumerate(P) if i*j*(8-i-j)]
dirs = ((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
edges,R = [],[]
for k,(i,j) in enumerate(P):
    S = [ix.get((i+x,j+y)) for x,y in dirs]
    for a in range(3):
        q,u,v = S[a],S[a-1],S[a+1]
        if None not in (q,u,v):
            row = np.zeros(45,dtype=np.int64)
            row[[k,q]],row[[u,v]] = 1,-1
            R.append(row)
            edges.append((P[k],P[q]))
R = np.array(R)
D = R[:,inside]
ALL = (1<<84)-1
ei = {frozenset(e):k for k,e in enumerate(edges)}
def edge(p,q): return ei[frozenset((p,q))]
def rot(p,s):
    i,j = p
    for _ in range(s): i,j = 8-i-j,i
    return i,j
def bits(x):
    while x:
        a = x&-x
        yield a.bit_length()-1
        x -= a
def pack(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")
def modrank(rows):
    piv = {}
    for v in rows:
        while v:
            k = v.bit_length()
            if k not in piv:
                piv[k] = v
                break
            v ^= piv[k]
    return len(piv)

star,eq,binary = [],[],[]
for k in inside:
    i,j = P[k]
    sp = [edge((i,j),(i+x,j+y)) for x,y in dirs]
    balanced = []
    for m in range(64):
        v = np.array([(m>>a)&1 for a in range(6)])
        if np.any(v@np.array(dirs)):
            binary.append([-(e+1) if b else e+1 for b,e in zip(v,sp)])
        else:
            balanced.append(sum(1<<e for b,e in zip(v,sp) if b))
    star.append((sum(1<<e for e in sp),balanced))
    for j in range(2):
        r = np.zeros(84,dtype=np.int64)
        r[sp] = np.array(dirs)[:,j]
        eq.append(r)
E = np.array(eq)
assert not np.any(E@R)
assert modrank(pack(v%2!=0) for v in E)==modrank(pack(v!=0) for v in R)==42
# im_Q(R) = ker_Q(E). The support of ANY nonnegative balanced vector
# is therefore attainable by a rational hive, up to affine functions.
walls = [sum(1<<l for l,e in enumerate(edges) if rot((j,0),s) in e)
         for s in range(3) for j in range(1,8)]
for j,w in enumerate(walls):
    f = 85+j
    a,b = [i+1 for i in bits(w)]
    binary.extend(([-f,a,b],[-a,f],[-b,f]))
absent = [[sum(w for j,w in enumerate(walls[7*s:7*s+7]) if not m>>j&1)
           for m in range(128)] for s in range(3)]
@lru_cache(maxsize=4096)
def upper(m):
    u = ALL&~(absent[0][m&127]|absent[1][(m>>7)&127]|absent[2][m>>14])
    while True:
        orig = u
        for st,ms in star:
            v = u&st
            if v and v!=st:
                t = 0
                for c in ms:
                    if c&v==c: t |= c
                u &= ~(v^t)
        if orig==u: return u

tiles = ((0,0,0),(1,1,1),(0,1,2),(1,2,0),(2,0,1))
@lru_cache(None)
def strips(j,b):
    ans = []
    def walk(i,l0,top,last,m):
        for bot,d,l in tiles:
            if bot!=b[i]: continue
            if i==0:
                if l==2: continue
                ext,left = (),l
            else:
                ext = next(((t,) for a,t,c in tiles if a==l and c==last),None)
                if ext is None: continue
                left = l0
            h = m
            if bot==2: h |= 1<<edge((i,j),(i+1,j))
            if l==2: h |= 1<<edge((i,j),(i,j+1))
            if d==2:
                if i+1==len(b): continue
                h |= 1<<edge((i+1,j),(i,j+1))
            if i+1==len(b): ans.append((top+ext,left,d,h))
            else: walk(i+1,left,top+ext,d,h)
    walk(0,0,(),None,0)
    return ans
puzzles = {}
def fill(bot,j,b,left,right,m):
    if not b:
        key = bot,right,left
        old = puzzles.get(key)
        puzzles[key] = (1,m) if old is None else (old[0]+1,old[1])
        return
    for top,l,r,dm in strips(j,b):
        assert not m&dm
        fill(bot,j+1,top,left|(l<<(7-j)),right|(r<<j),m|dm)
for bot in range(256):
    fill(bot,0,tuple((bot>>i)&1 for i in range(8)),0,0,0)
horn = []
for b,(cnt,m) in puzzles.items():
    if cnt!=1 or not m: continue
    w = np.zeros(45,dtype=np.int64)
    for s,bb in enumerate(b):
        for j in bits(bb):
            w[ix[rot((j,0),s)]] -= 1
            w[ix[rot((j+1,0),s)]] += 1
    assert np.array_equal(R[list(bits(m))].sum(axis=0),w)
    horn.append(m)
assert len(horn)==8499
# Add the 21 gap tests to the same packed incidence lookup.
inc = [0]*84
for j,w in enumerate(horn+walls):
    for i in bits(w): inc[i] |= 1<<j
look = []
for offset in range(0,84,8):
    a = [0]
    for v in inc[offset:offset+8]: a += [x|v for x in a]
    look.append(a)
HM = (1<<len(horn))-1
def hits(u,need):
    v = 0
    for a in look:
        v |= a[u&255]
        u >>= 8
    return v&need==need

# Realizable lower supports: superpose binary balanced webs whose positive
# boundary gaps lie in a subset of the target positive gaps.
N = 1<<21
low = np.zeros(N,dtype=np.uint64)
high = np.zeros(N,dtype=np.uint32)
hm = (1<<64)-1
loose = {}
sol = None
calls = models = 0
for k in range(1,7):
    for js in combinations(range(21),k):
        m = sum(1<<j for j in js)
        known = 0
        for j in js: known |= loose.get(m^(1<<j),0)
        u = upper(m)
        if known!=u:
            if sol is None or calls%256==0:
                if sol is not None: sol.delete()
                sol = Solver(name="g4",bootstrap_with=binary)
                tag = 105
                sol.set_phases(list(range(1,85)))
            calls += 1
            ass = [-(85+j) for j in range(21) if not m>>j&1]
            while known!=u:
                tag += 1
                sol.add_clause([-tag]+[i+1 for i in bits(u&~known)])
                ok = sol.solve(assumptions=ass+[tag])
                if ok:
                    v = np.array(sol.get_model()[:84])>0
                    z = pack(v)
                    assert not z&~u and z&~known and not np.any(E@v.astype(int))
                    known |= z
                    models += 1
                sol.add_clause([-tag])
                if not ok: break
        if known: loose[m] = known
        low[m],high[m] = known&hm,known>>64
sol.delete()
for j in range(21):
    t = 1<<j
    for ar in (low,high):
        b = ar.reshape(-1,2*t)
        b[:,t:] |= b[:,:t]

W = 128
MOD = 1<<W
dr = [sum(int(x)<<(W*j) for j,x in enumerate(r) if x) for r in D]
@lru_cache(maxsize=100000)
def dim(u):
    piv = {}
    for i in bits(ALL^u):
        v,h = dr[i],1
        while v:
            j = ((v&-v).bit_length()-1)//W
            x = (v>>(W*j))&(MOD-1)
            if x>=MOD//2: x -= MOD
            assert 0<abs(x)<=h<MOD//2
            if j not in piv:
                piv[j] = v,x,h
                break
            p,b,l = piv[j]
            g = gcd(b,x)
            c,d = b//g,x//g
            v,h = c*v-d*p,abs(c)*h+abs(d)*l
            if h>=MOD//2:
                import sympy as sy
                return 21-sy.Matrix(D[list(bits(ALL^u))].tolist()).rank()
    return 21-len(piv)

def integerize(v):
    f = [Fraction(float(x)).limit_denominator(10000) for x in v]
    L = lcm(*(x.denominator for x in f))
    return np.array([x.numerator*(L//x.denominator) for x in f],dtype=object)
diag = Counter()
@lru_cache(maxsize=8192)
def exact_support(u):
    original = u
    while u:
        ids = list(bits(u))
        T = E[:,ids]
        pr = linprog(np.ones(len(ids)),A_eq=T,b_eq=np.zeros(42),
                     bounds=(1,None),method="highs")
        if pr.success:
            s = integerize(pr.x)
            if min(s)>0 and not np.any(T@s):
                diag["verified positive web"] += 1
                return u
        # A nonnegative nonzero row-space vector exposes edges forced to
        # vanish in EVERY web. A floating infeasibility status is not a cut.
        du = linprog(np.zeros(42),A_ub=-T.T,b_ub=np.zeros(len(ids)),
                     A_eq=T.sum(axis=1)[None,:],b_eq=[1],
                     bounds=(None,None),method="highs")
        if not du.success: break
        y = integerize(du.x)
        c = T.T@y
        if min(c)<0 or max(c)<=0: break
        u &= ~sum(1<<i for i,x in zip(ids,c) if x>0)
        diag["verified dual exposures"] += 1
    if not u: return 0
    diag["not certified"] += 1
    return None

def cost(m):
    b = [0]+[j+1 for j in bits(m)]+[8]
    return sum((y-x)*(y-x-1)//2 for x,y in zip(b,b[1:]))
C = list(map(cost,range(128)))
rev = [int(f'{m:07b}'[::-1],2) for m in range(128)]
ps = [p for p in combinations_with_replacement(range(128),3) if p<=tuple(sorted(rev[m] for m in p))]
ps.sort(key=lambda p:(abs(5-(21-sum(C[x] for x in p))),p))
stats = Counter()
examples = {}
for no,p in enumerate(ps):
    if monotonic()-start>263: break
    d = 21-sum(C[x] for x in p)
    m = p[0]|(p[1]<<7)|(p[2]<<14)
    need = HM|(m<<len(horn))
    u = upper(m)
    if not hits(u,need):
        typ = "no strict boundary"
    else:
        l = int(low[m])|(int(high[m])<<64)
        assert not l&~u
        if hits(l,need) and dim(l)==dim(u):
            actual = dim(u)
        else:
            s = exact_support(u)
            if s is None:
                stats[d,"unresolved support"] += 1
                examples.setdefault((d,"unresolved"),p)
                continue
            assert not l&~s
            if not hits(s,need):
                stats[d,"no strict boundary"] += 1
                continue
            actual = dim(s)
        # For a strict boundary b, subtract a sufficiently small rational
        # epsilon times the witness boundary b0. Every genuine Horn margin
        # stays nonnegative, and the zero-gap constraints are preserved.
        # Adding back its hive transfers the witness support to the fiber of b.
        typ = "strict, nominal dimension" if actual==d else f"strict, actual {actual}"
        if actual!=d: examples.setdefault((d,typ),p)
    stats[d,typ] += 1
print("Canonical patterns processed:",sum(stats.values()),"/",len(ps),
      "binary web witnesses:",models,"rational support certificates:",dict(diag),
      "seconds:",round(monotonic()-start,1),flush=True)
for d in sorted({d for d,t in stats},reverse=True):
    row = {t:v for (e,t),v in stats.items() if e==d}
    if d>=0 or len(row)>1 or "no strict boundary" not in row:
        print("nominal",d,row)
print("All dimension mismatches / unresolved examples:",examples)
```
