```python
from collections import Counter, defaultdict
from functools import cache
from itertools import permutations, product
from time import monotonic
import numpy as np
from pysat.solvers import Minisat22

start = monotonic()
def geometry(n):
    adj = defaultdict(list)
    def triangle(a,b,c):
        for x,y,z in ((a,b,c),(b,c,a),(c,a,b)):
            adj[tuple(sorted((x,y)))].append(z)
    for i in range(n):
        for j in range(n-i):
            triangle((i,j),(i+1,j),(i,j+1))
            if i+j+2 <= n:
                triangle((i+1,j),(i,j+1),(i+1,j+1))
    return [(e,tuple(o)) for e,o in sorted(adj.items()) if len(o)==2]

G = geometry(4)
edges = [e for e,o in G]
ix = {e:i for i,e in enumerate(edges)}
P = [(i,j) for i in range(5) for j in range(5-i)]
V = [v for v in P if min(v)>0 and sum(v)<4]
S = np.array([[int(v in e)-int(v in o) for v in P] for e,o in G])
A = S[:,[P.index(v) for v in V]]
moves = [p for p in product(range(-3,4),repeat=3) if any(p)]
D = np.maximum(0,-np.array(moves)@A.T)
stride = int(D.max())+1
def pack(d):
    return sum(((1<<int(t))-1)<<(stride*i) for i,t in enumerate(d))
def unpack(x):
    return tuple(((x>>(stride*i))&((1<<stride)-1)).bit_count() for i in range(18))
def minimal(rows):
    a = []
    for x in sorted(set(rows),key=lambda x:(x.bit_count(),x)):
        if not any((y&x)==y for y in a):
            a.append(x)
    return a
req = [[0],[],[],[]]
for j in sorted(range(len(moves)),key=lambda j:(sum(map(abs,moves[j])),moves[j])):
    x = pack(D[j])
    for k in (3,2,1):
        req[k] = minimal(req[k]+[y|x for y in req[k-1]])
four = sorted(map(unpack,req[3]),key=lambda d:(sum(t>0 for t in d),sum(d),d))
assert len(four)==220

INF = 10**6
eq = [defaultdict(int) for _ in edges]
gt = [defaultdict(int) for _ in edges]
for j,d in enumerate(four):
    for i,t in enumerate(d):
        eq[i][t] |= 1<<j
        for c in range(t):
            gt[i][c] |= 1<<j
def maximal(u,processed):
    once = twice = 0
    finite = [(i,c) for i,c in enumerate(u) if c!=INF]
    for i,c in finite:
        b = gt[i][c]
        twice |= once&b
        once |= b
    unique = processed&once&~twice
    return all(unique&eq[i][c+1] for i,c in finite)
boxes = {(INF,)*18}
for j,d in enumerate(four):
    supp = [(i,t) for i,t in enumerate(d) if t]
    nxt = set()
    for u in boxes:
        if any(u[i]<t for i,t in supp):
            nxt.add(u)
        else:
            for i,t in supp:
                w = u[:i]+(t-1,)+u[i+1:]
                if w not in nxt and maximal(w,(1<<(j+1))-1):
                    nxt.add(w)
    boxes = nxt

# A hypothetical uncovered anchor avoids every four-hive requirement
# AND exceeds a finite cap in every box. Threshold encoding has no
# height cutoff: its last bin includes every larger integer.
mx = max(map(max,four))
def ge(i,t): return 1+i*mx+t-1
with Minisat22() as sat:
    for i in range(18):
        for t in range(2,mx+1):
            sat.add_clause([-ge(i,t),ge(i,t-1)])
    for d in four:
        sat.add_clause([-ge(i,t) for i,t in enumerate(d) if t])
    for u in boxes:
        sat.add_clause([ge(i,c+1) for i,c in enumerate(u) if c!=INF])
    assert not sat.solve()
print("independent coverage SAT: UNSAT;",len(boxes),"boxes",flush=True)

def perm(v,p):
    b = (*v,4-sum(v))
    return (b[p[0]],b[p[1]])
actions = [[ix[tuple(sorted(perm(v,p) for v in e))] for e in edges]
           for p in permutations(range(3))]
def canon(u): return min(tuple(u[i] for i in a) for a in actions)
ids = []
for v in V:
    ds = [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
    h = [ix[tuple(sorted((v,(v[0]+x,v[1]+y))))] for x,y in ds]
    for i,j in permutations((0,2,4),2):
        x,y,z,w = h[i],h[(j+3)%6],h[(i+3)%6],h[j]
        assert np.array_equal(S[x]+S[y],S[z]+S[w])
        ids.append((x,y,z,w))
def tighten(u):
    a = list(u)
    while True:
        old = a[:]
        for x,y,z,w in ids:
            a[x] = min(a[x],a[z]+a[w])
            a[y] = min(a[y],a[z]+a[w])
        if old==a: return canon(a)
tight = sorted({tighten(u) for u in {canon(u) for u in boxes}})
assert len(tight)==866

@cache
def cuts(widths,target):
    if target<0 or target>sum(widths): return ()
    if not widths: return ((),)
    return tuple((v,)+r
                 for v in range(max(0,target-sum(widths[1:])),min(widths[0],target)+1)
                 for r in cuts(widths[1:],target-v))

class Lift:
    def __init__(self,k):
        n = 4*k
        slots = {}
        for s,(a,b) in enumerate(edges):
            line = [tuple((k-t)*x+t*y for x,y in zip(a,b)) for t in range(k+1)]
            for p,q in zip(line,line[1:]): slots[tuple(sorted((p,q)))]=s
        @cache
        def coeff(v):
            i,x = divmod(v[0],k)
            j,y = divmod(v[1],k)
            weights = (((i,j),k-x-y),((i+1,j),x),((i,j+1),y)) if x+y<=k else (
                ((i+1,j),k-y),((i,j+1),k-x),((i+1,j+1),x+y-k))
            c = np.zeros(len(P),dtype=int)
            for p,t in weights:
                if t: c[P.index(p)]=t
            assert c.sum()==k
            return c
        g = geometry(n)
        self.slot = np.array([slots.get(e,18) for e,o in g])
        zero = np.zeros(len(P),dtype=int)
        for (e,o),s in zip(g,self.slot):
            row = coeff(e[0])+coeff(e[1])-coeff(o[0])-coeff(o[1])
            assert np.array_equal(row,zero if s==18 else S[s])
        vi = {v:i+1 for i,v in enumerate((a,b) for a in range(1,n) for b in range(1,n-a))}
        self.n = 1+len(vi)
        self.r = np.array([[vi.get(v,0) for v in o+e] for e,o in g])
        self.peak = 0

    def demands(self,u):
        caps = np.array((*u,0))[self.slot]
        keep = caps!=INF
        a,b,c,d = self.r[keep].T
        n = self.n
        dst = np.concatenate((a*n+c,a*n+d,b*n+c,b*n+d))
        src = np.concatenate((d*n+b,c*n+b,d*n+a,c*n+a))
        rhs = np.tile(caps[keep],4)

        # Only derive provable bounds here. Enumeration is by a separate
        # Boolean encoding of the ORIGINAL four-term rhombus inequalities.
        B = 2**27
        M = np.full((n,n),B,dtype=np.int64)
        np.fill_diagonal(M,0)
        flat = M.ravel()
        while True:
            z = flat[src]+rhs
            if np.all(z>=flat[dst]): break
            np.minimum.at(flat,dst,z)
            for j in range(n):
                np.minimum(M,M[:,j:j+1]+M[j:j+1,:],out=M)
        assert np.max(M[:,0])<B and np.max(M[0,:])<B
        lo,hi = -M[0,:],M[:,0]
        widths = list(map(int,hi-lo))
        offsets = list(map(int,np.cumsum([0]+widths[:-1])))
        N = sum(widths)
        self.peak = max(self.peak,N)
        ans = []
        with Minisat22() as sat:
            if N: sat.add_clause([N,-N])
            for o,w in zip(offsets,widths):
                for v in range(2,w+1):
                    sat.add_clause([-(o+v),o+v-1])
            for row,cap in zip(self.r[keep],caps[keep]):
                vs = []
                base = 0
                for v,sg in zip(row,(1,1,-1,-1)):
                    base += int(lo[v] if sg==1 else -hi[v])
                    if widths[v]: vs.append((v,sg))
                ws = tuple(widths[v] for v,sg in vs)
                budget = int(cap)-base
                assert budget>=0
                for ts in cuts(ws,budget+1):
                    sat.add_clause([-(offsets[v]+t) if sg==1 else offsets[v]+widths[v]-t+1
                                    for (v,sg),t in zip(vs,ts) if t])
            while sat.solve():
                model = sat.get_model() or []
                assert len(model)==N
                bits = {x for x in model if x>0}
                X = lo+np.array([sum(o+j in bits for j in range(1,w+1))
                                 for o,w in zip(offsets,widths)])
                i,j,p,q = self.r.T
                demand = X[i]+X[j]-X[p]-X[q]
                assert np.all(demand[keep]<=caps[keep])
                ans.append(np.maximum(0,[demand[self.slot==s].max() for s in range(18)]))
                sat.add_clause([-x for x in model])
        return np.array(ans)

L = [Lift(k) for k in (1,2,3)]
print("symbolic subdivision identities verified at scales 1, 2, 3",flush=True)
basehist = Counter()
hist = Counter()
forced = []
order = [527,560]+[i for i in range(len(tight)) if i not in (527,560)]
for batch in range(30):
    for i in order[len(order)*batch//30:len(order)*(batch+1)//30]:
        u = tight[i]
        base = L[0].demands(u)
        basehist[len(base)] += 1
        if len(base)!=3:
            assert len(base)<3
            continue
        t = base.max(axis=0)
        pair = []
        for lift in L[1:]:
            ds = lift.demands(u)
            lower = int(np.all(ds<=t,axis=1).sum())
            upper = len(ds)
            assert lower==upper
            pair.append(upper)
        hist[tuple(pair)] += 1
        if pair==[5,7]:
            assert np.array_equal(S[14]+S[16],S[9]+S[13])
            assert t[14]+t[16]>u[9]+u[13]
            forced.append((i,int(t[14]+t[16]),int(u[9]+u[13])))
    if batch in (0,9,19,29):
        print("batch",batch+1,"matched (L2,L3) intervals:",dict(hist),
              "seconds",round(monotonic()-start,1),flush=True)
print("base-count histogram:",dict(basehist))
print("forced-five id / required lower / contradictory upper:",forced)
print("maximum Boolean variables at each rank:",[l.peak for l in L])
assert basehist=={1:76,2:30,3:760} and hist=={(5,7):2,(6,10):758}
```
