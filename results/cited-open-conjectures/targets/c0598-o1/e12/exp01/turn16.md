```python
from itertools import permutations, combinations, combinations_with_replacement
from collections import Counter
from functools import lru_cache
from time import monotonic
import numpy as np
import networkx as nx
from pysat.solvers import Solver

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def img(m,p):
    return sum(1<<p[j] for j in bits(m))

def key(g,s):
    return sum((g[i]>>j&1)<<l for l,(i,j) in enumerate(combinations(s,2)))

f = {}
for p in permutations(range(6)):
    g = [0]*6
    for i,j in zip(p,p[1:]):
        g[i] |= 1<<j
        g[j] |= 1<<i
    f.setdefault(key(g,range(4)),set()).add((g[4]&15,g[5]&15,g[4]>>5&1))

D = (1,2,4,8,15)
base = tuple(sum(1<<(i^j) for j in D) for i in range(16))
PP = []
for ar in permutations(D):
    p = [0]
    for j in ar[:4]:
        p += [i^j for i in p]
    PP.extend([[j^r for j in p] for r in range(16)])
T = sorted({img(t,p) for p in PP for t in (6375,15615,65535)})
n = len(T)
ix = {t:i for i,t in enumerate(T)}
auts = [[ix[img(t,p)] for t in T] for p in PP]
U = (1<<n)-1

def add(g,t):
    return tuple(m|((t>>j&1)<<len(g)) for j,m in enumerate(g))+(t,)

def cols(T,n):
    return [sum(1<<i for i,t in enumerate(T) if t>>j&1) for j in range(n)]

def groups(s,on,U):
    g = [U]
    for j in s:
        g = [u&~on[j] for u in g]+[u&on[j] for u in g]
    return g

def limit(g,on,U,E,Z,subs):
    for s in subs:
        if (F:=f.get(key(g,s))):
            a = groups(s,on,U)
            for u,w,e in F:
                if a[w]:
                    R,m = (E if e else Z),~a[w]
                    for i in bits(a[u]):
                        R[i] &= m

@lru_cache(None)
def pm(ds):
    return tuple(m for m in range(8) if sorted([d+(m>>i&1) for i,d in enumerate(ds)]
                                               +[m.bit_count()])==[1,2,2,3])

def peel(g,on,Z,active):
    N = [m|1<<j for j,m in enumerate(g)]
    full = (1<<len(g))-1
    marked,prom = set(),set()
    for k in (2,3,4,5,6):
        for s in combinations(range(len(g)),k):
            h = sum(1<<j for j in s)
            ds = tuple((g[j]&h).bit_count() for j in s)
            sd = sorted(ds)
            tr = active
            if k==6:
                if sd!=[2]*6 or any(g[s[0]]&g[j]&h for j in bits(g[s[0]]&h)):
                    continue
            if k==4 and sd!=[1,2,2,3]:
                continue
            if k==5:
                if sd!=[1,1,2,2,2]:
                    continue
                i,j = (j for j,d in zip(s,ds) if d==1)
                if g[i]>>j&1:
                    continue
                for j,d in zip(s,ds):
                    tr &= on[j] if d==1 else ~on[j]
            old,c = full,active
            for j in s:
                old &= ~N[j]
                c &= ~on[j]
            if k in (3,4,6) and not old:
                marked.add(c)
            if k in (4,6):
                continue
            if k==3:
                tr = 0
                masks = pm(ds)
                if masks:
                    a = groups(s,on,active)
                    for m in masks:
                        tr |= a[m]
            for j in bits(old):
                tr &= on[j]
            if tr:
                prom.add((tr,c))
    p = active
    while True:
        if any(not c&p for c in marked):
            return None
        bad = 0
        for tr,c in prom:
            for i in bits(tr&p&~bad):
                if not Z[i]&c&p:
                    bad |= 1<<i
        if not bad:
            return p
        p &= ~bad

start = monotonic()
on = cols(T,16)
E,Z = [U]*n,[U]*n
limit(base,on,U,E,Z,combinations(range(16),4))
reps = [ix[t] for t in (6375,15615,65535)]
while True:
    e1,z1 = E.copy(),Z.copy()
    for i in reps:
        q = Z[i]|(E[i]<<n)
        e = [((a|(a<<n))&q) for a in E]*2
        z = [((a|(a<<n))&q) for a in Z]*2
        g = add(base,T[i])
        oo = [m|(m<<n) for m in on]+[U<<n]
        limit(g,oo,q,e,z,(s+(16,) for s in combinations(range(16),3)))
        keep = peel(g,oo,z,q)
        assert keep is not None
        for j,p in {a[i]:a for a in auts}.items():
            e1[j] &= img(keep>>n,p)
            z1[j] &= img(keep&U,p)
    for rel in (e1,z1):
        for i in range(n):
            for j in bits(U&~rel[i]):
                rel[j] &= ~(1<<i)
    if E==e1 and Z==z1:
        break
    E,Z = e1,z1
assert (sum(m.bit_count() for m in E),sum(m.bit_count() for m in Z))==(3801,3001)
for i in reps:
    print('type',T[i],'forced edge/nonedge, ambiguous, self signs',
          (E[i]&~Z[i]).bit_count(),(Z[i]&~E[i]).bit_count(),
          (E[i]&Z[i]).bit_count(),((E[i]>>i)&1,(Z[i]>>i)&1))

# Distinct coexisting types must form a clique. Store maximal cliques
# up to the exact affine symmetry group, without a bound on multiplicity.
K = nx.Graph()
K.add_nodes_from(range(n))
for i in range(n):
    K.add_edges_from((i,j) for j in bits((E[i]|Z[i]) & ((1<<i)-1)))
done = set()
repsK = []
for cli in nx.find_cliques(K):
    h = sum(1<<j for j in cli)
    if h not in done:
        orb = {img(h,a) for a in auts}
        repsK.append((min(orb),len(orb)))
        done.update(orb)
print('maximal compatible profiles',
      Counter(h.bit_count() for h in done),'orbit reps',
      Counter(h.bit_count() for h,_ in repsK),flush=True)

def paths(g,early):
    full = (1<<len(g))-1
    counts,H = [0]*7,set()
    def dfs(s,x,free,p,used):
        k = len(p)
        counts[k] += 1
        if k==6:
            return p
        if not early and k>=3:
            for j in bits(g[s]&g[x]&~used):
                if not g[j] & (used^(1<<s)^(1<<x)):
                    H.add(used|1<<j)
        for j in bits(free&g[x]):
            r = dfs(s,j,free&~g[x],p+(j,),used|1<<j)
            if early and r:
                return r
    for s in range(len(g)):
        r = dfs(s,s,full^(1<<s),(s,),1<<s)
        if early and r:
            return r
    return None if early else (counts[1:],H)

def audit(g,H):
    n = len(g)
    N = [m|1<<i for i,m in enumerate(g)]
    full = (1<<n)-1
    hist = Counter()
    for v in range(n):
        live = full^N[v]
        for a in range(n):
            safe = live&~N[a]
            s = 0
            for h in H:
                if not h&~safe:
                    s |= h
            f = seen = s
            for d in range(5):
                hist[d] += f.bit_count()
                adj = 0
                for j in bits(f):
                    adj |= g[j]
                f = live & adj & ~seen
                seen |= f
            assert not f
            hist[-1] += (live&~seen).bit_count()
    return hist

def game(g,k):
    n = len(g)
    N = [m|1<<i for i,m in enumerate(g)]
    axes = np.ix_(*([np.array(N,dtype=np.uint64)]*k))
    full = (1<<n)-1
    W = np.full((n,)*k,full,dtype=np.uint64)
    for a in axes:
        W &= ~a
    pos = tuple(np.array(list(combinations_with_replacement(range(n),k))).T)
    bc = np.array([j.bit_count() for j in range(256)],dtype=np.uint8)
    seq = []
    while True:
        seq.append(int(bc[W[pos].view(np.uint8)].sum()))
        q = np.zeros_like(W)
        for i in range(n):
            q |= np.where(W & np.uint64(1<<i),np.uint64(N[i]),np.uint64(0))
        for ax in range(k):
            v = np.moveaxis(q,ax,0)
            q = np.moveaxis(np.stack([np.bitwise_and.reduce(v[list(bits(m))],axis=0)
                                      for m in N]),0,ax)
        z = W&q
        if np.array_equal(W,z):
            return seq,int(np.count_nonzero(W[pos])),len(W[pos])
        W = z

def realize(h,cap=3000):
    orig = list(bits(h))
    g = base
    var = {}
    fixed = {}
    for j,q in enumerate(orig):
        for i,u in enumerate(orig[:j]):
            ed,no = E[q]>>u&1,Z[q]>>u&1
            if ed and no:
                var[16+i,16+j] = len(var)+1
            else:
                fixed[16+i,16+j] = ed
    with Solver(name='g3') as so:
        if var:
            so.add_clause([len(var),-len(var)])
        for step in range(cap):
            if not so.solve():
                return None,len(var),step
            pos = {j for j in so.get_model() if j>0}
            g = base
            for j,q in enumerate(orig):
                t = T[q]
                for i in range(j):
                    ij = 16+i,16+j
                    if fixed.get(ij) or var.get(ij) in pos:
                        t |= 1<<(16+i)
                g = add(g,t)
            path = paths(g,True)
            if not path:
                return g,len(var),step
            clause = []
            for i,j in combinations(sorted(path),2):
                if (y:=var.get((i,j))):
                    clause.append(-y if y in pos else y)
            so.add_clause(clause)
    return None,len(var),-1

P = [13971,14691,22185,22950,25401,26010,27285,27849,30651,37686,38250,
     39525,40134,42585,43350,47991,50844,51564,56814,61149]
P = sum(1<<ix[t] for t in P)
print('turn-15 joint profile lies in',sum(not P&~h for h in done),
      'maximal profiles',flush=True)
cases = [('turn15',P)] + [('maximal sans universal',h&~(1<<ix[65535]))
                            for h,_ in sorted(repsK,key=lambda q:-q[0].bit_count())]
best = None
for name,h in cases:
    g,var,steps = realize(h)
    print(name,'types',h.bit_count(),'undetermined edges',var,'P6 clauses',steps,
          'realized',g is not None,flush=True)
    if g is not None and (best is None or monotonic()-start<180):
        pc,H = paths(g,False)
        hist = audit(g,H)
        print('  actual oriented paths',pc,'hole lengths',Counter(h.bit_count() for h in H),
              'exact all-guard distances',sorted(hist.items()),flush=True)
        if best is None or hist[-1]<best[0]:
            best = (hist[-1],g,h)
    if monotonic()-start>200:
        print('remaining realization cases not run',flush=True)
        break
if best:
    _,g,h = best
    print('best concrete completion: base plus earlier-neighbor masks',
          [g[j]&((1<<j)-1) for j in range(16,len(g))],flush=True)
    for k in (2,3):
        print('exact',k,'cop game',game(g,k),flush=True)
print('elapsed',round(monotonic()-start,1),flush=True)
```
