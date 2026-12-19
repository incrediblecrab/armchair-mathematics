```python
from itertools import combinations as cb, combinations_with_replacement as cwr, permutations, product
from collections import defaultdict, Counter
from time import monotonic
from pysat.solvers import Solver
import numpy as np

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def union(xs):
    a = 0
    for x in xs:
        a |= x
    return a

def add(g,m):
    assert 0 <= m < 1<<len(g)
    return tuple(a | (((m>>v)&1)<<len(g)) for v,a in enumerate(g)) + (m,)

def paths(g, length=6):
    def grow(p, blocked):
        if len(p)==length:
            if p[0]<p[-1]:
                yield p
            return
        v = p[-1]
        for w in bits(g[v]&~blocked):
            yield from grow(p+(w,),blocked | g[v] | (1<<w))
    for v in range(len(g)):
        yield from grow((v,),1<<v)

cycle = tuple(1<<((v+1)%6) | 1<<((v-1)%6) for v in range(6))
g = add(add(cycle,42),21|64)
M = [m for m in range(256) if m&63 and next(paths(add(g,m)),None) is None]
assert len(M)==168
def key(g,s):
    return sum(((g[v]>>w)&1)<<i for i,(v,w) in enumerate(cb(s,2)))
def lift(a,s):
    return sum(1<<s[i] for i in bits(a))

bad = [defaultdict(lambda:defaultdict(set)) for _ in range(2)]
for p in permutations(range(6)):
    if p[0]>p[-1]:
        continue
    h = [0]*6
    for v,w in zip(p,p[1:]):
        h[v] |= 1<<w
        h[w] |= 1<<v
    bad[h[5]>>4&1][key(h,range(4))][h[4]&15].add(h[5]&15)

def relation(edge):
    out = [(1<<len(M))-1]*len(M)
    for s in cb(range(8),4):
        pat = lift(15,s)
        groups = defaultdict(int)
        for i,m in enumerate(M):
            groups[m&pat] |= 1<<i
        for a,B in bad[edge].get(key(g,s),{}).items():
            f = union(groups[lift(b,s)] for b in B)
            for i in bits(groups[lift(a,s)]):
                out[i] &= ~f
    return out

E,F = relation(1),relation(0)
cl = [m | (1<<i) for i,m in enumerate(g)]
adj = cl.copy()
for i,m in enumerate(M):
    adj.append(m | (E[i]<<8) | (1<<(8+i)))
    for v in bits(m):
        adj[v] |= 1<<(8+i)

C = list(cwr(range(8),3))
ix = {c:i for i,c in enumerate(C)}
moves = [sorted({ix[tuple(sorted(d))] for d in product(*(bits(cl[v]) for v in c))}) for c in C]
profiles = cl+M
T0 = [sum(1<<j for j,m in enumerate(profiles) if not m&union(1<<v for v in c)) for c in C]
targets = [(ix[(0,2,4)],6),(ix[(1,3,5)],7)]
assert sum(t.bit_count() for t in T0)==2728

def restricted(chosen):
    active = 255 | (chosen<<8)
    T = [t&active for t in T0]
    hist = []
    while True:
        hist.append(sum(t.bit_count() for t in T))
        if not all(T[i]>>r&1 for i,r in targets):
            return False,hist
        pred = [union(adj[j] for j in bits(t)) for t in T]
        N = T.copy()
        for i,ds in enumerate(moves):
            for d in ds:
                N[i] &= pred[d]
                if not N[i]:
                    break
        if N==T:
            return True,hist
        T = N

def explicit(chosen):
    inds = list(bits(chosen))
    h = g
    for j,i in enumerate(inds):
        m = M[i] | sum(1<<(8+k) for k,t in enumerate(inds[:j]) if E[i]>>t&1)
        h = add(h,m)
    return h,inds

def unrestricted(h,k):
    n = len(h)
    assert n<=64
    hood = [m | (1<<v) for v,m in enumerate(h)]
    a = np.array(hood,dtype=np.uint64)
    safe = np.full((n,)*k,np.uint64((1<<n)-1))
    for j in range(k):
        shape = [1]*k
        shape[j] = n
        safe &= ~a.reshape(shape)
    chunks = []
    for off in range(0,n,8):
        tab = [0]*256
        for v in range(1,256):
            b = v & -v
            idx = off+b.bit_length()-1
            tab[v] = tab[v^b] | (hood[idx] if idx<n else 0)
        chunks.append(np.array(tab,dtype=np.uint64))
    tri = tuple(np.array(t) for t in zip(*cwr(range(n),k)))
    hist = []
    T = safe
    while True:
        counts = T[tri].tolist()
        hist.append((sum(map(int.bit_count,counts)),sum(map(bool,counts))))
        pred = np.zeros_like(T)
        for j,tab in enumerate(chunks):
            pred |= tab[((T>>(8*j))&255).astype(np.intp)]
        for axis in range(k):
            inrows = np.moveaxis(pred,axis,0)
            outrows = np.empty_like(inrows)
            for v,m in enumerate(hood):
                outrows[v] = np.bitwise_and.reduce(inrows[list(bits(m))],axis=0)
            pred = np.moveaxis(outrows,0,axis)
        nxt = T & pred
        if np.array_equal(nxt,T):
            return hist
        T = nxt

# A SAT model selects outside types and a postfixed robber strategy against
# all seed-cop moves. On selected types put EVERY pairwise permissible edge.
# Six-vertex induced paths found on that single graph give sound selection cuts.
t0 = monotonic()
L = len(M)
with Solver(name="g4") as S:
    clique = L+1
    top = clique
    incompatible = forced_nonedge = 0
    for i in range(L):
        for j in bits(((1<<i)-1)&~E[i]):
            if F[i]>>j&1:
                S.add_clause([-clique,-1-i,-1-j])
                forced_nonedge += 1
            else:
                S.add_clause([-1-i,-1-j])
                incompatible += 1
    state = []
    for t in T0:
        row = {}
        for j in bits(t):
            top += 1
            row[j] = top
            if j>=8:
                S.add_clause([-top,1+j-8])
        state.append(row)
    for i,r in targets:
        S.add_clause([state[i][r]])
    incoming = [[] for _ in C]
    for i,ds in enumerate(moves):
        for d in ds:
            incoming[d].append(i)
    for d,cs in enumerate(incoming):
        cache = {}
        for i in cs:
            for j,s in state[i].items():
                q = adj[j]&T0[d]
                if q not in cache:
                    top += 1
                    cache[q] = top
                    S.add_clause([-top]+[state[d][k] for k in bits(q)])
                S.add_clause([-s,cache[q]])
    print("outside types",L,"impossible pairs",incompatible,"nonedge-only pairs",forced_nonedge,
          "SAT vars",top,"clauses",S.nof_clauses(),flush=True)
    for mode in ("clique","all permissible edges"):
        cuts = Counter()
        for iteration in range(1001):
            if monotonic()-t0 > 210:
                print(mode,"time cutoff","cuts",dict(cuts),flush=True)
                break
            S.set_phases([-i for i in range(1,L+1)])
            S.conf_budget(30000)
            sat = S.solve_limited(assumptions=[clique if mode=="clique" else -clique])
            if sat is not True:
                print(mode,"UNSAT" if sat is False else "conflict cutoff","iteration",iteration,
                      "path cuts",dict(cuts),"seconds",round(monotonic()-t0,2),flush=True)
                break
            positive = set(S.get_model())
            chosen = sum(1<<i for i in range(L) if i+1 in positive)
            initial = chosen.bit_count()
            assert restricted(chosen)[0]
            for i in tuple(bits(chosen)):
                if restricted(chosen^(1<<i))[0]:
                    chosen ^= 1<<i
            h,inds = explicit(chosen)
            conflicts = set()
            for p in paths(h):
                a = tuple(sorted(inds[v-8] for v in p if v>=8))
                assert len(a)>=3
                conflicts.add(a)
                if len(conflicts)==256:
                    break
            if conflicts:
                assert mode!="clique"
                for a in conflicts:
                    cuts[len(a)] += 1
                    S.add_clause([-1-i for i in a])
                if iteration<3 or iteration%100==0:
                    print(mode,"iteration",iteration,"selected",initial,"shrank to",len(inds),
                          "added cuts",len(conflicts),flush=True)
                continue
            print(mode,"REALIZATION","iteration",iteration,"cuts",dict(cuts),
                  "outside masks",[M[i] for i in inds],"adjacency",h,"P6 count",0,
                  "restricted target game",restricted(chosen),"seconds",round(monotonic()-t0,2),flush=True)
            nh = [m | (1<<i) for i,m in enumerate(h)]
            dom = next((c for c in cwr(range(len(h)),3) if union(nh[i] for i in c)==(1<<len(h))-1),None)
            print("dominating triple",dom,flush=True)
            if len(h)<=64:
                for k in (2,3):
                    hist = unrestricted(h,k)
                    print("unrestricted",k,"(states,openings) by round",hist,flush=True)
                    if hist[-1][1]==0:
                        if k==2:
                            print("unrestricted 1",unrestricted(h,1),flush=True)
                        break
            break
```
