```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
from functools import lru_cache
import random, time
import numpy as np
from pysat.solvers import Solver

# Motif x = (four rim lengths, four hub-spoke lengths, four boundary-spoke
# lengths, common boundary-edge length). Every path has private interiors.
p, m = 4, 3
rng = random.Random(190241)
start = time.monotonic()

def skeleton(d, m):
    n = 4*m
    E = []
    for i in range(n):
        j = (i+1) % n
        E.append((3*i+1, 3*j+1, 12))
        for layer, phase, hub in [(0,i%4,3*n), (2,(i-d)%4,3*n+1)]:
            E.extend([(3*i+layer, 3*j+layer, phase),
                      (hub, 3*i+layer, 4+phase),
                      (3*i+layer, 3*i+1, 8+phase)])
    return 3*n+2, E

def short_cycle_forms(d):
    N,E = skeleton(d,m)
    adj = [[] for _ in range(N)]
    for a,b,q in E:
        adj[a].append((b,q))
        adj[b].append((a,q))
    forms = set()
    for a in range(N):
        def visit(v, used, terms):
            for w,q in adj[v]:
                if w == a and len(terms) >= 2:
                    forms.add(tuple(sorted(terms+(q,))))
                elif w > a and w not in used and len(terms) < 4:
                    visit(w, used|{w}, terms+(q,))
        visit(a,{a},())
    return forms

forms = sorted(short_cycle_forms(0) | short_cycle_forms(1))

def motif():
    x = [1 + (rng.random() < rng.choice((.2,.4,.6))) for _ in range(12)]
    x.append(rng.choice((1,1,1,2,2,3)))
    while True:
        bad = [f for f in forms if (v := sum(x[q] for q in f)) < 7 and v%2]
        if not bad:
            return tuple(x)
        options = [q for q in rng.choice(bad) if q != 12]
        q = max(options, key=lambda a: rng.random() *
                (1+sum(a in f for f in bad))**.8 / x[a])
        x[q] += 2

def nonbip(x):
    N,E = skeleton(1,m)
    adj = [[] for _ in range(N)]
    for a,b,q in E:
        adj[a].append((b,x[q]%2))
        adj[b].append((a,x[q]%2))
    col, stack = {0:0}, [0]
    while stack:
        a = stack.pop()
        for b,s in adj[a]:
            v = col[a]^s
            if b in col:
                if col[b] != v: return True
            else:
                col[b] = v
                stack.append(b)
    return False

# Exact homomorphism tests, compressing each subdivided path to its
# exact endpoint relation. C7 -> C5 -> KG(5,2).
@lru_cache(None)
def relation(target, length):
    if target in (5,7):
        adj = [{(a-1)%target,(a+1)%target} for a in range(target)]
    else:
        sets = list(map(set,combinations(range(5),2)))
        adj = [{j for j,t in enumerate(sets) if not s&t} for s in sets]
    rows = [{a} for a in range(len(adj))]
    for _ in range(length):
        rows = [set().union(*(adj[a] for a in row)) for row in rows]
    return tuple(tuple(sorted(row)) for row in rows)

def maps_to(x,d,target):
    N,E = skeleton(d,m)
    t = target
    def var(v,c): return 1+v*t+c
    with Solver(name='g3') as S:
        for v in range(N):
            vs = [var(v,c) for c in range(t)]
            S.add_clause(vs)
            for a,b in combinations(vs,2):
                S.add_clause([-a,-b])
        S.add_clause([var(N-2,0)])  # all three targets are vertex-transitive
        for a,b,q in E:
            for c,row in enumerate(relation(target,x[q])):
                if len(row) < t:
                    S.add_clause([-var(a,c)]+[var(b,e) for e in row])
        if not S.solve(): return False
        pos = set(S.get_model())
        colors = [next(c for c in range(t) if var(v,c) in pos) for v in range(N)]
        assert all(colors[b] in relation(target,x[q])[colors[a]] for a,b,q in E)
        return True

def rank(x,d):
    for i,t in enumerate((7,5,10)):
        if maps_to(x,d,t): return i
    return 3

# Joint 8-state max-plus transfer, with integer weights one everywhere.
bits = np.array([[(v>>i)&1 for i in range(3)] for v in range(8)])
NEG = -10**8
def mm(A,B):
    a,b = A[:,:,None], B[None,:,:]
    return np.where((a==NEG)|(b==NEG),NEG,a+b).max(axis=1)
eye = np.full((8,8),NEG,dtype=np.int64)
np.fill_diagonal(eye,0)

def path(L,a,b):
    if L == 1: return np.where((a*b)!=0,NEG,0)
    return np.maximum(0,(L-a-b)//2)

def mwis(x,d):
    best = 0
    for hu in range(2):
        for hl in range(2):
            P = eye.copy()
            for i in range(4):
                j=(i-d)%4
                u,b,l=bits.T
                col = (bits.sum(axis=1) + path(x[4+i],hu,u) +
                       path(x[4+j],hl,l) + path(x[8+i],u,b) + path(x[8+j],l,b))
                T = col[:,None] + sum(path(L,a[:,None],a[None,:])
                                      for L,a in [(x[i],u),(x[12],b),(x[j],l)])
                T[T<0]=NEG
                P=mm(P,T)
            R, Q, e = eye.copy(), P, m
            while e:
                if e&1: R=mm(R,Q)
                e//=2
                if e: Q=mm(Q,Q)
            best=max(best,int(R.diagonal().max())+hu+hl)
    N,E=skeleton(d,m)
    return N+sum(x[q]-1 for a,b,q in E),best

seen=set()
counts=Counter()
records=[]
while len(records)<450 and time.monotonic()-start<210:
    x=motif()
    if x in seen or not nonbip(x) or 3 not in x[:12]: continue
    seen.add(x)
    a,b=rank(x,0),rank(x,1)
    w,A0=mwis(x,0)
    _,A1=mwis(x,1)
    counts[a,b]+=1
    records.append((b,b-a,Fraction(w,A1),Fraction(w,A1)-Fraction(w,A0),
                    x,a,w,A0,A1))
print("p,m =",p,m,"; eligible nonbipartite motifs =",len(records))
print("rows unshifted, cols shifted; classes 0=C7, 1=C5 not C7,",
      "2=Petersen not C5, 3=no (5:2):",sorted(counts.items()))
print("top motifs: (r;h;t;boundary), classes d=0,1, unit W,A0,A1")
for b,delta,ratio,gain,x,a,w,A0,A1 in sorted(records,reverse=True)[:12]:
    print(x[:4],x[4:8],x[8:12],x[12],":",a,b,w,A0,A1)
if records:
    best=max(records,key=lambda z:z[2])
    gain=max(records,key=lambda z:z[3])
    print("best shifted unit ratio",best[2],"largest shift gain",gain[3],
          "at",gain[4],"W,A0,A1",gain[6:])
```
