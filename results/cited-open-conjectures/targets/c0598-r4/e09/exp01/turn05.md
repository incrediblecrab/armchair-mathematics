```python
from itertools import combinations
from collections import Counter
import networkx as nx
import numpy as np
from pysat.solvers import Solver

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def add(A,m):
    return [s | (((m>>i)&1)<<len(A)) for i,s in enumerate(A)] + [m]

def comps(A,m):
    while m:
        f = c = m & -m
        while f:
            s = 0
            for i in bits(f):
                s |= A[i]
            f = s & m & ~c
            c |= f
        yield c
        m ^= c

def paths(A,k,first=False):
    def dfs(i,r,d):
        opts = A[i]&r
        if d==1:
            return opts.bit_count()
        t = 0
        for j in bits(opts):
            t += dfs(j,r&~A[i],d-1)
            if first and t:
                break
        return t
    t = 0
    for i in range(len(A)):
        t += dfs(i,((1<<len(A))-1)^(1<<i),k-1)
        if first and t:
            return 1
    assert t%2==0
    return t//2

def makeclauses(A):
    out = []
    for k in (4,5):
        for S in combinations(range(len(A)),k):
            u = sum(1<<j for j in S)
            d = [(A[j]&u).bit_count() for j in S]
            if max(d)>2 or sum(d) not in ((6,) if k==4 else (6,8)):
                continue
            ends = [[i for i in bits(c) if (A[i]&c).bit_count()<=1] for c in comps(A,u)]
            if not all(ends):
                continue
            P = []
            if len(ends)==1:
                P = [1<<i for i in ends[0]]
            elif len(ends)==2 and k==5:
                P = [(1<<i)|(1<<j) for i in ends[0] for j in ends[1]]
            if P:
                out.append((u,S,P))
    return out

def game(G,h,k=2):
    n = len(G)
    H = (1<<h)-1
    C = [s|(1<<i) for i,s in enumerate(G)]
    N = np.array([s&H for s in C],dtype=np.uint32)
    W = np.full((n,)*k,H,dtype=np.uint32)
    for i in range(k):
        dims = [1]*k
        dims[i] = n
        W &= ~N.reshape(dims)
    T = []
    for base in range(0,h,8):
        t = [0]*256
        for m in range(1,256):
            j = base+(m&-m).bit_length()-1
            t[m] = t[m&(m-1)] | (C[j]&H if j<h else 0)
        T.append(np.array(t,dtype=np.uint32))
    ns = [list(bits(s)) for s in C]
    width = max(map(len,ns))
    moves = np.array([p+[p[0]]*(width-len(p)) for p in ns])
    while True:
        R = np.zeros_like(W)
        for i,t in enumerate(T):
            R |= t[(W>>(8*i))&255]
        for axis in range(k):
            R = np.bitwise_and.reduce(np.take(R,moves,axis=axis),axis=axis+1)
        R &= W
        if np.array_equal(R,W):
            return W
        W = R

E = list(combinations(range(7),2))
edgeindex = {e:i for i,e in enumerate(E)}
K = [sum(1<<i for i,f in enumerate(E) if set(e).isdisjoint(f)) for e in E]
assert paths(K,6)==0
cl = makeclauses(K)

def run(g):
    S = sorted(edgeindex[tuple(sorted(e))] for e in g.edges())
    I = {i:j for j,i in enumerate(S)}
    A = [sum(1<<I[j] for j in S if K[i]>>j&1) for i in S]
    F = sum(1<<i for i in S)
    n = len(S)
    H = (1<<n)-1
    cnt = Counter(cores=1)
    if not game(A,n).any():
        return cnt
    cnt['three_cop_cores'] = 1
    cnf = [list(range(1,n+1))]
    for u,s,P in cl:
        if u&F==u:
            for p in P:
                cnf.append([-(I[i]+1) if p>>i&1 else I[i]+1 for i in s])
    with Solver(name='g3',bootstrap_with=cnf) as sol:
        masks = [sum(1<<(i-1) for i in model if i>0) for model in sol.enum_models()]
    cnt['single_legal'] = len(masks)
    closed = [s|1<<i for i,s in enumerate(A)]
    pool = sorted((m for m in masks if all(m|c!=H for c in closed)),
                  key=lambda m:(m.bit_count(),m))
    mixed,won,lost = {},[],set()
    def hard(m):
        if m in lost:
            return True
        if any(m&w==w for w in won):
            return False
        W = game(add(A,m),n)
        if W.any():
            assert W.all()
            lost.add(m)
            return True
        won.append(m)
        return False
    for i,x in enumerate(pool):
        for y in pool[:i]:
            X,Y = x&~y,y&~x
            if not X or not Y:
                continue
            cnt['incomparable'] += 1
            U = H&~(x|y)
            if not U:
                continue
            if U not in mixed:
                mixed[U] = 0
                for c in comps(A,U):
                    for j in bits(H^U):
                        if 0 < (A[j]&c) < c:
                            mixed[U] |= 1<<j
            if mixed[U]&(X|Y):
                continue
            cnt['uniform'] += 1
            if not hard(y) or not hard(x):
                continue
            cnt['uniform_both_hard'] += 1
            G = add(add(add(A,x),y),3<<n)
            if paths(G,6,True):
                continue
            cnt['joint_legal_both_hard'] += 1
            W = game(G,n)
            if not W.any():
                continue
            assert W.all()
            cnt['guarded'] += 1
            touch = []
            for a,b,i0 in ((x,y,n),(y,x,n+1)):
                if a.bit_count()>=b.bit_count():
                    D = sum(c for c in comps(A,H^a) if c&b)
                    touch.append(int(W[i0,i0])&D)
            cnt['touched_D'] += any(touch)
            if any(touch) and cnt['touched_D']==1:
                V = game(G,len(G),3)
                print("SEED", [E[i] for i in S],x,y,touch,
                      "P5,P6",paths(G,5),paths(G,6),
                      "unrestricted_3_all_rows",bool(V.all()),flush=True)
    return cnt

family = [g for g in nx.graph_atlas_g() if len(g)==7 and g.number_of_edges()>=12
          and max(dict(g.degree()).values())-min(dict(g.degree()).values())<=1]
print("Seven-vertex almost-regular underlying graphs:",len(family),flush=True)
for n in sorted({g.number_of_edges() for g in family}):
    c = Counter()
    for g in family:
        if g.number_of_edges()==n:
            c.update(run(g))
    print("order_H",n,dict(c),flush=True)
```
