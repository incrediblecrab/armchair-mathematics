```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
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

def single(A):
    n = len(A)
    cnf = [list(range(1,n+1))]
    for k in (4,5):
        for S in combinations(range(n),k):
            u = sum(1<<j for j in S)
            d = [(A[j]&u).bit_count() for j in S]
            if max(d)>2 or sum(d) not in ((6,) if k==4 else (6,8)):
                continue
            ends = [[i for i in bits(c) if (A[i]&c).bit_count()<=1] for c in comps(A,u)]
            if not all(ends):
                continue
            if len(ends)==1:
                P = [1<<i for i in ends[0]]
            elif len(ends)==2 and k==5:
                P = [(1<<i)|(1<<j) for i in ends[0] for j in ends[1]]
            else:
                continue
            for p in P:
                cnf.append([-(j+1) if p>>j&1 else j+1 for j in S])
    with Solver(name='g3',bootstrap_with=cnf) as sol:
        return sorted((sum(1<<(i-1) for i in model if i>0)
                       for model in sol.enum_models()),key=lambda x:(x.bit_count(),x))

def game(G,h,blown,k):
    # Every blown block has four pairwise nonadjacent vertices, strictly
    # more than k. An occupied block can still be entered at a free copy.
    # From a safe state, a passing robber's copy cannot be newly occupied.
    n = len(G)
    H = (1<<h)-1
    C = [s|(1<<i) for i,s in enumerate(G)]
    N = np.array([(s|((1<<i)&~blown))&H for i,s in enumerate(G)],dtype=np.uint64)
    W = np.full((n,)*k,H,dtype=np.uint64)
    for i in range(k):
        dims = [1]*k
        dims[i] = n
        W &= ~N.reshape(dims)
    tab = []
    for base in range(0,h,8):
        t = [0]*256
        for m in range(1,256):
            j = base+(m&-m).bit_length()-1
            t[m] = t[m&(m-1)] | (C[j]&H if j<h else 0)
        tab.append(np.array(t,dtype=np.uint64))
    ns = [list(bits(s)) for s in C]
    width = max(map(len,ns))
    moves = np.array([p+[p[0]]*(width-len(p)) for p in ns])
    idx = tuple(np.array(list(combinations_with_replacement(range(n),k))).T)
    hist = []
    while True:
        t = W[idx]
        hist.append((sum(int(s).bit_count() for s in t),int(np.count_nonzero(t))))
        V = np.zeros_like(W)
        for j,t in enumerate(tab):
            V |= t[(W>>(8*j))&255]
        for j in range(k):
            V = np.bitwise_and.reduce(np.take(V,moves,axis=j),axis=j+1)
        V &= W
        if np.array_equal(V,W):
            return W,hist
        W = V

def edgecore(F):
    return [sum(1<<j for j,f in enumerate(F) if set(e).isdisjoint(f)) for e in F]

def analyze(A,name):
    n = len(A)
    F = (1<<n)-1
    assert not paths(A,6,True) and len(list(comps(A,F)))==1
    if not game(A,n,F,2)[0].any():
        print(name,"even fourfold blow-up is two-cop-win",flush=True)
        return
    legal = single(A)
    cnt = Counter(legal=len(legal))
    won,hard = [],[]
    for m in legal:
        if any(m|s==F for s in A) or any(m&w==w for w in won):
            continue
        if game(add(A,m),n,F,2)[0].any():
            hard.append(m)
        else:
            won.append(m)
    cnt["hard_singles"] = len(hard)
    reps = {}
    for y,x in combinations(hard,2):
        X,Y = x&~y,y&~x
        if not X or not Y:
            continue
        cnt["incomparable"] += 1
        U = F&~(x|y)
        if not U or any(0 < (A[p]&c) < c for c in comps(A,U) for p in bits(X|Y)):
            continue
        cnt["uniform"] += 1
        G = add(add(add(A,x),y),3<<n)
        if paths(G,6,True):
            continue
        cnt["legal_pairs"] += 1
        W,hist = game(G,n,F,2)
        if not W.any():
            continue
        assert W.all()
        cnt["guarded"] += 1
        hits = []
        for a,b,i in ((x,y,n),(y,x,n+1)):
            if a.bit_count()>=b.bit_count():
                D = sum(c for c in comps(A,F^a) if c&b)
                hits.append(int(W[i,i])&D)
        touched = any(hits)
        cnt["touched_D"] += touched
        if touched or touched not in reps:
            T,hh = game(G,n+3,F,3)
            cnt["unrestricted_3_evasions_checked"] += bool(T.all())
            if touched not in reps or T.all():
                # No induced path on >=4 vertices uses two copies of a block.
                # Independently weight every induced path by its lifts.
                def lifted(k):
                    def rec(i,r,d,w):
                        w *= 4 if i<n else 1
                        if d==1:
                            return w
                        return sum(rec(j,r&~G[i],d-1,w) for j in bits(r&G[i]))
                    f = (1<<(n+3))-1
                    return sum(rec(i,f^(1<<i),k,1) for i in range(n+3))//2
                reps[touched] = (x,y,hits,hist,hh,lifted(5),lifted(6))
    print(name,"H_order",4*n,dict(cnt),"reps",reps,flush=True)

E = list(combinations(range(6),2))
for missing in [((0,1),(2,3),(4,5)),((0,1),(0,2),(0,3)),((0,1),(0,2),(1,2)),
                ((0,1),(0,2),(1,3)),((0,1),(0,2),(3,4)),((0,1),(0,2)),
                ((0,1),(2,3)),((0,1),),()]:
    analyze(edgecore([e for e in E if e not in missing]),("K6-minus",missing))
analyze(edgecore(list(combinations(range(5),2))),"Petersen")
A = [(1<<((i+1)%6))|(1<<((i-1)%6)) for i in range(6)]
for m in (42,82,100,73,896,1590,1307,1197,9298,5220,3145):
    A = add(A,m)
analyze(A,"Graph II")
B = [0]*13
for i in range(4):
    for j in range(4):
        if i!=j:
            B[i] |= 1<<(4+j)
            B[4+j] |= 1<<i
    for j in [i,4+i,12]+list(range(8+i+1,12)):
        B[8+i] |= 1<<j
        B[j] |= 1<<(8+i)
analyze(B,"13-vertex biclique core")
```
