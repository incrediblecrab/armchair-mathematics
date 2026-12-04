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
            a = 0
            for i in bits(f):
                a |= A[i]
            f = a & m & ~c
            c |= f
        yield c
        m ^= c

def paths(A,k,first=False):
    def dfs(i,remaining,d):
        opts = remaining & A[i]
        if d == 1:
            return opts.bit_count()
        later = remaining & ~A[i]
        t = 0
        for j in bits(opts):
            t += dfs(j,later,d-1)
            if first and t:
                break
        return t
    t = 0
    for i in range(len(A)):
        t += dfs(i,((1<<len(A))-1)^(1<<i),k-1)
        if first and t:
            return 1
    assert t%2 == 0
    return t//2

def single_masks(A):
    n = len(A)
    cnf = [list(range(1,n+1))]
    for k in (4,5):
        for S in combinations(range(n),k):
            m = sum(1<<i for i in S)
            d = [(A[i]&m).bit_count() for i in S]
            if max(d)>2 or sum(d) not in ((6,) if k==4 else (6,8)):
                continue
            ends = [[i for i in bits(c) if (A[i]&c).bit_count()<=1] for c in comps(A,m)]
            if not all(ends):
                continue
            if len(ends)==1:
                ps = [1<<i for i in ends[0]]
            elif k==5 and len(ends)==2:
                ps = [(1<<i)|(1<<j) for i in ends[0] for j in ends[1]]
            else:
                continue
            for p in ps:
                cnf.append([-(i+1) if p>>i&1 else i+1 for i in S])
    with Solver(name='g3',bootstrap_with=cnf) as s:
        ms = [sum(1<<(i-1) for i in model if i>0) for model in s.enum_models()]
    return sorted(ms,key=lambda m:(m.bit_count(),m))

def game(G,h,k):
    n = len(G)
    H = (1<<h)-1
    closed = [s|(1<<i) for i,s in enumerate(G)]
    N = np.array([s&H for s in closed],dtype=np.uint32)
    W = np.full((n,)*k,H,dtype=np.uint32)
    for axis in range(k):
        shape = [1]*k
        shape[axis] = n
        W &= ~N.reshape(shape)
    T = []
    for base in range(0,h,8):
        t = [0]*256
        for m in range(1,256):
            j = base+(m&-m).bit_length()-1
            t[m] = t[m&(m-1)] | (closed[j]&H if j<h else 0)
        T.append(np.array(t,dtype=np.uint32))
    move = [list(bits(s)) for s in closed]
    width = max(map(len,move))
    move = np.array([p+[p[0]]*(width-len(p)) for p in move])
    idx = tuple(np.array(list(combinations_with_replacement(range(n),k))).T)
    hist = []
    while True:
        rows = [int(s).bit_count() for s in W[idx]]
        hist.append((sum(rows),len(rows)-rows.count(0),min(rows)))
        R = np.zeros_like(W)
        for j,t in enumerate(T):
            R |= t[(W>>(8*j))&255]
        for axis in range(k):
            R = np.bitwise_and.reduce(np.take(R,move,axis=axis),axis=axis+1)
        R &= W
        if np.array_equal(R,W):
            return W,hist
        W = R

def rooted(A,x,y):
    return add(add(add(A,x),y),3<<len(A))

def experiment(A,M,name):
    n = len(A)
    full = (1<<n)-1
    cc = list(comps(A,full^M))
    opts = [0]
    for g in [1<<i for i in bits(M)]+cc:
        opts += [s|g for s in opts]
    base = rooted(A,M,M)
    assert not paths(base,6,True)
    opts = sorted(s for s in opts if not paths(add(base,s|(1<<n)),6,True))
    cnt = Counter()
    reps = {}
    for p,q in combinations_with_replacement(opts,2):
        for edge in (0,1):
            H = add(add(A,p),q|(edge<<n))
            h = len(H)
            F = (1<<h)-1
            if len(list(comps(H,F)))!=1:
                continue
            cnt['connected'] += 1
            X,Y = M|(1<<n),M|(2<<n)
            G = rooted(H,X,Y)
            if paths(G,6,True):
                continue
            cnt['joint_P6_free'] += 1
            W,hist = game(G,h,2)
            if not hist[-1][1]:
                continue
            assert hist[-1][2]>0
            cnt['guarded'] += 1
            D = next(c for c in comps(H,F^X) if c&(2<<n))
            E = next(c for c in comps(H,F^Y) if c&(1<<n))
            wx,wy = int(W[h,h])&D,int(W[h+1,h+1])&E
            key = bool(wx or wy)
            cnt['touched_D'] += key
            if key not in reps:
                dom = next((t for t in combinations(range(len(G)),3)
                            if ((G[t[0]]|G[t[1]]|G[t[2]]|sum(1<<i for i in t))
                                == (1<<len(G))-1)),None)
                reps[key] = (p,q,edge,wx,wy,D,E,paths(G,5),paths(G,6),
                             hist,dom,game(G,len(G),3)[1])
    print(name,"M",M,"U_components",cc,"individual_options",len(opts),
          "counts",dict(cnt),"reps",reps,flush=True)

F = [e for e in combinations(range(6),2) if e[0]//2 != e[1]//2]
A = [sum(1<<i for i,f in enumerate(F) if set(e).isdisjoint(f)) for e in F]
M = sum(1<<i for i,e in enumerate(F) if 0 in e)
experiment(A,M,"K222")

B = [(1<<((i+1)%6))|(1<<((i-1)%6)) for i in range(6)]
for m in (42,82,100,73,896,1590,1307,1197,9298,5220,3145):
    B = add(B,m)
won,hard = [],[]
for m in single_masks(B):
    if any(w&m==w for w in won):
        continue
    (hard if game(add(B,m),len(B),2)[1][-1][2] else won).append(m)
print("Graph II hard singleton masks",hard,flush=True)
for m in hard:
    experiment(B,m,"II")
```
