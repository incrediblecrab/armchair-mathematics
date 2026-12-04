```python
from itertools import product, combinations, combinations_with_replacement
from collections import Counter
import numpy as np
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def norm(v):
    u = next(x % 3 for x in v if x % 3)
    return tuple(u*x % 3 for x in v)

P = [v for v in product(range(3), repeat=4) if any(v) and norm(v)==v]
ix = {v:i for i,v in enumerate(P)}
n = len(P)
F = (1<<n)-1

def form(x,y):
    return (x[0]*y[2]+x[1]*y[3]+x[2]*y[0]+x[3]*y[1]) % 3

base = [sum(1<<j for j,y in enumerate(P) if form(x,y)) for x in P]

def adjacency(t):
    s = list(range(n))
    a,b,c,d = t
    s[a],s[b],s[c],s[d] = b,a,d,c
    return [sum(1<<j for j in range(n) if i!=j and
                base[s[i]]>>j & 1 and base[s[j]]>>i & 1) for i in range(n)]

def components(A,S):
    while S:
        R = S & -S
        todo = R
        while todo:
            b = todo & -todo
            todo ^= b
            add = A[b.bit_length()-1] & S & ~R
            todo |= add
            R |= add
        S ^= R
        yield R

def induced(A,S):
    V = list(bits(S))
    return [sum(1<<j for j,v in enumerate(V) if A[u]>>v & 1) for u in V]

def subset_path_count(A,k):
    total = 0
    for v in combinations(range(len(A)),k):
        S = sum(1<<i for i in v)
        if sorted((A[i]&S).bit_count() for i in v)==[1,1]+[2]*(k-2):
            total += next(components(A,S))==S
    return total

def domination(A):
    N = [v | 1<<i for i,v in enumerate(A)]
    full = (1<<len(A))-1
    for k in range(1,len(A)+1):
        for c in combinations(range(len(A)),k):
            u = 0
            for i in c:
                u |= N[i]
            if u==full:
                return k,c

def game(A,k):
    m = len(A)
    full = (1<<m)-1
    N = [v | 1<<i for i,v in enumerate(A)]
    nbr = [list(bits(x)) for x in N]
    W = np.full((m,)*k,full,dtype=np.uint32)
    for i in range(k):
        shape = [1]*k
        shape[i] = m
        W &= np.array([full^x for x in N],dtype=np.uint32).reshape(shape)
    tabs = []
    for z in range(0,m,8):
        tab = [0]
        for x in N[z:z+8]:
            tab += [a|x for a in tab]
        tabs.append(np.array(tab,dtype=np.uint32))
    ids = tuple(np.array(j) for j in zip(*combinations_with_replacement(range(m),k)))
    rounds = []
    while True:
        v = W[ids]
        rounds.append((int(np.count_nonzero(v)),sum(int(x).bit_count() for x in v)))
        reply = np.zeros_like(W)
        for j,tab in enumerate(tabs):
            reply |= tab[(W>>(8*j)) & 255]
        # Independent simultaneous cop moves: intersect over each coordinate
        # successively, exactly the intersection over their Cartesian product.
        for axis in range(k):
            V = np.moveaxis(reply,axis,0)
            reply = np.moveaxis(np.stack([np.bitwise_and.reduce(V[q],axis=0)
                                          for q in nbr]),0,axis)
        new = W & reply
        if np.array_equal(new,W):
            return rounds
        W = new

t0 = (0,23,1,36)
V0 = [0,1,3,4,5,6,7,8,9,11,12,18,19,23,26,30,33,34,36,38]
S0 = sum(1<<i for i in V0)
A0 = induced(adjacency(t0),S0)
assert len(list(components(A0,(1<<20)-1)))==1
gamma,D = domination(A0)
print("20-ray example: edges, induced P5, induced P6, gamma, dominating set (ambient IDs):",
      sum(v.bit_count() for v in A0)//2,subset_path_count(A0,5),subset_path_count(A0,6),
      gamma,[V0[i] for i in D])
for k in (1,2,3):
    print("k, rounds (nonempty cop multisets, surviving cop-multiset/robber states):",
          k,game(A0,k),flush=True)

gens = []
for k in range(4):
    g = []
    for x,y,z,w in P:
        a,b,c,d = x,y,-w,z
        a,b,c,d = [(c,d,a,b),(a,b,c+a,d+b),(-a,-b,c,d),(a,c,b,d)][k]
        g.append(ix[norm((a,b,d,-c))])
    assert len(set(g))==n and all((base[i]>>j & 1)==(base[g[i]]>>g[j] & 1)
                                  for i,j in product(range(n),repeat=2))
    gens.append(g)

def canon(a,b,c,d):
    if a>b: a,b=b,a
    if c>d: c,d=d,c
    return (a,b,c,d) if a<c else (c,d,a,b)

group = [tuple(range(n))]
gs = set(group)
for p in group:
    for g in gens:
        h = tuple(g[i] for i in p)
        if h not in gs:
            gs.add(h)
            group.append(h)

seen = set()
reps = []
for a,b,c,d in combinations(range(n),4):
    for t in ((a,b,c,d),(a,c,b,d),(a,d,b,c)):
        if t not in seen:
            orb = {canon(*(g[i] for i in t)) for g in group}
            reps.append((t,len(orb)))
            seen.update(orb)
assert len(reps)==408 and len(seen)==274170
del seen

def paths(A):
    def ext(start,end,used,allowed,depth):
        Q = A[end] & allowed
        if depth==5:
            for j in bits(Q & ~((1<<(start+1))-1)):
                yield used | (1<<j)
        else:
            for j in bits(Q):
                yield from ext(start,j,used | (1<<j),allowed & ~A[end],depth+1)
    for i in range(n):
        yield from ext(i,i,1<<i,F ^ (1<<i),1)

def order20(t):
    M = sum(1<<i for i in t)
    A = adjacency(t)
    N = [a | 1<<i for i,a in enumerate(A)]
    optional = [i+1 for i in bits(F ^ M)]
    card = CardEnc.equals(optional,bound=16,top_id=n,encoding=EncType.totalizer)
    counts = Counter()
    stab = None
    with Solver(name='g4',bootstrap_with=card.clauses) as sl:
        for i in t:
            sl.add_clause([i+1])
        for i,j,k in combinations(range(n),3):
            safe = F & ~(N[i]|N[j]|N[k])
            if not safe & M:
                sl.add_clause([-(v+1) for v in (i,j,k) if v not in t]
                              + [r+1 for r in bits(safe)])
        forbid = {p & ~M for p in paths(A)}
        for p in forbid:
            s = (p-1) & p
            while s and s not in forbid:
                s = (s-1) & p
            if not s:
                sl.add_clause([-(i+1) for i in bits(p)])
        while sl.solve():
            S = sum(1<<(i-1) for i in sl.get_model() if 1<=i<=n)
            assert S.bit_count()==20 and S & M==M
            cs = list(components(A,S))
            if len(cs)>1:
                for C in cs:
                    if C>>t[0] & 1:
                        continue
                    boundary = 0
                    for i in bits(C):
                        boundary |= A[i]
                    clause = [i+1 for i in bits(boundary & ~C)]
                    for i in bits(C):
                        sl.add_clause([-(i+1)] + clause)
                continue
            if stab is None:
                stab = [g for g in group if canon(*(g[i] for i in t))==t]
            orb = {sum(1<<g[i] for i in bits(S)) for g in stab}
            for R in orb:
                sl.add_clause([-(i+1) for i in bits(R & ~M)])
            graph = induced(A,S)
            gamma,D = domination(graph)
            assert gamma>=4
            for k in (1,2,3):
                rounds = game(graph,k)
                if rounds[-1][0]==0:
                    break
            else:
                print("unexpected survivor",t,list(bits(S)),rounds,flush=True)
                raise AssertionError
            counts[gamma,k,0] += 1
            counts[gamma,k,1] += len(orb)
    return counts

total = Counter()
eligible = 0
for t,w in reps:
    C = order20(t)
    if C:
        eligible += 1
        print("extremal swap orbit",t,"weight",w,"(gamma,c,0=orbits/1=sets):",
              dict(sorted(C.items())),flush=True)
        for (gamma,k,z),c in C.items():
            total[gamma,k,z] += c*(w if z else 1)
assert eligible==4
print("all order-20 connected P6-free undominated-by-three swap deletions:")
print("(gamma,c) : (joint orbits, labeled swap/deletion pairs)",
      {(g,k):(total[g,k,0],total[g,k,1]) for g,k in sorted({(g,k) for g,k,z in total})})
```
