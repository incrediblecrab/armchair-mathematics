```python
from itertools import product, combinations
from collections import Counter
from pysat.solvers import Solver

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def norm(v):
    a = next(x % 3 for x in v if x % 3)
    return tuple(a*x % 3 for x in v)

P = [v for v in product(range(3), repeat=4) if any(v) and norm(v)==v]
ix = {v:i for i,v in enumerate(P)}
n = len(P)
F = (1<<n)-1

def form(x,y):
    return (x[0]*y[2]+x[1]*y[3]+x[2]*y[0]+x[3]*y[1]) % 3

base = [sum(1<<j for j,y in enumerate(P) if form(x,y)) for x in P]
gens = []
for k in range(4):
    g = []
    for x,y,z,w in P:
        a,b,c,d = x,y,-w,z
        a,b,c,d = [(c,d,a,b),(a,b,c+a,d+b),(-a,-b,c,d),(a,c,b,d)][k]
        g.append(ix[norm((a,b,d,-c))])
    assert len(set(g)) == n
    assert all((base[i]>>j & 1)==(base[g[i]]>>g[j] & 1)
               for i,j in product(range(n),repeat=2))
    gens.append(g)

def canon(a,b,c,d):
    if a>b: a,b=b,a
    if c>d: c,d=d,c
    return (a,b,c,d) if a<c else (c,d,a,b)

seen = set()
reps = []
for a,b,c,d in combinations(range(n),4):
    for t in ((a,b,c,d),(a,c,b,d),(a,d,b,c)):
        if t in seen:
            continue
        Q = [t]
        seen.add(t)
        for i,j,k,l in Q:
            for g in gens:
                v = canon(g[i],g[j],g[k],g[l])
                if v not in seen:
                    seen.add(v)
                    Q.append(v)
        reps.append((t,len(Q)))
assert len(reps)==408 and len(seen)==274170
del seen

def adjacency(t):
    s = list(range(n))
    a,b,c,d = t
    s[a],s[b],s[c],s[d] = b,a,d,c
    return [sum(1<<j for j in range(n) if i!=j and
                base[s[i]]>>j & 1 and base[s[j]]>>i & 1) for i in range(n)]

def components(A,S):
    out = []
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
        out.append(R)
    return out

def path_masks(A,S):
    def ext(start,end,used,allowed,depth):
        Q = A[end] & allowed
        if depth==5:
            for j in bits(Q & ~((1<<(start+1))-1)):
                yield used | (1<<j)
        else:
            for j in bits(Q):
                yield from ext(start,j,used | (1<<j),allowed & ~A[end],depth+1)
    for i in bits(S):
        yield from ext(i,i,1<<i,S ^ (1<<i),1)

def connected_model(sl,A,root):
    while sl.solve():
        S = sum(1<<(i-1) for i in sl.get_model() if 1<=i<=n)
        cs = components(A,S)
        if len(cs)==1:
            return S
        for C in cs:
            if C>>root & 1:
                continue
            boundary = 0
            for i in bits(C):
                boundary |= A[i]
            clause = [j+1 for j in bits(boundary & ~C)]
            assert not (boundary & S & ~C)
            for i in bits(C):
                sl.add_clause([-(i+1)] + clause)
    return 0

def test(t):
    A = adjacency(t)
    M = sum(1<<i for i in t)
    N = [a | 1<<i for i,a in enumerate(A)]
    with Solver(name='g4') as sl:
        for i in t:
            sl.add_clause([i+1])
        for i,j,k in combinations(range(n),3):
            safe = F & ~(N[i] | N[j] | N[k])
            if not safe & M:
                sl.add_clause([-(i+1),-(j+1),-(k+1)] + [r+1 for r in bits(safe)])
        S = connected_model(sl,A,t[0])
        if not S:
            return 0,0
        # A retained triple needs a retained witness outside its closed
        # neighborhoods; this is a domination filter, not a game solver.
        assert all(S & ~(N[i]|N[j]|N[k]) for i,j,k in combinations(bits(S),3))
        if next(path_masks(A,S),None) is None:
            return S,S
        forbidden = {p & ~M for p in path_masks(A,F)}
        for p in sorted(forbidden,key=int.bit_count):
            sl.add_clause([-(i+1) for i in bits(p)])
        T = connected_model(sl,A,t[0])
        if T:
            assert next(path_masks(A,T),None) is None
            assert all(T & ~(N[i]|N[j]|N[k]) for i,j,k in combinations(bits(T),3))
        return S,T

H = Counter()
L = Counter()
sample = None
for t,w in reps:
    S,T = test(t)
    key = bool(S),bool(T)
    H[key] += 1
    L[key] += w
    if T and (sample is None or sample[0]<T.bit_count()):
        sample = T.bit_count(),t,list(bits(T))
print("(connected deletion with no dominating triple, also P6-free): (orbits, labeled swaps)",
      {k:(H[k],L[k]) for k in sorted(H)})
print("largest of the returned joint witnesses, not optimized:",sample)
```


