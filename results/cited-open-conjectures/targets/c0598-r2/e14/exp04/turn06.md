```python
from itertools import product, combinations
from collections import Counter
from pysat.card import ITotalizer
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

def maximum_joint(t):
    M = sum(1<<i for i in t)
    A = adjacency(t)
    N = [a | 1<<i for i,a in enumerate(A)]
    optional = [i for i in bits(F ^ M)]
    with ITotalizer(lits=[-(i+1) for i in optional],ubound=len(optional)-1,
                    top_id=n) as card, Solver(name='g4') as sl:
        sl.append_formula(card.cnf.clauses)
        for i in t:
            sl.add_clause([i+1])
        for i,j,k in combinations(range(n),3):
            safe = F & ~(N[i] | N[j] | N[k])
            if not safe & M:
                sl.add_clause([-(v+1) for v in (i,j,k) if v not in t]
                              + [r+1 for r in bits(safe)])
        forbid = {p & ~M for p in path_masks(A,F)}
        for p in forbid:
            s = (p-1) & p
            while s and s not in forbid:
                s = (s-1) & p
            if not s:
                sl.add_clause([-(i+1) for i in bits(p)])

        best = 0
        lo,hi = len(t)-1,n+1
        while hi-lo>1:
            mid = (lo+hi)//2
            budget = n-mid
            ass = [-card.rhs[budget]] if budget<len(optional) else []
            while sl.solve(assumptions=ass):
                S = sum(1<<(i-1) for i in sl.get_model() if 1<=i<=n)
                assert S & M == M and mid <= S.bit_count() < hi
                cs = list(components(A,S))
                if len(cs)==1:
                    best,lo = S,S.bit_count()
                    break
                for C in cs:
                    if C>>t[0] & 1:
                        continue
                    boundary = 0
                    for i in bits(C):
                        boundary |= A[i]
                    clause = [i+1 for i in bits(boundary & ~C)]
                    assert not (boundary & S & ~C)
                    for i in bits(C):
                        sl.add_clause([-(i+1)] + clause)
            else:
                hi = mid
        if best:
            assert next(path_masks(A,best),None) is None
            assert all(best & ~(N[i]|N[j]|N[k]) for i,j,k in combinations(bits(best),3))
        return best

hist = Counter()
weighted = Counter()
best = 0
witness = None
for it,(t,w) in enumerate(reps,1):
    S = maximum_joint(t)
    m = S.bit_count()
    hist[m] += 1
    weighted[m] += w
    if m > best:
        best = m
        witness = t,list(bits(S))
    if it % 100 == 0:
        print("completed",it,"best",best,flush=True)
assert hist[0]==91 and weighted[0]==36762
print("maximum connected P6-free order without a dominating triple, keeping all four moved rays")
print("order: (swap orbits,labeled swaps); zero means infeasible")
print({k:(hist[k],weighted[k]) for k in sorted(hist)})
print("global maximum, swapped pairs, retained ray IDs:",best,witness)
print("retained normalized coordinates:",[P[i] for i in witness[1]])
```
