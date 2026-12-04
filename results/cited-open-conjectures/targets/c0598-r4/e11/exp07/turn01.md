```python
from itertools import combinations
from collections import Counter
from time import monotonic
from pysat.solvers import Solver

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def path6(A, S):
    def extend(path, available):
        u = path[-1]
        for w in bits(A[u] & available):
            q = path + (w,)
            if len(q) == 6:
                return q
            z = extend(q, available & ~A[u] & ~(1 << w))
            if z:
                return z
    for i in bits(S):
        q = extend((i,), S ^ (1 << i))
        if q:
            return q

def component(A, S, i):
    seen = todo = 1 << i
    while todo:
        b = todo & -todo
        todo ^= b
        add = A[b.bit_length()-1] & S & ~seen
        todo |= add
        seen |= add
    return seen

pairs = list(combinations(range(1,13), 2)) + [(13,14)]
v, x, y = (13,14), (2,3), (1,3)
private = {(2,j) for j in range(4,8)} | {(1,i) for i in range(4,7)}
required = {(v,1),(x,1),(y,1),((1,2),0)} | {(p,0) for p in private}
L = [(p,s) for p in pairs for s in (0,1)
     if (p,1-s) not in required and
     not (s == 0 and bool(set(p)&set(x)) != bool(set(p)&set(y)) and p not in private)]
idof = {a:i for i,a in enumerate(L)}
A = [sum(1<<j for j,(q,t) in enumerate(L)
         if p != q and (set(p).isdisjoint(q) ^ s ^ t)) for p,s in L]
F = sum(1<<idof[a] for a in required)
U = (1<<len(L))-1
print("signed-pair domain, forced order, forced P6:",len(L),F.bit_count(),path6(A,F),flush=True)
assert not path6(A,F)
excluded = [i for i in bits(U & ~F) if path6(A,F | (1<<i))]
for i in excluded:
    U ^= 1<<i
print("individually P6-incompatible, surviving optional:",len(excluded),(U&~F).bit_count(),flush=True)
closed = [a | 1<<i for i,a in enumerate(A)]
def witnesses(T):
    z=U
    for i in T:
        z &= ~closed[i]
        p,s=L[i]
        if (p,1-s) in idof:
            z &= ~(1<<idof[p,1-s])
    return z
def clause(T):
    return [-(i+1) for i in T]+[w+1 for w in bits(witnesses(T))]
with Solver(name="g4") as sol:
    for i in bits(F): sol.add_clause([i+1])
    for i in excluded: sol.add_clause([-i-1])
    for i,(p,s) in enumerate(L):
        if s==0 and (p,1) in idof: sol.add_clause([-i-1,-idof[p,1]-1])
    hist=Counter()
    for T in combinations(bits(F),3):
        hist[witnesses(T).bit_count()]+=1
        sol.add_clause(clause(T))
    print("forced triples by number of possible witnesses:",sorted(hist.items()),flush=True)
    ct=Counter()
    t0=monotonic()
    for i,j in combinations(bits(U & ~F),2):
        if L[i][0]!=L[j][0] and path6(A,F | (1<<i) | (1<<j)):
            sol.add_clause([-i-1,-j-1])
            ct["incompatible optional pairs"]+=1
    while monotonic()-t0 < 200:
        if not sol.solve():
            print("UNSAT:",dict(ct),flush=True)
            break
        S=sum(1<<(t-1) for t in sol.get_model() if t>0) & U
        ct["models"]+=1
        tmp=S
        while (q:=path6(A,tmp)):
            assert all(bool(A[q[i]] & (1<<q[j]))==(j==i+1) for i,j in combinations(range(6),2))
            sol.add_clause([-i-1 for i in q])
            ct["path cuts"]+=1
            tmp &= ~(1<<next((i for i in q if not (F>>i)&1),q[0]))
        if tmp!=S: continue
        bad=[T for T in combinations(bits(S),3) if not witnesses(T)&S]
        for T in bad: sol.add_clause(clause(T))
        if bad:
            ct["domination cuts"]+=len(bad)
            continue
        vi,xi,yi=[idof[p,1] for p in (v,x,y)]
        K=component(A,S,vi)
        if K!=S:
            boundary=0
            for i in bits(K): boundary |= A[i]
            j=next(bits(S & ~K))
            sol.add_clause([-i-1 for i in bits(K)]+[-j-1]+[i+1 for i in bits(boundary&U&~K)])
            ct["disconnected"]+=1
            continue
        H=component(A,S & ~closed[vi],idof[(1,2),0])
        safe=H & ~closed[xi] & ~closed[yi]
        touched=[r for r in bits(safe) if component(A,H & ~closed[xi],r)&A[yi]]
        if not touched:
            ct["no touched robber"]+=1
            sol.add_clause([-i-1 if S>>i&1 else i+1 for i in bits(U)])
            continue
        print("P6-free connected gamma>=4 with touched robber:",[L[i] for i in bits(S)],
              "robbers",[L[i] for i in touched],dict(ct),flush=True)
        break
    else: print("time budget",dict(ct),flush=True)
```
