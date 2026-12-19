```python
from itertools import combinations, permutations
from collections import Counter, deque
from math import gcd, factorial
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# In the all-diamond overlap, one column consists of two core anchors
# x,y and their shared diamond. If the column contains no D, its two
# triangles force C on a centre (the terminals are at distance two).
# Its terminals then have the same low colour; x,y must both have the
# other low colour. Thus EVERY odd cycle of the column quotient gives
# an ABC-uncolourable region, including cycles that switch core rows.
# Test whether this stronger family of hitting clauses gives the exact
# minimum number of D's, rather than merely the two original seed clauses.
def graph(rows):
    n=len(rows[0]); g=[set() for _ in range(6*n)]; Q=[set() for _ in range(n)]
    def edge(u,v):
        assert u!=v and v not in g[u]
        g[u].add(v); g[v].add(u)
    for r,row in enumerate(rows):
        assert sorted(row)==list(range(n))
        for i,j in enumerate(row):
            h=row[i-1]
            edge(6*j+r,6*h+r); Q[j].add(h); Q[h].add(j)
    for j in range(n):
        for u,v in ((0,2),(1,3),(2,4),(2,5),(3,4),(3,5),(4,5)):
            edge(6*j+u,6*j+v)
    assert all(len(a)==3 for a in g)
    return g,Q

def nearby(g):
    pairs=[]
    for i in range(len(g)):
        ds={i:0}; q=deque([i])
        while q:
            u=q.popleft()
            if ds[u]==3: continue
            for v in g[u]:
                if v not in ds: ds[v]=ds[u]+1; q.append(v)
        pairs.extend((i,j,d) for j,d in ds.items() if i<j)
    return pairs

def quotient_min(Q):
    n=len(Q)
    # "deleted" = 3*i+3, other variables represent the low bipartition.
    F=[[3*i+1,3*i+2,3*i+3] for i in range(n)]
    for i,b in enumerate(Q):
        for j in b:
            if i<j: F.extend([[-3*i-1,-3*j-1],[-3*i-2,-3*j-2]])
    for k in range(1,n+1):
        bound=CardEnc.atmost([3*i+3 for i in range(n)],k,top_id=3*n,
                             encoding=EncType.seqcounter).clauses
        with Solver(name='g4',bootstrap_with=F+bound) as H:
            if H.solve():
                M=set(H.get_model()); U=[i for i in range(n) if 3*i+3 in M]
                assert len(U)==k
                return k,U

def test(rows):
    g,Q=graph(rows); n=len(Q); N=len(g); pairs=nearby(g)
    tau,U=quotient_min(Q)
    x=lambda i,c:4*i+c+1
    F=[[x(i,c) for c in range(4)] for i in range(N)]
    for i in range(N):
        F.extend([-x(i,c),-x(i,b)] for c,b in combinations(range(4),2))
    for i,j,d in pairs:
        F.extend([-x(i,c),-x(j,c)] for c,h in enumerate((1,1,2,3)) if d<=h)
    # Strengthen with the exact quotient odd-cycle condition, in polynomial
    # size. A column with no D has to transmit one of two low signs.
    sign=lambda j,c:4*N+2*j+c+1
    for j in range(n):
        F.append([x(i,3) for i in range(6*j,6*j+6)]+[sign(j,0),sign(j,1)])
        for h in Q[j]:
            if j<h:
                F.extend([-sign(j,c),-sign(h,c)] for c in (0,1))
    for k in range(tau,n+1):
        bound=CardEnc.atmost([x(i,3) for i in range(N)],k,top_id=4*N+2*n,
                             encoding=EncType.seqcounter).clauses
        with Solver(name='g4',bootstrap_with=F+bound) as H:
            if not H.solve(): continue
            M=set(H.get_model())
        s=''.join(next('ABCD'[c] for c in range(4) if x(i,c) in M) for i in range(N))
        assert s.count('D')==k
        assert all(s[i]!=s[j] or d>(1,1,2,3)['ABCD'.index(s[i])] for i,j,d in pairs)
        return tau,k,U,s
    raise AssertionError("all-diamond constructive upper bound violated")

def canon(s):
    i=s.index(0); p=s[i:]+s[:i]
    return min(p,(0,)+p[:0:-1])

def layouts(n):
    a=tuple(range(n)); seen=set()
    for p in permutations(range(1,n)):
        if p[0]>p[-1]: continue
        b=(0,)+p
        if b in seen: continue
        orb=set()
        for ref,other in ((a,b),(b,a)):
            for sign in (-1,1):
                for off in range(n):
                    f={v:(sign*i+off)%n for i,v in enumerate(ref)}
                    orb.add(canon(tuple(f[v] for v in other)))
        seen.update(orb); yield (a,b),len(orb)

# Independently verify the ten mixed-row or pure-row quotient-triangle
# clauses for the maximally competitive 5/5 example, with HOST distances.
n=5
rows=(tuple(range(n)),tuple(2*i%n for i in range(n)))
g,Q=graph(rows); ds=nearby(g)
assert all(len(a)==4 for a in Q)
regions=[tuple(6*j+h for j in T for h in range(6)) for T in combinations(range(n),3)]
N=len(g); on=lambda i:3*N+i+1
abc=[[-on(i),3*i+1,3*i+2,3*i+3] for i in range(N)]
for i,j,d in ds:
    abc.extend([-3*i-c-1,-3*j-c-1] for c,h in enumerate((1,1,2)) if d<=h)
coresizes=Counter()
with Solver(name='g4',bootstrap_with=abc) as A:
    for S in regions:
        assert not A.solve(assumptions=[on(i) for i in S])
        T=list(S)
        for i in S:
            if not A.solve(assumptions=[on(j) for j in T if j!=i]): T.remove(i)
        assert not A.solve(assumptions=[on(i) for i in T])
        assert all(A.solve(assumptions=[on(i) for i in T if i!=v]) for v in T)
        coresizes[len(T)]+=1
print("K5 quotient: 10 verified ABC-unsat triangle regions; sizes after deletion minimization",
      sorted(coresizes.items()),"minimum-D certificate and witness",test(rows),flush=True)

start=monotonic()
for n in (3,5,7,9):
    hist=Counter(); weights=0; worst=None; complete=True
    for rows,wt in layouts(n):
        t,k,U,w=test(rows); hist[t,k]+=1; weights+=wt
        score=(k-t,k)
        if worst is None or score>worst[0]: worst=(score,rows[1],U,w)
        if monotonic()-start>190: complete=False; break
    if complete: assert weights==factorial(n-1)//2
    print("double odd cores",n,"complete",complete,"layouts",sum(hist.values()),
          "unoriented orders covered",weights,"(quotient tau,min D)",sorted(hist.items()),
          "max gap example (score,second order,tau witness,colouring)",worst,flush=True)
    if not complete: break

# Larger highly symmetric competing overlaps. Restrict modulo the obvious
# order reversal and exchange of rows (a step and its modular inverse).
for n in (11,13,15,17,19,21):
    vals=[]; complete=True
    for z in range(1,(n+1)//2):
        if gcd(z,n)!=1: continue
        inv=pow(z,-1,n)
        if min(inv,n-inv)<z: continue
        rows=(tuple(range(n)),tuple(z*i%n for i in range(n)))
        t,k,U,w=test(rows); vals.append((z,t,k))
        if monotonic()-start>263: complete=False; break
    print("circulant diamond overlaps",n,"complete",complete,
          "(step,quotient tau,min D)",vals,flush=True)
    if not complete: break
```
