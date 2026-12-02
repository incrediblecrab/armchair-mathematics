```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from time import monotonic
from fractions import Fraction
from pysat.solvers import Solver

start = monotonic()
deadline = start + 230

def edge(u, v):
    return (u, v) if u < v else (v, u)

def crosses(e, f):
    a,b = e
    c,d = f
    return a<c<b<d or c<a<d<b

def disk_pages(M, P):
    # A Hamiltonian cycle separates the two pages. Crossing chords must
    # occupy opposite pages. On the page containing the common port face,
    # no chord may separate two ports from one another.
    bad = [0 < sum(a<x<b for x in P) < 4 for a,b in M]
    N = [[j for j,f in enumerate(M) if crosses(e,f)] for e in M]
    col = {}
    for i in range(len(M)):
        if i in col:
            continue
        col[i] = 0
        stack, comp = [i], []
        while stack:
            u = stack.pop()
            comp.append(u)
            for v in N[u]:
                if v in col:
                    if col[u] == col[v]:
                        return None
                else:
                    col[v] = 1-col[u]
                    stack.append(v)
        forced = {col[u] for u in comp if bad[u]}
        if len(forced)>1:
            return None
        if forced == {0}:
            for u in comp:
                col[u] ^= 1
    assert all(not bad[i] or col[i]==1 for i in col)
    assert all(col[i]!=col[j] for i in col for j in N[i])
    return tuple(col[i] for i in range(len(M)))

def port_orbits(n):
    dihedral = [tuple((a+s*v)%n for v in range(n))
                for a in range(n) for s in (-1,1)]
    seen = set()
    for P in combinations(range(n),4):
        if P in seen:
            continue
        stab = []
        for g in dihedral:
            Q = tuple(sorted(g[x] for x in P))
            seen.add(Q)
            if Q==P:
                stab.append(g)
        yield P,stab

def matchings(n,P):
    allowed = [[v for v in range(u+1,n) if 3<=v-u<=n-3] for u in range(n)]
    def rec(S):
        if not S:
            yield ()
            return
        bit = S & -S
        u = bit.bit_length()-1
        for v in allowed[u]:
            if S & (1<<v):
                for rest in rec(S ^ bit ^ (1<<v)):
                    yield ((u,v),)+rest
    yield from rec(((1<<n)-1) ^ sum(1<<v for v in P))

class SeamSAT:
    # Glue the periods 2 and 3 by identifying their final right-port
    # vertices. A coloring of this auxiliary graph is an all-period law.
    def __init__(self,n,p,q,b):
        self.n,self.p,self.q,self.b = n,p,q,b
        self.s = S = Solver(name="g4")
        a,d,r,t = p
        def slot(j,v):
            if j==4 and v in (r,t):
                j = 1
            return n*j+v
        self.slots = [[slot(j,v) for v in range(n)] for j in range(5)]
        def var(i,c):
            return 1+q*i+c
        for i in sorted(set(sum(self.slots,[]))):
            for cs in combinations(range(q),q-b+1):
                S.add_clause([var(i,c) for c in cs])
            for cs in combinations(range(q),b+1):
                S.add_clause([-var(i,c) for c in cs])
        # Normalize the first seam subset and sort membership of the
        # second within it and within its complement, without fixing t.
        for c in range(q):
            S.add_clause([var(slot(1,r),c)*(1 if c<b else -1)])
        for c in range(q-1):
            if c != b-1:
                S.add_clause([var(slot(1,t),c),-var(slot(1,t),c+1)])
        def disjoint(i,j,gate=0):
            for c in range(q):
                S.add_clause(([-gate] if gate else [])+[-var(i,c),-var(j,c)])
        for j,jj in enumerate((1,0,3,4,2)):
            for u in range(n):
                disjoint(slot(j,u),slot(j,(u+1)%n))
            disjoint(slot(j,r),slot(jj,a))
            disjoint(slot(j,t),slot(jj,d))
        self.gates = {}
        g = q*5*n
        for u,v in combinations(range(n),2):
            if not (3<=v-u<=n-3) or u in p or v in p:
                continue
            g += 1
            self.gates[u,v] = g
            for j in range(5):
                disjoint(slot(j,u),slot(j,v),g)

    def try_law(self,M,budget):
        self.s.conf_budget(budget)
        res = self.s.solve_limited(assumptions=[self.gates[e] for e in M])
        if res is not True:
            return res,None
        n,p,q,b = self.n,self.p,self.q,self.b
        model = {lit for lit in self.s.get_model() if lit>0}
        rows = [tuple(sum(1<<c for c in range(q) if 1+q*i+c in model)
                      for i in slots) for slots in self.slots]
        assert all(x.bit_count()==b for row in rows for x in row)
        assert all(not row[u]&row[v] for row in rows
                   for u,v in tuple((u,(u+1)%n) for u in range(n))+M)
        for j,jj in enumerate((1,0,3,4,2)):
            assert all(not rows[j][r]&rows[jj][l] for l,r in zip(p[:2],p[2:]))
        assert all(rows[1][r]==rows[4][r] for r in p[2:])
        return True,(tuple(rows[:2]),tuple(rows[2:]))

def alpha_patch(n,M):
    adj = [(1<<((u+1)%n)) | (1<<((u-1)%n)) for u in range(n)]
    for u,v in M:
        adj[u] |= 1<<v
        adj[v] |= 1<<u
    @lru_cache(None)
    def f(S):
        if not S:
            return 0
        b = S & -S
        return max(f(S^b),1+f((S^b)&~adj[b.bit_length()-1]))
    return f((1<<n)-1)

def unit_ring(n,M,p,k):
    adj = [(1<<((u+1)%n)) | (1<<((u-1)%n)) for u in range(n)]
    for u,v in M:
        adj[u] |= 1<<v
        adj[v] |= 1<<u
    masks = [0]
    for v in range(n):
        masks += [s | (1<<v) for s in masks if not s&adj[v]]
    T = [[-10000]*4 for _ in range(4)]
    for s in masks:
        a,b,c,d = ((s>>v)&1 for v in p)
        l,r = a+2*b,c+2*d
        for x in range(4):
            if not x&l:
                T[x][r] = max(T[x][r],s.bit_count())
    ans = 0
    for root in range(4):
        dp = [-10000]*4
        dp[root] = 0
        for j in range(k):
            dp = [max(dp[x]+T[x][y] for x in range(4)) for y in range(4)]
        ans = max(ans,dp[root])
    return ans

priority = []
unresolved = []
summary = {}
for n in (6,8,10,12,14,16,18):
    ct = Counter()
    complete = True
    for P,stab in port_orbits(n):
        if monotonic()>deadline:
            complete = False
            break
        a,b,c,d = P
        presentations = ((a,b,d,c),(b,c,a,d))
        solvers = {}
        try:
            for M in matchings(n,P):
                if monotonic()>deadline:
                    complete = False
                    break
                if any(tuple(sorted(edge(g[u],g[v]) for u,v in M))<M for g in stab):
                    continue
                pages = disk_pages(M,P)
                if pages is None:
                    continue
                ct["disk patches"] += 1
                for p in presentations:
                    ct["presentations"] += 1
                    failures = []
                    for q,bfold,budget in ((5,2,650),(8,3,3500)):
                        key = p,q
                        if key not in solvers:
                            solvers[key] = SeamSAT(n,p,q,bfold)
                        sat,law = solvers[key].try_law(M,budget)
                        if sat is True:
                            ct[f"certified {q}/{bfold}"] += 1
                            break
                        failures.append((q,str(sat)))
                    if failures:
                        ct["5/2 SAT "+failures[0][1]] += 1
                        if len(failures)==2:
                            unresolved.append((n,M,p,pages,failures))
                        if len(priority)<240 or ct["5/2 SAT False"]<=6:
                            al = alpha_patch(n,M)
                            ak = unit_ring(n,M,p,3)
                            priority.append((Fraction(ak,3*n),Fraction(al,n),
                                             n,M,p,pages,failures))
                if not complete:
                    break
        finally:
            for obj in solvers.values():
                obj.s.delete()
        if not complete:
            break
    summary[n] = (complete,dict(ct))
    print("order",n,"exhaustive" if complete else "partial",dict(ct),flush=True)
    if not complete:
        break
print("unresolved 8/3:",len(unresolved),unresolved[:8])
print("hardest seams found; order is (3-ring alpha ratio, patch alpha ratio,n,chords,ports,pages,failed SAT tests):")
for row in sorted(priority)[:16]:
    print(row)
```
