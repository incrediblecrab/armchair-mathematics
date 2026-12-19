```python
from itertools import combinations
from threading import Timer
from time import monotonic
from pysat.solvers import Solver

# Test the 999 branch with cyclic level word 0^9 1^9 2^9.
# The 12 anchor nonneighbors can be anywhere, including in the cut gap.
N, D, M = 40, 27, 12
P = (0,9,1,8,2,7,3,6,4,5)
ORIENT = (P, tuple(9-i for i in P))
start = monotonic()

class CNF:
    def __init__(self):
        self.n = 0
        self.cl = []
    def var(self):
        self.n += 1
        return self.n
    def add(self,*lits):
        self.cl.append(list(lits))

f = CNF()
E = [[0]*N for _ in range(N)]
for i,j in combinations(range(N),2):
    E[i][j] = E[j][i] = f.var()

# Left/right threshold states: a red alternating path of order l starts
# at the designated endpoint of [i,j]. Order 10 must never be reached.
prevL,prevR = {},{}
for l in range(2,11):
    L,R = {},{}
    for d in range(l-1,N):
        for i in range(N-d):
            j = i+d
            for A,B,inner,small in ((L,prevR,(i+1,j),(i,j-1)),
                                    (R,prevL,(i,j-1),(i+1,j))):
                head = [] if l==10 else [f.var()]
                if head:
                    A[i,j] = head[0]
                    if small in A:
                        f.add(-A[small],*head)
                f.add(E[i][j],*([-B[inner]] if l>2 else []),*head)
    prevL,prevR = L,R

# A five-vertex perimeter splits at its middle vertex into two forward
# blue paths of two edges, together with the edge between the extremes.
two = {}
for i in range(N):
    for j in range(i+2,N):
        z = two[i,j] = f.var()
        for h in range(i+1,j):
            f.add(-E[i][h],-E[h][j],z)
for i in range(N):
    for j in range(i+4,N):
        for h in range(i+2,j-1):
            f.add(-E[i][j],-two[i,h],-two[h,j])

def avoids(red):
    n = len(red)
    R = [1]*n
    for i in reversed(range(n-1)):
        L = 1
        for j in range(i+1,n):
            if red[i] >> j & 1:
                L,R[j] = max(L,1+R[j]),max(R[j],1+L)
                if max(L,R[j]) >= 10:
                    return False
    return True

def clause_neighbors(Q, order, x):
    s = sorted(Q+[x],key=order.index)
    for p in ORIENT:
        t = p.index(s.index(x))
        yield [s[p[z]] for z in (t-1,t+1) if 0<=z<10]

def verify(model):
    pos = set(v for v in model if v>0)
    B = [[i!=j and E[i][j] in pos for j in range(N)] for i in range(N)]
    T = [[int(i!=j and not B[i][j]) for j in range(N)] for i in range(N)]
    for l in range(3,11):
        T = [[sum(T[j][h] for h in range(min(i,j)+1,max(i,j)))
              if i!=j and not B[i][j] else 0 for j in range(N)] for i in range(N)]
    I = sum(T[i][j] for i,j in combinations(range(N),2))
    R = sum(T[j][i] for i,j in combinations(range(N),2))
    C = sum(B[a][b] and B[b][c] and B[c][d] and B[d][e] and B[e][a]
            for a,b,c,d,e in combinations(range(N),5))
    print("CANDIDATE blue upper-triangle row masks (absolute bit indices):",
          [sum(1<<j for j in range(i+1,N) if B[i][j]) for i in range(N)],
          "independent I,R,C",I,R,C,flush=True)
    assert (I,R,C)==(0,0,0)

def branch(k):
    # Core IDs 0..26 in cyclic order after anchor 27. The variable
    # comparison grid merges this fixed linear core with 12 ordered outsiders.
    base = list(range(k,D))+[D]+list(range(k))
    m = len(base)
    Qs = [list(range(s,s+9)) for s in (0,9,18)]
    g = CNF()
    g.n = f.n
    before = [[g.var() for j in range(m)] for x in range(M)]
    for x in range(M):
        for j in range(m):
            if j+1<m: g.add(-before[x][j],before[x][j+1])
            if x: g.add(-before[x][j],before[x-1][j])

    def both(lits):
        z = g.var()
        for lit in lits: g.add(-z,lit)
        g.add(z,*[-lit for lit in lits])
        return z

    # F[j,t]: jth core at actual position j+t.
    # O[x,h]: xth outsider at actual position x+h, in core gap h.
    F = [[both(([before[t-1][j]] if t else [])+
               ([-before[t][j]] if t<M else []))
          for t in range(M+1)] for j in range(m)]
    O = [[both(([-before[x][h-1]] if h else [])+
               ([before[x][h]] if h<m else []))
          for h in range(m+1)] for x in range(M)]

    # A[u,i] is the blue edge from named core vertex u to actual position i.
    A = [[g.var() for i in range(N)] for u in range(m)]
    for j,u in enumerate(base):
        for t,z in enumerate(F[j]):
            p = j+t
            for i,v in enumerate(A[u]):
                if i==p:
                    g.add(-z,-v)
                else:
                    g.add(-z,-v,E[p][i])
                    g.add(-z,v,-E[p][i])

    def corecl(j,lits):
        for t,z in enumerate(F[j]):
            p = j+t
            g.add(-z,*[A[u][p] if sign else -A[u][p] for u,sign in lits])

    for j,u in enumerate(base):
        if u!=D:
            corecl(j,[(D,True)])
            for v in Qs[u//9]:
                if v!=u:
                    corecl(j,[(v,False)])
            if u>=9:
                corecl(j,[(v,True) for v in Qs[u//9-1]])
        for Q in Qs:
            if u not in Q:
                for lits in clause_neighbors(Q,base,u):
                    corecl(j,[(v,True) for v in lits])

    gaps = []
    for h in range(m+1):
        order = base[:h]+[m]+base[h:]
        t = k+h if h<=D-k else h-(D-k+1)
        modes = []
        for blues in (set(range(t)),set(range(t,D))):
            if any(not blues.intersection(Q) for Q in Qs):
                continue
            red = [0]*len(order)
            for i,j in combinations(range(len(order)),2):
                u,v = sorted((order[i],order[j]))
                if (v==m and u not in blues) or (v<D and u//9==v//9):
                    red[i] |= 1<<j
                    red[j] |= 1<<i
            if avoids(red):
                modes.append(blues)
        gaps.append(len(modes))
        for x in range(M):
            z,p = O[x][h],x+h
            if not modes:
                g.add(-z)
                continue
            g.add(-z,-A[D][p])
            for Q in Qs:
                for lits in clause_neighbors(Q,order,m):
                    g.add(-z,*[A[v][p] for v in lits])
            for blues in modes:
                sel = z if len(modes)==1 else g.var()
                if len(modes)>1:
                    if blues is modes[0]: selectors=[]
                    selectors.append(sel)
                for v in range(D):
                    if v not in blues:
                        g.add(-sel,-A[v][p])
            if len(modes)>1:
                g.add(-z,*selectors)
    return g, [h for h,c in enumerate(gaps) if c]

# Print exact UNSAT versus timeout separately. For timeouts, also test the
# subcase with one run of outsiders, at each viable gap, via grid-independent
# assumptions on the anchor's actual blue neighborhood.
results = {}
for k in (0,27,13,14,9,18,4,23,1,26,8,19,5,22,10,17,2,25,7,20,6,21,3,24,11,16,12,15):
    if monotonic()-start > 267:
        break
    g, gaps = branch(k)
    with Solver(name="g4",bootstrap_with=f.cl) as s:
        s.append_formula(g.cl)
        timer = Timer(4.0,s.interrupt)
        timer.start()
        try:
            ans = s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
            s.clear_interrupt()
        if ans:
            verify(s.get_model())
            break
        status = "UNSAT" if ans is False else "UNKNOWN"
        results[k] = status
        lines = []
        if ans is None:
            base = list(range(k,D))+[D]+list(range(k))
            for h in gaps:
                # Fix the comparison grid directly; no restriction on edge
                # colors except those implied by the stated core and gap.
                assumptions = [(1 if h<=j else -1)*(f.n+1+x*28+j)
                               for x in range(M) for j in range(28)]
                s.conf_budget(180)
                part = s.solve_limited(assumptions=assumptions)
                lines.append((h, "U" if part is False else "?" if part is None else "SAT"))
                if part:
                    verify(s.get_model())
                    raise SystemExit
        print("cut",k,"viable linear gaps",gaps,"all placements",status,
              "single-run subcases",lines,"elapsed",round(monotonic()-start,1),flush=True)
print("All placements excluded at cuts:",[k for k,v in results.items() if v=="UNSAT"])
```
