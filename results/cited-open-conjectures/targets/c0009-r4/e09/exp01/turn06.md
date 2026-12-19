```python
from itertools import combinations
from random import Random
from threading import Timer
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

# Maximum-degree-25 branch. Q and S are disjoint red 9-cliques; some
# degree-25 vertex of Q sees all of S in blue. Neither order is fixed.
N = 40
V = range(N)
start = monotonic()
cnf = []
top = 0

def var():
    global top
    top += 1
    return top

def atmost(xs, k):
    global top
    if len(xs) <= k:
        return
    f = CardEnc.atmost(xs, bound=k, top_id=top, encoding=EncType.seqcounter)
    top = f.nv
    cnf.extend(f.clauses)

def exactly(xs, k):
    atmost(xs, k)
    atmost([-x for x in xs], len(xs)-k)

E = [[0]*N for _ in V]
for i,j in combinations(V,2):
    E[i][j] = E[j][i] = var()  # positive = blue

# Exact interval states, including the converse implications. A state
# means a path starts at the specified endpoint, not merely somewhere
# in the interval.
L, R = {}, {}
for l in range(2,11):
    for d in range(l-1,N):
        for i in range(N-d):
            j = i+d
            for A,B,small,inner in ((L,R,(i,j-1),(i+1,j)),
                                    (R,L,(i+1,j),(i,j-1))):
                head = [] if l==10 else [var()]
                prev = [] if l==2 else [B[l-1,*inner]]
                cnf.append([E[i][j]] + [-p for p in prev] + head)
                if head:
                    z = A[l,i,j] = head[0]
                    s = [A[l,*small]] if (l,*small) in A else []
                    if s:
                        cnf.append([-s[0],z])
                    cnf.append([-z,-E[i][j]]+s)
                    if prev:
                        cnf.append([-z,prev[0]]+s)

# At least 280 red edges (minimum red degree 14), versus 284 peeling
# slots. Alternately peel the shortest edge at each lower endpoint and
# the shortest at each upper endpoint. A surviving edge at round r
# supports an inward path of order r+1 beginning at the endpoint of
# this round. Conversely any such path witnesses a surviving edge,
# by induction. Hence each nonempty slot removes exactly one edge.
def test_slots():
    rng = Random(606)
    for n in range(2,14):
        for _ in range(75):
            red = {(i,j) for i,j in combinations(range(n),2) if rng.getrandbits(1)}
            left, right = {}, {}
            for d in range(n):
                for i in range(n-d):
                    j = i+d
                    if not d:
                        left[i,j] = right[i,j] = 1
                    else:
                        edge = (i,j) in red
                        left[i,j] = max(left[i,j-1],1+edge*right[i+1,j])
                        right[i,j] = max(right[i+1,j],1+edge*left[i,j-1])
            for flip in range(2):
                counted = 0
                for r in range(1,n):
                    if (r+flip)%2:
                        counted += sum(left[i,n-1]>=r+1 for i in range(n-r))
                    else:
                        counted += sum(right[0,j]>=r+1 for j in range(r,n))
                assert counted==len(red)
test_slots()
for flip in range(2):
    missing = []
    for r in range(1,9):
        if (r+flip)%2:
            missing += [-L[r+1,i,N-1] for i in range(N-r)]
        else:
            missing += [-R[r+1,0,j] for j in range(r,N)]
    assert len(missing)==284
    atmost(missing,4)

two = {}
for i in V:
    for j in range(i+2,N):
        z = two[i,j] = var()
        for h in range(i+1,j):
            cnf.append([-E[i][h],-E[h][j],z])
for i in V:
    for j in range(i+4,N):
        for h in range(i+2,j-1):
            cnf.append([-E[i][j],-two[i,h],-two[h,j]])

Q,S = [[var() for i in V] for _ in range(2)]
anchor = [var() for i in V]
exactly(anchor,1)
for i in V:
    cnf += [[-anchor[i],Q[i]],[-Q[i],-S[i]]]
    incident = [E[i][j] for j in V if i!=j]
    atmost(incident,25)
    k = len(cnf)
    atmost([-e for e in incident],14)
    for c in cnf[k:]:
        c.append(-anchor[i])
    for j in V:
        if i!=j:
            cnf.append([-anchor[i],-S[j],E[i][j]])

P = (0,9,1,8,2,7,3,6,4,5)
for G in (Q,S):
    exactly(G,9)
    for i,j in combinations(V,2):
        cnf.append([-G[i],-G[j],-E[i][j]])

    # T[i,t] = at least t clique vertices in [0,i). These exact counts
    # select the ordered clique vertices and the rank of each outsider.
    T = {}
    yes = var()
    cnf.append([yes])
    for i in range(N+1):
        T[i,0] = yes
        for t in range(1,11):
            if t>i:
                T[i,t] = -yes
            else:
                z = T[i,t] = var()
                a,b,e = T[i-1,t],T[i-1,t-1],G[i-1]
                cnf.extend([[-a,z],[-b,-e,z],[-z,a,b],[-z,a,e]])

    near = [[var() for _ in range(9)] for x in V]
    for i in V:
        for t in range(9):
            if not t<=i<=N-9+t:
                continue
            # If i is member number t, near[x,t] is edge (x,i).
            guard = [-G[i],-T[i,t],T[i,t+1]]
            for x in V:
                if x!=i:
                    cnf.append(guard+[-near[x][t],E[x][i]])
                    cnf.append(guard+[near[x][t],-E[x][i]])
    for x in V:
        for t in range(10):
            guard = [G[x],-T[x,t],T[x,t+1]]
            for p in (P,tuple(9-j for j in P)):
                h = p.index(t)
                ranks = [p[v] for v in (h-1,h+1) if 0<=v<10]
                cnf.append(guard+[near[x][r-(r>t)] for r in ranks])

def verify(model):
    pos = set(v for v in model if v>0)
    B = [[i!=j and E[i][j] in pos for j in V] for i in V]
    D = [[int(i!=j and not B[i][j]) for j in V] for i in V]
    for _ in range(3,11):
        D = [[sum(D[j][h] for h in range(min(i,j)+1,max(i,j)))
              if i!=j and not B[i][j] else 0 for j in V] for i in V]
    I = sum(D[i][j] for i,j in combinations(V,2))
    Rn = sum(D[j][i] for i,j in combinations(V,2))
    C = sum(B[a][b] and B[b][c] and B[c][d] and B[d][e] and B[e][a]
            for a,b,c,d,e in combinations(V,5))
    print("CANDIDATE blue upper-triangle absolute-index masks",
          [sum(1<<j for j in range(i+1,N) if B[i][j]) for i in V],
          "Q,S,anchor",[[i for i in V if g[i] in pos] for g in (Q,S,anchor)],
          "degrees",[sum(row) for row in B],"I,R,C",I,Rn,C,flush=True)
    assert (I,Rn,C)==(0,0,0)

print("Degree-25 unrestricted two-clique encoding:",top,"variables",len(cnf),"clauses",flush=True)
excluded = []
unknown = []
def attempt(s,assumptions,seconds):
    timer = Timer(seconds,s.interrupt)
    timer.start()
    try:
        ans = s.solve_limited(assumptions=assumptions,expect_interrupt=True)
    finally:
        timer.cancel()
        timer.join()
        s.clear_interrupt()
    if ans:
        verify(s.get_model())
        raise SystemExit
    return ans

with Solver(name="g4",bootstrap_with=cnf) as solver:
    if attempt(solver,[],5) is False:
        print("Entire maximum-degree-25 branch UNSAT")
    else:
        # Constrain only the window containing Q and S. Every interleaving,
        # anchor choice, remaining position and unspecified color stays free.
        # Windows reflected about 19.5 are equivalent.
        for w in (18,20,22,25,29,34):
            for u in range((N-w)//2+1):
                if monotonic()-start>266:
                    break
                v = u+w
                if any(a<=u and v<=b for a,b in excluded):
                    continue
                ass = [-g[i] for i in V if i<u or i>=v for g in (Q,S)]
                ans = attempt(solver,ass,3.3 if w<=22 else 4.0)
                if ans is False:
                    excluded.extend([(u,v),(N-v,N-u)])
                else:
                    unknown.append((u,v))
                print("union window",u,v,"(right exclusive)",
                      "UNSAT" if ans is False else "UNKNOWN",
                      "elapsed",round(monotonic()-start,1),flush=True)
        maximal = sorted({(u,v) for u,v in excluded
                          if not any((a,b)!=(u,v) and a<=u and v<=b for a,b in excluded)})
        print("Maximal excluded union windows including reflections:",maximal)
        print("Unknown windows not subsequently covered:",
              [(u,v) for u,v in unknown if not any(a<=u and v<=b for a,b in maximal)])
```
