```python
from itertools import accumulate
from time import monotonic
from pysat.solvers import Solver

# Look for a repeatable witness within the same interface family. A reflexive
# transitive full-to-full blue interface M has M^r=M for every r>=1. Close
# the first and last interfaces under M; this can only remove red local edges
# and does not change the first-to-last Boolean product. First try M[i,j]=(i<=j).
class Formula:
    def __init__(self):
        self.n = 0
        self.cl = []
    def var(self):
        self.n += 1
        return self.n
    def grid(self,r,c):
        return [[self.var() for _ in range(c)] for _ in range(r)]

def no_red(f,k,widths,interfaces):
    one = f.var()
    f.cl.append([one])
    vs = [(g,h) for g,w in enumerate(widths) for h in range(w)]
    n = len(vs)
    E = [[0]*n for _ in vs]
    for i,(g,h) in enumerate(vs):
        for j in range(i+1,n):
            v,l = vs[j]
            if g == v:
                E[i][j] = one
            elif (g,v) in interfaces:
                E[i][j] = -interfaces[g,v][h][l]
    D = F = E
    def extend(edge,tails,final):
        ts = set(tails)-{0}
        if not ts:
            return 0
        if one in ts or edge in ts:
            if final:
                f.cl.append([-edge])
            return edge
        out = [] if final else [f.var()]
        for t in sorted(ts):
            f.cl.append([-edge,-t]+out)
        return 0 if final else out[0]
    for t in range(3,k+2):
        ll = [[0]*n for _ in vs]
        rr = [[0]*n for _ in vs]
        for i in range(n):
            for j in range(i+t-1,n):
                if E[i][j]:
                    ll[i][j] = extend(E[i][j],(F[h][j] for h in range(i+1,j)),t==k+1)
                    rr[i][j] = extend(E[i][j],(D[i][h] for h in range(i+1,j)),t==k+1)
        D,F = ll,rr

def make(k,s,z,tri):
    f = Formula()
    A,B,C = f.grid(s,k),f.grid(k,z),f.grid(s,z)
    M = None if tri else f.grid(k,k)
    no_red(f,k,(s,k,k,z),{(0,1):A,(2,3):B,(0,3):C})
    if tri:
        for i in range(s):
            for h in range(k-1):
                f.cl.append([-A[i][h],A[i][h+1]])
        for l in range(z):
            for h in range(k-1):
                f.cl.append([-B[h+1][l],B[h][l]])
    else:
        no_red(f,k,(k,k),{(0,1):M})
        for h in range(k):
            f.cl.append([M[h][h]])
            for j in range(k):
                if j == h:
                    continue
                for l in range(k):
                    if l != j and l != h:
                        f.cl.append([-M[h][j],-M[j][l],M[h][l]])
                for i in range(s):
                    f.cl.append([-A[i][h],-M[h][j],A[i][j]])
                for l in range(z):
                    f.cl.append([-M[h][j],-B[j][l],B[h][l]])
    for i in range(s):
        for l in range(z):
            for h in range(k):
                f.cl.append([-A[i][h],-B[h][l],-C[i][l]])
    return f,A,M,B

def recount(k,b,s,z,A,M,B,slack):
    sizes = [s]+[k]*(b-2)+[z]
    n = sum(sizes)
    assert n == k*(2*b-1)//2-slack
    matrices = [A]+[M]*(b-3)+[B]
    reach = [1<<i for i in range(s)]
    for mat in matrices:
        after = []
        for mask in reach:
            row = 0
            for j,val in enumerate(mat):
                if mask>>j&1:
                    row |= val
            after.append(row)
        reach = after
    vs = [(g,h) for g,w in enumerate(sizes) for h in range(w)]
    U = [[0]*n for _ in vs]
    for i,(g,h) in enumerate(vs):
        for j in range(i+1,n):
            v,l = vs[j]
            if v == g+1:
                U[i][j] = (matrices[g][h]>>l)&1
            elif g == 0 and v == b-1:
                U[i][j] = 1-((reach[h]>>l)&1)
            else:
                U[i][j] = int(v!=g)
    E = [[int(i<j and not U[i][j]) for j in range(n)] for i in range(n)]
    D = F = E
    for t in range(3,k+2):
        ll,rr = [[0]*n for _ in vs],[[0]*n for _ in vs]
        for j in range(n):
            subtotal = 0
            for i in reversed(range(j)):
                if E[i][j]:
                    ll[i][j] = subtotal
                subtotal += F[i][j]
        for i in range(n):
            subtotal = 0
            for j in range(i+1,n):
                if E[i][j]:
                    rr[i][j] = subtotal
                subtotal += D[i][j]
        D,F = ll,rr
    edges = [[j for j in range(i+1,n) if U[i][j]] for i in range(n)]
    blue = 0
    for i in range(n):
        P = U[i][:]
        for _ in range(b-2):
            Q = [0]*n
            for h,val in enumerate(P):
                if val:
                    for j in edges[h]:
                        Q[j] += val
            P = Q
        blue += sum(P[j] for j in edges[i])
    counts = sum(map(sum,D)),sum(map(sum,F)),blue
    assert counts == (0,0,0), (b,counts)
    return (n,counts)

def search(k,slack,tri,budget):
    D = (k+1)//2+slack
    stats = []
    for ds in range(D//2,0,-1):
        dz = D-ds
        s,z = k-ds,k-dz
        f,A,M,B = make(k,s,z,tri)
        with Solver(name='cadical195',bootstrap_with=f.cl) as sol:
            sol.conf_budget(budget)
            res = sol.solve_limited()
            stats.append((ds,dz,"SAT" if res else "UNSAT" if res is False else "UNKNOWN"))
            if res:
                model = set(sol.get_model())
                def rows(X):
                    return [sum(1<<j for j,e in enumerate(row) if e in model) for row in X]
                A,B = rows(A),rows(B)
                M = [((1<<k)-(1<<i)) for i in range(k)] if tri else rows(M)
                counts = [recount(k,b,s,z,A,M,B,slack) for b in (5,7)]
                print("REPEATABLE", "a",k+1,"N minus",slack,"end sizes",(s,z),
                      "A,M,B blue masks by row, low bit is first column",A,M,B,
                      "independent (order,(direct,reflected,blue)) at b=5,7",counts,flush=True)
                return True
    print("k",k,"slack",slack,"upper triangular" if tri else "arbitrary idempotent preorder",
          "end deficits and decisions",stats,flush=True)
    return False

started = monotonic()
for k in range(4,21):
    if monotonic()-started > 228:
        print("cutoff before k",k,flush=True)
        break
    # The exact-threshold all-family exclusions already cover k<=10.
    if k>10:
        if search(k,0,True,12000) or search(k,0,False,16000):
            break
    if not search(k,1,True,18000):
        search(k,1,False,25000)
```
