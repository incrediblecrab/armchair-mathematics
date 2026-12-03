```python
from itertools import combinations
from functools import lru_cache
from time import monotonic
from pysat.solvers import Solver

# Put all interior deficit into a strict middle clique of width m. On the
# five widths (s,k,m,k,z) the middle interfaces are blue iff j>=i and
# j>=i+k-m, respectively. Their product transmits m ordered ranks.
# The same profile works for any b>=5 by inserting full upper triangles.
# The two endpoint words are unrestricted: x[i],y[l] in 0..m. The first
# interface is blue iff h>=x[i], the last iff h<k-m+y[l]. Closure is red
# iff x[i]<y[l]. Extra high/low full-clique vertices cannot appear on a
# cross-block red path: its outermost cross edge already excludes them.
class Formula:
    def __init__(self):
        self.n = 0
        self.cl = []
    def new(self):
        self.n += 1
        return self.n
    def grid(self,r,c):
        return [[self.new() for _ in range(c)] for _ in range(r)]

def make(k,s,m,z):
    f = Formula()
    A,B,C = f.grid(s,m),f.grid(m,z),f.grid(s,z)
    for i in range(s):
        for h in range(m-1):
            f.cl.append([-A[i][h],A[i][h+1]])
    for l in range(z):
        for h in range(m-1):
            f.cl.append([-B[h+1][l],B[h][l]])
    for i,row in enumerate(A):
        for l in range(z):
            for h in range(m):
                f.cl.append([-row[h],-B[h][l],-C[i][l]])
    # Direct local endpoint tests. For any p vertices on the first side
    # and q=k+1-p in the next clique, reflection is the easier orientation:
    # in the first min(p,q) selected rows we need x>=q,q-1,... . The q
    # smallest right vertices are optimal. Reverse the order at the other end.
    def local(rows):
        w = len(rows)
        for p in range(1,w+1):
            q = k+1-p
            if q>m:
                continue
            r = min(p,q)
            for I in combinations(range(w-p+r),r):
                f.cl.append([rows[i][q-j-1] for j,i in enumerate(I)])
    local(A)
    local([[B[h][l] for h in reversed(range(m))] for l in reversed(range(z))])

    # Exact inner-path order on a first--last red edge. After deleting the
    # starting endpoint we either retain such an edge, or continue wholly
    # in a terminal pair. Compute all possibilities, not just rectangles.
    w = (s,m,m,z)
    vs = [(g,h) for g,ww in enumerate(w) for h in range(ww)]
    n = len(vs)
    pos = {(0,1):A,(2,3):B,(0,3):C}
    one = f.new()
    f.cl.append([one])
    E = [[0]*n for _ in vs]
    for i,(g,h) in enumerate(vs):
        for j in range(i+1,n):
            v,l = vs[j]
            if g==v:
                E[i][j] = one
            elif (g,v) in pos:
                E[i][j] = -pos[g,v][h][l]
    D = F = E
    def extend(edge,tails,final):
        ts = set(tails)-{0}
        if not ts:
            return 0
        if one in ts or edge in ts:
            if final:
                f.cl.append([-edge])
            return edge
        target = [] if final else [f.new()]
        for t in sorted(ts):
            f.cl.append([-edge,-t]+target)
        return 0 if final else target[0]
    for t in range(3,k+2):
        ll,rr = [[0]*n for _ in vs],[[0]*n for _ in vs]
        for i in range(n):
            for j in range(i+t-1,n):
                if E[i][j]:
                    ll[i][j] = extend(E[i][j],(F[h][j] for h in range(i+1,j)),t==k+1)
                    rr[i][j] = extend(E[i][j],(D[i][h] for h in range(i+1,j)),t==k+1)
        D,F = ll,rr
    return f,A,B

def recount(k,b,s,m,z,x,y):
    # Rebuild the full upper-triangular adjacency, including the vertices
    # omitted from the SAT model. Determine closure independently by product.
    widths = [s]+[k]*(b-4)+[m,k,z]
    mats = []
    for g,(u,v) in enumerate(zip(widths,widths[1:])):
        if g==0:
            mat = [[int(j>=x[i]) for j in range(v)] for i in range(u)]
        elif g==b-2:
            mat = [[int(i<k-m+y[j]) for j in range(v)] for i in range(u)]
        else:
            mat = [[int(j>=i+k-u) for j in range(v)] for i in range(u)]
        mats.append(mat)
    reach = mats[0]
    for mat in mats[1:]:
        reach = [[sum(a*b for a,b in zip(row,col)) for col in zip(*mat)] for row in reach]
    assert all(bool(reach[i][l])==(x[i]<y[l]) for i in range(s) for l in range(z))
    vs = [(g,h) for g,w in enumerate(widths) for h in range(w)]
    n = len(vs)
    U = [[0]*n for _ in vs]
    for i,(g,h) in enumerate(vs):
        for j in range(i+1,n):
            v,l = vs[j]
            if v==g+1:
                U[i][j] = mats[g][h][l]
            elif g==0 and v==b-1:
                U[i][j] = int(reach[h][l]==0)
            else:
                U[i][j] = int(v!=g)
    E = [[int(i<j and not U[i][j]) for j in range(n)] for i in range(n)]
    D = F = E
    for _ in range(3,k+2):
        ll,rr = [[0]*n for _ in vs],[[0]*n for _ in vs]
        for j in range(n):
            su = 0
            for i in reversed(range(j)):
                ll[i][j] = E[i][j]*su
                su += F[i][j]
        for i in range(n):
            su = 0
            for j in range(i+1,n):
                rr[i][j] = E[i][j]*su
                su += D[i][j]
        D,F = ll,rr
    edges = [[j for j in range(i+1,n) if U[i][j]] for i in range(n)]
    blue = 0
    for i in range(n):
        prev = U[i][:]
        for _ in range(b-2):
            nxt = [0]*n
            for h,val in enumerate(prev):
                if val:
                    for j in edges[h]:
                        nxt[j] += val
            prev = nxt
        blue += sum(prev[j] for j in edges[i])
    return n,(sum(map(sum,D)),sum(map(sum,F)),blue)

start = monotonic()
for k in (8,10,11,12,13,14,15,16,17):
    for slack in ((1,) if k<=10 else (0,1)):
        d = (k+1)//2+slack
        # Try genuinely unequal interiors, not the already tested m=k.
        shapes = sorted([(k-ds,k-(d-ds-dz),k-dz)
                         for ds in range(1,d) for dz in range(ds,d-ds)],
                        key=lambda w:(abs(w[0]-w[2]),abs(w[1]-w[0]),-w[1]))
        unsat,unknown = [],[]
        for s,m,z in shapes:
            if monotonic()-start>240:
                print("cutoff",k,slack,"UNSAT",unsat,"UNKNOWN",unknown,
                      "unrun starting with",(s,m,z),flush=True)
                raise SystemExit
            f,A,B = make(k,s,m,z)
            with Solver(name='cadical195',bootstrap_with=f.cl) as sol:
                sol.conf_budget(18000 if slack else 10000)
                ans = sol.solve_limited()
                if ans:
                    model = set(sol.get_model())
                    x = [sum(e not in model for e in row) for row in A]
                    y = [sum(row[l] in model for row in B) for l in range(z)]
            if ans:
                counts = [recount(k,b,s,m,z,x,y) for b in (5,7)]
                assert all(n==k*(2*b-1)//2-slack and c==(0,0,0)
                           for b,(n,c) in zip((5,7),counts))
                print("VERIFIED a",k+1,"N minus",slack,"(s,m,z)",(s,m,z),
                      "x",x,"y",y,"b=5,7 certificates",counts,flush=True)
                if slack==0:
                    raise SystemExit
                break
            (unsat if ans is False else unknown).append((s,m,z))
        print("k",k,"slack",slack,"UNSAT",unsat,"UNKNOWN",unknown,
              "seconds",round(monotonic()-start,1),flush=True)
```
