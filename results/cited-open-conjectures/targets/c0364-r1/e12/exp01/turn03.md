```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, product

# Self-contained: no files or state from previous runs.
def tableaux(A, B, C, visit=None, cap=None):
    if sum(A) + sum(B) != sum(C) or any(x > y for x, y in zip(A, C)):
        return 0
    cells = [(i,j) for i in range(len(C)) for j in range(C[i]-1,A[i]-1,-1)]
    grid, used = {}, [0]*len(B)
    def rec(k):
        if k == len(cells):
            if visit is not None:
                visit(tuple(tuple(grid[i,j] for j in range(A[i],C[i]))
                            for i in range(len(C))))
            return 1
        i,j = cells[k]
        lo = grid.get((i-1,j), -1) + 1
        hi = min(i, grid.get((i,j+1), len(B)-1))
        count = 0
        for t in range(lo,hi+1):
            if used[t] == B[t] or (t and used[t] == used[t-1]):
                continue
            grid[i,j] = t
            used[t] += 1
            count += rec(k+1)
            used[t] -= 1
            del grid[i,j]
            if cap is not None and count >= cap:
                return cap
        return count
    return rec(0)

@lru_cache(None)
def small_lr(A,B,C):
    return tableaux(A,B,C,cap=2)

def horns(n):
    H = set()
    for r in range(1,n):
        S = list(combinations(range(n),r))
        P = {I:tuple(x-i for i,x in reversed(list(enumerate(I)))) for I in S}
        bucket = {}
        for I in S:
            bucket.setdefault(sum(P[I]),[]).append(I)
        for I,J in product(S,repeat=2):
            for K in bucket.get(sum(P[I])+sum(P[J]),()):
                if small_lr(P[I],P[J],P[K]) == 1:
                    H.add((I,J,K))
    return H

H6,H7,H8 = map(horns,(6,7,8))
assert list(map(len,(H6,H7,H8))) == [521,2042,8499]

# Affine identities: coordinates lambda,mu,nu,constant. Do not equate
# complementary Horn slacks until the appropriate trace has been subtracted.
def e(i): return tuple(int(i==j) for j in range(25))
def add(*xs): return tuple(map(sum,zip(*xs)))
def neg(x): return tuple(-v for v in x)
L,U,V = [tuple(e(i+t) for i in range(8)) for t in (0,8,16)]
one,zero = e(24),(0,)*25
P = L,U,V
W = add(L[0],U[1],neg(V[1]))
gap = add(V[0],neg(V[1]))
D = add(V[0],neg(L[7]),neg(U[0]))
C = L[1:], U[:1]+U[2:], (add(V[0],neg(one)),)+V[2:]
# Auxiliary child for the delayed branch: relabel its marked lower two as
# a one and merge the first two rows. Only an injection is needed below.
S = L[1:], (add(U[0],one),)+U[2:], V[:1]+V[2:]
def slack(B,h):
    I,J,K=h
    return add(*(B[0][i] for i in I),*(B[1][j] for j in J),
               *(neg(B[2][k]) for k in K))
def trace(B): return slack(B,(tuple(range(len(B[0]))),)*3)
assert trace(C) == trace(S) == add(trace(P),neg(W),one)

bounds, sbounds = Counter(), Counter()
tc, ts = [], []
for h in sorted(H7):
    I,J,K = h
    a,b = int(0 in J),int(0 in K)
    assert a >= b
    lift = lambda T: tuple(i+int(i!=0) for i in T)
    h8 = ((0,)+tuple(i+1 for i in I),tuple(sorted((1,)+lift(J))),
          tuple(sorted((0 if a>b else 1,)+lift(K))))
    assert h8 in H8
    q = slack(P,h8)
    assert q == add(slack(C,h),W,neg(one) if b else zero,neg(gap) if a>b else zero)
    assert q == add(slack(S,h),W,neg(one) if a else zero,neg(gap) if a>b else zero)
    parent_lb = 2 if len(I)+1 <= 6 else 1
    bc = parent_lb-1+b+int(a>b)  # C: nu1 > nu2
    bs = parent_lb-1+a           # S: nu1 >= nu2 suffices
    bounds[len(I),bc] += 1
    sbounds[len(I),bs] += 1
    if bc == 0: tc.append((h,h8))
    if bs == 0: ts.append((h,h8))
assert tc == ts and len(tc) == 1
h,h8 = tc[0]
for B in (C,S):
    assert add(slack(B,h),one) == add(trace(B),D)
assert slack(P,h8) == add(trace(P),D)
print("Merged child lower bounds (rank,bound):",sorted(bounds.items()))
print("Marked child lower bounds (rank,bound):",sorted(sbounds.items()))
print("Only possible tight pair, zero-based:",tc[0],"equation: nu1-lambda8-mu1=1")

for I,J,K in H6:
    assert (I,tuple(j+1 for j in J),tuple(k+1 for k in K)) in H7
dual = tuple(neg(l) for l in L[::-1]),V,U
def comp(T): return tuple(i for i in range(8) if i not in T)
for I,J,K in H8:
    hdual = comp(tuple(7-i for i in I)),comp(K),comp(J)
    assert hdual in H8
    assert slack(dual,hdual) == add(slack(P,(I,J,K)),neg(trace(P)))
assert add(dual[0][0],dual[1][0],neg(dual[2][0])) == D
print("Exceptional tie gives dual delta1=1; dual second input has gap nu1-nu2.")

def cost(p): return sum(t*(t-1)//2 for t in Counter(p).values())
def parts(g): return tuple(sum(g[i:]) for i in range(len(g)+1))
pats = [p for g in product((0,1),repeat=7) if cost(p:=parts(g))<=9]
ls = Counter((cost(p),cost(p[1:])) for p in pats if p[0]>p[1])
us = Counter((cost(p),cost(p[:1]+p[2:]),p[0]>p[1],p[1]>p[2]) for p in pats)
vs = Counter((cost(p),cost((p[0]+extra-1,)+p[2:]))
             for p in pats if p[0]>p[1] for extra in (0,1))
dims, d2 = Counter(), Counter()
for ((x,X),nx),((y,Y,g1,g2),ny),((z,Z),nz) in product(ls.items(),us.items(),vs.items()):
    if x+y+z>13: continue
    d = 15-X-Y-Z
    dims[d] += nx*ny*nz
    assert d>=2
    if d==2:
        d2[g1,g2] += nx*ny*nz
        assert g1 and g2
print("Strict merged-child dimension bounds, support cells before feasibility:",sorted(dims.items()))
print("Bound 2, (mu1>mu2,mu2>mu3):",dict(d2))

lower = add(U[0],neg(V[0]),L[1],one)
delta2 = slack(P,((0,1),)*3)
assert lower == add(delta2,one,neg(W))
assert ((0,1),)*3 in H8

# Exhaust every LR inequality for changing row 2's leftmost two to one
# and row p's rightmost one to two, starting in the merged branch.
for p in range(2,8):
    A = [[0]*8 for _ in range(8)]
    A[1][:2], A[p][:2] = [1,-1],[-1,1]
    assert not any(map(sum,A)) and not any(map(sum,zip(*A)))
    losses = {}
    for i,j in product(range(8),repeat=2):
        f = A[i][j]
        if f<0: losses["entry",i,j]=f
        if i:
            f = sum(A[i-1][:j])-sum(A[i][:j+1])
            if f<0: losses["column",i,j]=f
        if j:
            f = sum(A[k][j-1] for k in range(i))-sum(A[k][j] for k in range(i+1))
            if f<0: losses["ballot",i,j]=f
    expected = {("entry",1,1),("entry",p,0),("column",1,0)}
    if p<7: expected.add(("column",p+1,1))
    expected.update(("ballot",i,2) for i in range(2,p+1))
    assert losses == dict.fromkeys(expected,-1)
print("Slide losses verified in all six rows. Old margins: mu2, selected",
      "one-count, 1, next-row one-column slack + selected one-count,",
      "and at least mu2-mu3. Lower one-count summed over rows = delta2 >= 2.")

# Independent entry-by-entry check of the actual seven counts, including
# instances where the merged branch is forbidden. Verify the injections
# by comparing the constructed tableaux to the entire parent enumeration.
for g,v in product((0,1),repeat=2):
    l = (6+g,6,5,4,3,2,1,0)
    u = (6+g+v,6,5,4,3,2,1,0)
    n = (11+g+v,11+g,9,7,6,5,3,2)
    assert l[0]+u[1]-n[1]==1
    classes = [set() for _ in range(7)]
    def collect(T):
        loc = [i-1 for i in range(2,8) for t in T[i] if t==1]
        assert len(loc)<=1
        classes[loc[0] if loc else 0].add(T)
    count = tableaux(l,u,n,collect)
    counts = tuple(map(len,classes))
    assert sum(counts)==count
    if g and v:
        cm = tableaux(l[1:],u[:1]+u[2:],(n[0]-1,)+n[2:])
        assert cm==counts[0]
        for T in classes[0]:
            eligible = [p for p in range(2,8) if 0 in T[p]]
            assert eligible
            for p in eligible:
                R = list(T)
                R[1] = tuple(sorted((0,)+T[1][:-1]))  # last entry is a two
                R[p] = tuple(sorted(T[p][1:]+(1,)))   # first entry is a one
                assert tuple(R) in classes[p-1]
    marked = set()
    tableaux(l[1:],(u[0]+1,)+u[2:],n[:1]+n[2:],marked.add)
    if g+v:
        images = set()
        for T in marked:
            p = next(i for i in range(1,7) if 0 in T[i])
            R = [(0,)*(n[0]-l[0]), (0,)*g+(1,)*(u[1]-1)]
            for i in range(1,7):
                row = tuple(t+int(t>0) for t in T[i])
                R.append(tuple(sorted(row[1:]+(1,))) if i==p else row)
            R = tuple(R)
            assert R in classes[p]
            images.add(R)
        assert len(images)==len(marked)
    print("g_lambda,g_nu =", (g,v), "counts (merged,p=3..8) =",counts,
          "total =",count,"auxiliary marked-child coefficient =",len(marked))
```
