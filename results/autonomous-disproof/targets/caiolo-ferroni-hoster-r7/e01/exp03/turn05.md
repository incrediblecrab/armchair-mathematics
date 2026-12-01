```python
from math import comb, factorial
from time import monotonic

def endpoints(r,p):
    d = (r-1)//2
    q = [[1]]
    pw = [p**i for i in range(r+1)]
    for j in range(1,r+1):
        a = q[-1]
        q.append([1]+[a[i-1]+pw[i]*a[i] for i in range(1,j)]+[1])
    def gamma(h):
        rows = [[1]]
        for j in range(1,r+1):
            top = int(j==r)
            v = [0]*min(d+1,j+1-top)
            for i,u in enumerate(rows):
                gap = j-i
                m = (1 if top else q[r-i][gap] if i else
                     sum(c*q[a][j] for a,c in ((r,1),(r-1,h-p-1),(r-2,p-h)) if j<=a))
                if not gap%2: m = -m
                width,s = gap+1-top,0
                for k in range(len(v)):
                    if k<len(u): s += u[k]
                    if 0<=k-width<len(u): s -= u[k-width]
                    v[k] += m*s
            if not top: rows.append(v)
        g = []
        for j in range(d+1):
            g.append(v[j]-sum(b*comb(r-1-2*i,j-i) for i,b in enumerate(g)))
        return g
    a = gamma(2)
    return a, gamma(p) if p!=2 else a

def minors(g):
    # Leading principal minors of Bez(G,G'), using (G(x)G'(y)-G(y)G'(x))/(x-y).
    d = len(g)-1
    v = [i*g[i] for i in range(1,d+1)]+[0]
    b = [[0]*d for _ in range(d)]
    for i in range(1,d+1):
        for j in range(i):
            c = g[i]*v[j]-g[j]*v[i]
            for k in range(i-j):
                b[i-1-k][j+k] += c
    original = b
    out,prev = [],1
    while b:
        x = b[0][0]
        if x==0:
            from sympy import Matrix
            B = Matrix(original)
            return [int(B[:i,:i].det()) for i in range(1,d+1)]
        out.append(x)
        s = len(b)
        b = [[(x*b[i][j]-b[i][0]*b[0][j])//prev for j in range(1,s)] for i in range(1,s)]
        prev = x
    return out

def diffs(v):
    a = []
    while v:
        a.append(v[0])
        v = [y-x for x,y in zip(v,v[1:])]
    return a

def power_coeffs(v):
    v = diffs(v)
    u = [v[-1]//factorial(len(v)-1)]
    for i in range(len(v)-2,-1,-1):
        assert v[i]%factorial(i)==0
        u = [v[i]//factorial(i)-i*u[0]]+[a-i*b for a,b in zip(u,u[1:])]+[u[-1]]
    return u

def cone(c,strict,depth=0):
    # Positive-orthant check for a homogeneous binary form, subdividing if needed.
    if min(c[0],c[-1])<int(strict): return False
    if min(c)>=0: return True
    if depth==8: return False
    m = len(c)-1
    left = [sum(comb(m-j,k-j)*c[j] for j in range(k+1)) for k in range(m+1)]
    right = [sum(comb(j,k)*c[j] for j in range(k,m+1)) for k in range(m+1)]
    return cone(left,strict,depth+1) and cone(right,strict,depth+1)

assert minors([1,4,1]) == [14,12]
assert endpoints(7,3)[0] == [2931568640,13673100191,12312525360,1121729050]
start = monotonic()
for r in range(8,19):
    d = (r-1)//2
    m = 2*d
    # Each endpoint flag count has p-degree <= binom(r,2):
    # the unconstrained Gaussian flag degree is the sum of products of
    # distinct block sizes; lowering the first ambient dimension by one
    # offsets the extra degree of the linear multiplier. Each order-k
    # Bezout minor has degree 2k in the gamma entries.
    D = m*comb(r,2)
    cols = [[] for _ in range(d+m+1)]
    for p in range(2,D+3):
        if p%8==0 and monotonic()-start>210:
            print("time budget at rank",r,"last completed interpolation node",p-1,flush=True)
            raise SystemExit
        a,b = endpoints(r,p)
        e = minors(a)
        dets = [e[-1]]+[minors([x+w*y for x,y in zip(a,b)])[-1] for w in range(1,m+1)]
        coeff = power_coeffs(dets)
        assert coeff[-1] == minors(b)[-1]
        for col,val in zip(cols,e+coeff): col.append(val)
    tab = [diffs(col) for col in cols]
    anchor = all(c[0]>0 and min(c)>=0 for c in tab[:d])
    raw = True
    first_fail = None
    nonzeros = 0
    for i,row in enumerate(zip(*tab[d:])):
        raw &= min(row)>=0
        nonzeros += sum(x!=0 for x in row)
        if not cone(row,i==0):
            first_fail = i
            break
    print("full rank",r,"degree bound",D,"anchor SPD for every integer p>=2",anchor,
          "all raw mixed coefficients nonnegative",raw,"first unresolved Newton order",first_fail,
          "nonzero pencil coefficients through checked order",nonzeros,
          "seconds",round(monotonic()-start,1),flush=True)
    if r==8:
        print("rank 8 binary case: gamma, leading Bezout minors",a0:=endpoints(8,2)[0],minors(a0),flush=True)
    # If anchor and cone pass: all integer p>=2 have Bez(A,A') positive
    # definite; the determinant cannot vanish anywhere on the segment from
    # A to B. Inertia is constant, so every intermediate G has simple real roots.
```
