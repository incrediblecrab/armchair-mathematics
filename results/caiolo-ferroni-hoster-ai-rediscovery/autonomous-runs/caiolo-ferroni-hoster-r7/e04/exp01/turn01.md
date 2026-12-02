```python
from functools import cache
from math import comb, factorial
from fractions import Fraction
from time import monotonic

# A flag with proper ranks J contributes (-1)^(r-1-|J|) times
# a product of gap polynomials g_n: sum Theorem 4.9 over stable
# sets disjoint from J, independently on each unoccupied run.
@cache
def gap(n):
    return tuple((-1)**i * comb(n-i, i) for i in range(n//2+1))

@cache
def stir(n, k):
    if k < 0 or k > n:
        return 0
    if n == 0:
        return int(k == 0)
    return k*stir(n-1, k) + stir(n-1, k-1)

@cache
def assign(n, k, m):
    # Assign to k labelled boxes; the k-m boxes without universals
    # must each receive at least one vertex of this color.
    return sum((-1)**z * comb(k-m, z) * (k-z)**n for z in range(k-m+1))

@cache
def contract(i, j, l, k):
    # i!j!l![X^i Y^j Z^l] C^k/k!
    ans = 0
    for m in range(max(0, k-min(i,j)), min(l,k)+1):
        a = stir(l,m)
        if a:
            num = a * assign(i,k,m) * assign(j,k,m)
            den = factorial(k-m)
            assert num % den == 0
            ans += num//den
    return ans

def addprod(dst, a, b, scale=1):
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                dst[i+j] += scale*x*y

# (p,q,k) means the last flat uses exactly p,q labelled vertices
# in k mixed blocks, no singletons counted in its support.
# Its rank is p+q-k. A already sums over all such last flats.
A = {(0,0,0): (1,)}
byrank = [[(0,0,0,(1,))]]
def extend(n):
    layer = []
    for p in range(1,n+1):
        for q in range(max(p,n+1-p),n+1):
            k = p+q-n
            dest = [0]*(n//2+1)
            for u, prev in enumerate(byrank):
                acc = [0]*(u//2+1)
                for c,d,l,poly in prev:
                    if c>p or d>q:
                        continue
                    mult = contract(p-c,q-d,l,k)
                    if mult:
                        mult *= comb(p,c)*comb(q,d)
                        for z, v in enumerate(poly):
                            acc[z] += mult*v
                addprod(dest, acc, gap(n-u), -1)
            val = tuple(dest)
            A[p,q,k] = val
            layer.append((p,q,k,val))
            if q != p:
                A[q,p,k] = val
                layer.append((q,p,k,val))
    byrank.append(layer)

def basis(r):
    n = r-1
    B = [[[0]*(n//2+1) for _ in range(r)] for _ in range(r)]
    for j in range(n+1):
        for p,q,k,poly in byrank[j]:
            addprod(B[p][q], poly, gap(n-j), (-1)**n)
    return B

def shifted(B,h,l):
    r = len(B)
    def translate(rows, a):
        out = []
        for u in range(r):
            row = [[0]*len(B[0][0]) for _ in range(r)]
            for delta in range(min(a,r-1-u)+1):
                m = comb(a,delta)
                for j, poly in enumerate(rows[u+delta]):
                    for z,x in enumerate(poly):
                        row[j][z] += m*x
            out.append(row)
        return out
    # The returned matrix is transposed; its [0][0] is unchanged.
    return translate(list(zip(*translate(B,h))),l)

def signed_eval(P, a, b):
    # b^deg(P) P(-a/b), exactly
    v, bp = P[-1], 1
    for c in reversed(P[:-1]):
        bp *= b
        v = -a*v + bp*c
    return v

def separators(polys,r,mesh):
    s = (r-1)//2
    if not all(P[0]>0 and P[-1]>0 for P in polys):
        return None
    tests = set()
    for e in range(-2*r,5):
        base = Fraction(2**max(e,0),2**max(-e,0))
        for j in range(mesh):
            tests.add(base*Fraction(mesh+j,mesh))
    cuts = []
    for v in sorted(tests):
        sg = (-1)**(len(cuts)+1)
        if all(sg*signed_eval(P,v.numerator,v.denominator)>0 for P in polys):
            cuts.append(v)
            if len(cuts)==s-1:
                return tuple(map(str,cuts))
    return None

start = monotonic()
for n in range(1,25):
    extend(n)
    r = n+1
    if r<5:
        continue
    B = basis(r)
    groups = []
    anchors = []
    for h in range(1,(r+1)//2+1):
        Q = shifted(B,h,r+1-h)
        assert Q[0][0][0]>0
        groups.append([tuple(P) for row in Q for P in row if any(P)])
        anchors.append(tuple(Q[0][0]))
    # At (1,r) the matroid is Boolean, so H* is Eulerian.
    boolH = [sum(v*comb(n-2*j,i-j) for j,v in enumerate(anchors[0])
                 if 0<=i-j<=n-2*j) for i in range(n+1)]
    assert sum(boolH)==factorial(r) and boolH[0]==boolH[-1]==1
    allP = list(dict.fromkeys(P for group in groups for P in group))
    cuts = separators(allP,r,1) or separators(allP,r,8)
    if cuts is None:
        cuts = [separators(g,r,1) or separators(g,r,16) for g in groups]
    print("r",r,"nonzero",sum(map(len,groups)),"cuts (-t)",cuts,
          "seconds",round(monotonic()-start,1),flush=True)
    if r in (5,8,13,20,25):
        print("  balanced boundary gamma",anchors[-1],flush=True)
    if monotonic()-start>175:
        break
```
