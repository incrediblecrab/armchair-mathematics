```python
from math import comb, isqrt
from time import monotonic
from importlib.util import find_spec
from sympy import primerange, Matrix, QQ

n, h = 8197, 4098
rs = sorted(n-int(p) for p in primerange(4099, n+1))
print("LLL backends:", {m: bool(find_spec(m)) for m in ("flint","fpylll")}, flush=True)

# For a first deviation in [s,g], put d_k=a_k-c where c=a_0.
# Each strip sum of the constant c is zero because every r>=6.
# Construct a FULL basis of the local congruence lattice: in each strip
# the last two columns are invertible, so their two integer lifts are free.
def basis(s, ends):
    D = ends[-1]-s+1
    B = [[int(i==j) for j in range(D)] for i in range(D)]
    for r in ends:
        p = n-r
        u = [(-1)**k*comb(r,r-k)%p for k in range(s,r+1)]
        v = [x*(r-2*k)**2%p for k,x in zip(range(s,r+1),u)]
        det = (u[-2]*v[-1]-u[-1]*v[-2])%p
        inv = pow(det,-1,p)
        j = r-s-1
        for row in B[:j]:
            U = -sum(x*y for x,y in zip(row[:j],u))%p
            V = -sum(x*y for x,y in zip(row[:j],v))%p
            row[j]   = ((U*v[-1]-V*u[-1])*inv+p//2)%p-p//2
            row[j+1] = ((V*u[-2]-U*v[-2])*inv+p//2)%p-p//2
        B[j][j] = B[j+1][j+1] = p
    if find_spec("fpylll"):
        try:
            from fpylll import IntegerMatrix, LLL
        except ImportError:
            pass
        else:
            A = IntegerMatrix.from_matrix(B)
            LLL.reduction(A,delta=.98)
            return [[int(A[i,j]) for j in range(D)] for i in range(D)]
    return [list(map(int,row)) for row in Matrix(B).lll(delta=QQ(49,50)).tolist()]

# Fraction-free Gram-Schmidt, including the target -1 as an extra row.
def gram(B):
    D = len(B)
    A = B+[[-1]*D]
    H = [[sum(x*y for x,y in zip(u,v)) for v in A] for u in A]
    det = [1]
    for i in range(D):
        p = H[i][i]
        assert p>0
        for j in range(i+1,D+1):
            for k in range(i+1,j+1):
                H[j][k] = (p*H[j][k]-H[j][i]*H[k][i])//det[-1]
        det.append(p)
    return H,det

def enumerate_box(B,H,det,c,width,limit=150000):
    D = len(B)
    z = [0]*D
    nodes = leaves = 0
    hits = {}
    class Cutoff(Exception): pass
    def visit(i,R):
        nonlocal nodes,leaves
        nodes += 1
        if nodes>limit: raise Cutoff
        if i<0:
            leaves += 1
            d = [sum(zj*row[k] for zj,row in zip(z,B) if zj)
                 for k in range(D)]
            if all(-1<=c+x<=1 for x in d):
                t = next((k for k in range(width) if d[k]),None)
                if t is not None: hits[t] = hits.get(t,0)+1
            return
        den = det[i+1]
        v = c*H[D][i]-sum(z[j]*H[j][i] for j in range(i+1,D) if z[j])
        S = isqrt(R*det[i])
        for x in range(-((S-v)//den),(v+S)//den+1):
            z[i] = x
            num = R*det[i]-(den*x-v)**2
            visit(i-1,num//den)
        z[i] = 0
    try:
        visit(D-1,D*det[-1])
    except Cutoff:
        return "CUTOFF",nodes,leaves,sorted(hits.items())
    return "exhausted",nodes,leaves,sorted(hits.items())

start = monotonic()
for g in (74,234,2606,6,18,180,204,404,438,1280,2024,3900):
    j = rs.index(g)
    s = (rs[j-1] if j else 0)+1
    # Add enough consecutive strips for a high combined determinant;
    # end at a short extension if possible.
    choices = [(q,rs[q]-s+1) for q in range(j,min(j+12,len(rs)))
               if 2 <= q-j+1 and rs[q]-s+1<=70]
    if not choices: continue
    q,D = next(((q,D) for q,D in choices
                if 2*(q-j+1)*(n-rs[q]).bit_length()>=D*3),
               max(choices,key=lambda a:(a[0]-j+1)/a[1]))
    tic = monotonic()
    B = basis(s,rs[j:q+1])
    H,det = gram(B)
    assert det[-1] == __import__("math").prod((n-r)**4 for r in rs[j:q+1])
    print("first strip",(s,g),"all ends",rs[j:q+1],"D",D,
          "reduction seconds",round(monotonic()-tic,2),flush=True)
    for c in (0,1):
        if c and 2*s>h+1: continue
        print(" c",c,"status/nodes/sphere leaves/local first-deviation offsets and counts",
              enumerate_box(B,H,det,c,g-s+1),flush=True)
    if monotonic()-start>210: break
```
