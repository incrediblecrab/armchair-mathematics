```python
from itertools import combinations
from math import factorial, prod
from time import monotonic
from importlib.util import find_spec
from ctypes.util import find_library

if find_spec("gmpy2"):
    from gmpy2 import mpz as Z
elif find_spec("flint"):
    from flint import fmpz as Z
else:
    Z = int
print("integer backend:", Z, "GMP:", find_library("gmp"),
      "FLINT:", find_library("flint"), flush=True)

def maximal(p, r, s):
    A = [[p[s+i+j] for j in range(r+2)] for i in range(r)]
    prev = Z(1)
    for k in range(r-1):
        pivot = A[k][k]
        assert pivot
        for i in range(k+1, r):
            c = A[i][k]
            for j in range(k+1, r+2):
                A[i][j] = (pivot*A[i][j] - c*A[k][j]) // prev
        prev = pivot
    D = A[-1][r-1]
    assert D
    U = [[0, 0] for _ in range(r)]
    for i in reversed(range(r)):
        for e in range(2):
            U[i][e] = (D*A[i][r+e] -
                       sum(A[i][j]*U[j][e] for j in range(i+1, r))) // A[i][i]
    for h, k in combinations(range(r+2), 2):
        if h == r:
            z = D
        elif k >= r:
            z = (-1)**(r-1-h) * U[h][r+1-k]
        else:
            z = ((-1)**(h+k+1) *
                 (U[h][0]*U[k][1] - U[h][1]*U[k][0])) // D
        yield z

def interp(values):
    dif = values[:]
    newton = []
    fac = 1
    for j in range(len(values)):
        if j: fac *= j
        q, rem = divmod(dif[0], fac)
        assert not rem
        newton.append(q)
        dif = [b-a for a,b in zip(dif,dif[1:])]
    c = [newton[-1]]
    for j in reversed(range(len(newton)-1)):
        l = j+1
        c = [newton[j]-l*c[0]] + [a-l*b for a,b in zip(c,c[1:])] + [c[-1]]
    return c

def run(r,s):
    start = monotonic()
    d = r*(r-1)//2
    holes = list(combinations(range(r+2), 2))
    DD = [d+r*s+(r+1)*(r+2)//2-h-k for h,k in holes]
    low = [r-int(s==0 and h!=0) for h,k in holes]
    L = max(DD)
    nmax = 2*r+s
    M = (L+1)*(L+1+nmax)**(nmax-1)
    nb = ((2*factorial(r)*M**r).bit_length()+7)//8
    B = Z(1) << (8*nb)
    half = int(B)//2
    offsets = {D: int.from_bytes((half.to_bytes(nb,"little"))*(D+1),"little")
               for D in set(DD)}
    data = [[] for _ in holes]
    for x in range(1,L+2):
        p = [Z(1)] + [x*prod(x+h*B+n-h for h in range(1,n))
                       for n in range(1,nmax+1)]
        for idx,z in enumerate(maximal(p,r,s)):
            D,w = DD[idx],low[idx]
            z,rem = divmod(int(z),x**w)
            assert rem == 0
            data[idx].append((z+offsets[D]).to_bytes((D+1)*nb,"little"))
    print("evaluated",r,s,"seconds",round(monotonic()-start,2),flush=True)
    pos = zero = neg = unexpected = 0
    smallest = sample = None
    for idx,(h,k) in enumerate(holes):
        w,D = low[idx],DD[idx]
        for u in range(9,D-8):
            degree = D-w-u
            if degree >= 0:
                vals = [int.from_bytes(y[u*nb:(u+1)*nb],"little")-half
                        for y in data[idx][:degree+2]]
                c = interp(vals[:-1])
                assert sum(z*(degree+2)**i for i,z in enumerate(c)) == vals[-1]
            else:
                c = []
            for t in range(min(D-u-9,D-d-7)+1):
                v = D-t-u
                z = c[t-w] if t>=w else 0
                pos += z>0
                zero += z==0
                neg += z<0
                unexpected += (z==0)!=(t<w)
                if z>0 and (smallest is None or z<smallest[0]):
                    smallest = (z,h,k,t,u,v)
                if z<0:
                    print("NEGATIVE CANDIDATE",r,s,h,k,t,u,v,z,flush=True)
                    return
                if (h,k,u,v)==(2,r-1,9,d+7-9):
                    sample = (h,k,t,u,v,z)
    print("RESULT r,s,minors,pos,zero,neg,unexpected:",r,s,len(holes),pos,zero,
          neg,unexpected,"min (coefficient,h,k,t,u,v):",smallest,
          "sample (h,k,t,u,v,coefficient):",sample,
          "seconds:",round(monotonic()-start,2),flush=True)

for s in (0,1):
    run(8,s)
```
