```python
from functools import cache

# Certify whole ranges of fields, not just individual q. For arbitrary
# simple G, N1/[n choose 1]_q > 1/4: see density_bound below.
# For t>=2 only use the union bound m <= q-1 on deleted hyperplanes.
DEN = 108
SCALE = 32
AMAX = 288

@cache
def weights(r):
    full = (1 << (r-1))-1
    w = [[0]*((r+1)//2) for _ in range(full+1)]
    for s in range(1 << (r-2)):
        if s & (s << 1):
            continue
        a = full ^ s
        t = a
        while True:
            w[t][s.bit_count()] += (-1)**((a^t).bit_count())
            if not t:
                break
            t = (t-1)&a
    return tuple(tuple((k,v) for k,v in enumerate(row) if v) for row in w)

def gaussian(n,q):
    b = [[1]]
    for j in range(1,n+1):
        a = b[-1]
        b.append([1]+[a[t-1]+q**t*a[t] for t in range(1,j)]+[1])
    return b

def columns(n,r,B):
    W = weights(r)
    A = [[0]*((r+1)//2) for _ in range(r)]
    tail = [1]*len(W)
    for mask,w in enumerate(W):
        bit = mask & -mask
        t = bit.bit_length()
        rest = mask ^ bit
        if rest:
            u = (rest & -rest).bit_length()
            tail[mask] = B[n-t][u-t]*tail[rest]
        for k,v in w:
            A[t][k] += v*tail[mask]
    return A

def density_bound():
    # A degeneracy ordering has backward degrees d_i <= k with sum e,
    # where e>=k(k+1)/2. Also c=(q-1)/h >= e+1. Hence 2k<=c.
    # Greedy coloring in actual field values costs b_i=(1+h*d_i)/q,
    # with max b_i <= (q+1)/(2q), sum b_i <= (q-1)/q.
    # The product of (1-b_i) is minimized by concentrating mass into
    # one entry at the cap and another at the remaining budget. Thus
    # it is >= (q-1)(q+3)/(4q^2) > 1/4 for q>=8. Removing the zero
    # vector from the denominator only increases projective density.
    assert all(2*k <= k*(k+1)//2+1 for k in range(13))
density_bound()

def differences(v):
    out = []
    while v:
        out.append(v[0])
        v = [b-a for a,b in zip(v,v[1:])]
    return out

def horner(v,x):
    z = 0
    for a in v:
        z = z*x+a
    return z

def newton_data(n,r,q0):
    d = (r-1)//2
    D = n*(n-1)//2+d
    # Write (SCALE*q)^d Q(-a/(SCALE*q)) as
    # base + p*V1 + sum_{t>=2} u_t*Vt, with p=N1/B[n][1],
    # N_t=B[n][t]-u_t*(q-1)*B[n-1][t] and 0<=u_t<=1.
    # For each of these r columns compute its Newton coefficients in
    # q-q0, keeping the coefficients in descending powers of -a.
    raw = [[[] for _ in range(d+1)] for _ in range(r)]
    for q in range(q0,q0+D+2):
        B = gaussian(n,q)
        A = columns(n,r,B)
        for k in range(d+1):
            scale = (SCALE*q)**k
            base = A[0][k]+sum(B[n][t]*A[t][k] for t in range(2,r))
            raw[0][k].append(base*scale)
            raw[1][k].append(B[n][1]*A[1][k]*scale)
            for t in range(2,r):
                raw[t][k].append(-(q-1)*B[n-1][t]*A[t][k]*scale)
    new = [[differences(v) for v in row] for row in raw]
    # Bound: the degree of any Gaussian partial flag count is at most
    # that of the complete flag count, binom(n,2); scaling adds <=d.
    assert all(v[-1]==0 for row in new for v in row)
    return [[tuple(new[t][k][j] for k in range(d+1)) for t in range(r)]
            for j in range(D+1)]

def sign_windows(n,r,q0,global_windows):
    tab = newton_data(n,r,q0)
    for a in range(AMAX+1):
        both = global_windows[a]
        for j,row in enumerate(tab):
            if all(l>u for l,u in both):
                break
            b,v,*ds = [horner(col,-a) for col in row]
            for i,sgn in enumerate((1,-1)):
                l,u = both[i]
                if l>u:
                    continue
                slope = sgn*v
                off = DEN*(sgn*b+sum(min(0,sgn*z) for z in ds))
                # off + t*slope >= 0 for each Newton coefficient, >0
                # for j=0. Endpoints t are integers, density p=t/DEN.
                rhs = int(j==0)-off
                if slope>0:
                    l = max(l,-((-rhs)//slope))
                elif slope<0:
                    u = min(u,rhs//slope)
                elif rhs>0:
                    l,u = 1,0
                both[i] = (l,u)

def cover(r,windows):
    d = (r-1)//2
    def find(l,u):
        path = []
        a = -1
        for j in range(d+1):
            while True:
                a += 1
                if a>AMAX:
                    return None
                low,high = windows[a][j%2]
                if low<=l and high>=u:
                    break
            path.append(a)
        return path
    l = DEN//4
    cert = []
    while l<DEN:
        for u in range(DEN,l,-1):
            path = find(l,u)
            if path is not None:
                cert.append((l,u,path))
                l = u
                break
        else:
            cert.append(("uncovered starting at",l))
            break
    return cert

for r in (7,9,11):
    windows = [[(DEN//4,DEN),(DEN//4,DEN)] for _ in range(AMAX+1)]
    for n in range(r,13):
        sign_windows(n,r,n+1,windows)
        print("r",r,"all ambient dimensions",r,"through",n,
              "density numerators over",DEN,"alternating cut numerators over",SCALE,
              cover(r,windows),flush=True)
```
