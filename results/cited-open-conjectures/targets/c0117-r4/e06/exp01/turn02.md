```python
from math import comb, prod
from collections import defaultdict
from sympy import ZZ
from sympy.polys.rings import ring

N, Kmax = 2200, 13

# Compute all leading Gessel determinants over Z[z,y], where z=1/x,
# y=I_1(2x)/I_0(2x), after dividing every matrix entry by I_0(2x).
R, z, y = ring("z,y", ZZ)
I = [R.one, y]
for j in range(1, Kmax-1):
    I.append(I[j-1] - j*z*I[j])
M = [[I[abs(i-j)] for j in range(Kmax)] for i in range(Kmax)]
dets = [R.one]
for i in range(Kmax):
    pivot, prev = M[i][i], dets[-1]
    dets.append(pivot)
    for j in range(i+1, Kmax):
        for l in range(j, Kmax):
            M[j][l] = (pivot*M[j][l] - M[i][j]*M[i][l]).exquo(prev)

central = [1]
for s in range(1, N+1):
    central.append(central[-1]*(4*s-2)//s)

def gessel_row(k):
    # b[d][j] = d![x^d] I_0(2x)^(k-j) I_1(2x)^j.
    # Differentiate the product using I_0'=2I_1, I_1'=2I_0-I_1/x.
    terms = defaultdict(list)
    for (a,j), c in dets[k].items():
        terms[a].append((j, int(c)))
    depth = max(terms)
    b = [[1]+[0]*(k+1)]
    for d in range(1, 2*N+depth+1):
        p, q = b[-1], [0]*(k+2)
        for j in range(d%2, k+1, 2):
            q[j] = 2*d*((k-j)*p[j+1]+j*p[j-1])//(d+j)
        b.append(q)
    out = []
    for s in range(N+1):
        v = 0
        for a in range(depth+1):
            row = b[2*s+a]
            v = (2*s+a)*v + sum(c*row[j] for j,c in terms[a])
        den = central[s]*prod(range(2*s+1, 2*s+depth+1))
        value, rem = divmod(v, den)
        assert rem == 0 and value > 0
        out.append(value)
    return out

F = [[1]+[0]*N, [1]*(N+1)]
for k in range(2,Kmax+1):
    F.append(gessel_row(k))
h = [None] + [[u-v for u,v in zip(F[k], F[k-1])] for k in range(1,Kmax+1)]
assert all(F[2][s] == central[s]//(s+1) for s in range(N+1))

# Independent RSK check using single-box extensions through size 18.
dims = {():1}
for s in range(1,19):
    nxt = defaultdict(int)
    for shape, v in dims.items():
        p = shape+(0,)
        for i in range(len(p)):
            if not i or p[i-1]>p[i]:
                new = p[:i]+(p[i]+1,)+shape[i+1:]
                nxt[new] += v
    dims = nxt
    counts = defaultdict(int)
    for shape,v in dims.items():
        counts[shape[0]] += v*v
    assert all(counts[k]==h[k][s] for k in range(1,Kmax+1))
print("Gessel rows checked: RSK through 18; Catalan through", N, flush=True)

def minor(a,s):
    return a[s]*a[s+2]-a[s+1]**2

raw, extended = [0,1], [0,1]
for k in range(2,Kmax+1):
    L = k*k*(k-1)**2
    def A(s):
        return minor(F[k],s)+minor(F[k-1],s)
    s = next(i for i in range(k,N-2)
             if minor(h[k],i)>=0 and h[k][i+1]>=(k-1)**2*h[k][i]
             and A(i+1)>=L*A(i))
    raw.append(s)
    if k<=4:
        print("width, raw S, slacks (A-B, A_next-L*A, ratio numerator):",
              k,s,minor(h[k],s),A(s+1)-L*A(s),h[k][s+1]-(k-1)**2*h[k][s])
    # At and above max(raw[k-1],raw[k]), both needed inequalities hold.
    # Extend them backwards by direct integer comparisons, not extrapolation.
    e = max(raw[k-1:k+1])
    while e>k:
        i = e-1
        if minor(h[k],i)<0 or h[k][i+1]*h[k-1][i]<h[k-1][i+1]*h[k][i]:
            break
        e = i
    extended.append(e)
print("widths 2..",Kmax,"raw starts:",raw[2:],"back-extended starts:",extended[2:],flush=True)

for K in range(4,Kmax+1):
    t, Q, S = K+1, (K-1)**2, max(extended[1:K+1])
    pos = zero = 0
    cuts, missing = [], []
    least = None
    for m in range(2,S+1):
        # Bound the absolute remainder after isolating F_K(n+1)-F_K(n).
        def tail(u):
            if F[K][u+1] < Q*F[K][u]:
                return False
            bound = F[K-1][u+1]+F[K-1][u]
            bound += sum(h[i][m-1]*F[t-i][u+1]+h[i][m]*F[t-i][u]
                         for i in range(2,K+1))
            return F[K][u+1]-F[K][u] >= bound
        hi = m
        while hi<N-1 and not tail(hi):
            hi = min(2*hi,N-1)
        if tail(hi):
            lo = m
            while lo<hi:
                mid = (lo+hi)//2
                if tail(mid): hi=mid
                else: lo=mid+1
            u = lo
            cuts.append((u,m))
        else:
            missing.append(m)
            u=N
        splits = [(h[i][m-1],h[i][m],h[t-i])
                  for i in range(1,min(K,m)+1)]
        for n in range(m,u):
            a = sum(v*p[n+1] for v,w,p in splits)
            b = sum(w*p[n] for v,w,p in splits)
            d = a-b
            if d<0:
                print("COUNTEREXAMPLE (m,n,t,A,B,D):",m,n,t,a,b,d,flush=True)
                raise SystemExit
            pos += d>0
            zero += d==0
            if d>0 and (least is None or d<least[0]):
                least = (d,m,n,a,b)
    print("degree, common S, finite (+,0), max (cutoff,m), missing, least (D,m,n,A,B):",
          t,S,(pos,zero),max(cuts,default=None),missing,least,flush=True)
```
