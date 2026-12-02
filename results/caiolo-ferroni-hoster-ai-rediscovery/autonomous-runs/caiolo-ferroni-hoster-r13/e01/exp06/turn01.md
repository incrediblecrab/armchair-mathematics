```python
from math import prod, comb, gcd
from collections import Counter

# Polynomials are integer coefficient lists in ascending order.
def mul(a, b):
    p = [0] * (len(a) + len(b) - 1)
    for i, v in enumerate(a):
        for j, w in enumerate(b):
            p[i+j] += v*w
    return p

def lin(terms):
    p = [0] * max(len(a) for _, a in terms)
    for h, a in terms:
        for i, v in enumerate(a):
            p[i] += h*v
    return p

def ev(p, x):
    s = 0
    for v in reversed(p):
        s = s*x + v
    return s

def disc(g):
    a, b, c = g[:3]
    if len(g) == 3:
        return lin([(1, mul(b,b)), (-4, mul(a,c))])
    d = g[3]
    bc, ad, bb, cc = mul(b,c), mul(a,d), mul(b,b), mul(c,c)
    return lin([(1,mul(bc,bc)), (18,mul(ad,bc)), (-27,mul(ad,ad)),
                (-4,mul(mul(a,c),cc)), (-4,mul(mul(b,d),bb))])

def flag_weights(r, q):
    R = r-1
    P = [prod(q**i-1 for i in range(1,j+1)) for j in range(R+1)]
    D = q**comb(R,2)*P[R]
    full = (1<<R)-1
    W = [Counter() for _ in range(R//2+1)]
    for S in range(1<<(R-1)):
        if S & (S<<1):
            continue
        U = full ^ S
        T = U
        while True:
            ranks = [i+1 for i in range(R) if T & (1<<i)]
            sign = (-1)**((U^T).bit_count())
            if ranks:
                t, m = ranks[0], ranks[-1]
                den = prod(P[b-a] for a,b in zip([0]+ranks, ranks))
                num = q**(comb(R,2)-comb(m,2))*P[R]
                assert num % den == 0
                W[S.bit_count()][t,m] += sign*(num//den)
            else:
                W[S.bit_count()][0,0] += sign*D
                break
            T = (T-1)&U
    return W, D

def slice_gamma(r, q, c, W):
    R = r-1
    L = q**c
    X = q**max(r,c)
    # N = X+Y, q^k = N/L. A[t] has factors N-q^i;
    # B[t] has factors N-L*q^i. Clear L^R in all entries.
    A, B = [[1]], [[1]]
    for i in range(R):
        A.append(mul(A[-1], [X-q**i,1]))
        B.append(mul(B[-1], [X-L*q**i,1]))
    F = {(0,0): [L**R]}
    for t in range(1,R+1):
        p = lin([(L**R,A[t]), (-L**(R-t),B[t])])
        for m in range(t,R+1):
            F[t,m] = p
            p = mul(p,[X-q**m,1])
    return [lin([(v,F[key]) for key,v in row.items()]) for row in W]

qs = (2,3,4,5,7,8,9,11,13,16,25,27,32,49,64,81,101,257)
cs = (*range(1,17),24,32)
for r in (6,7):
    results = Counter()
    unresolved = []
    for q in qs:
        W,D = flag_weights(r,q)
        for c in cs:
            g = slice_gamma(r,q,c,W)
            p = disc(g)
            while len(p)>1 and p[-1]==0:
                p.pop()
            n0 = max(r,c)
            X = q**n0
            scale = D*q**(c*(r-1))
            if q==2 and c==1:
                z = [ev(a, q**(r+1)-X) for a in g]
                assert all(v%scale==0 for v in z)
                z = [v//scale for v in z]
                print("sample (r,q,n,k) =", (r,q,r+1,r),
                      "gamma =",z,"disc =",disc([[v] for v in z])[0])
            if min(p)>0:
                results["all shifted discriminant coefficients strictly positive",len(p)-1] += 1
            elif p[0]>0 and min(p)>=0:
                results["shifted discriminant nonnegative, constant strictly positive",len(p)-1] += 1
            else:
                # Check individual powers, then certify the infinite tail by
                # a second exact Taylor shift if the original shift failed.
                for n in range(n0,n0+41):
                    y=q**n-X
                    if ev(p,y)<0:
                        z=[ev(a,y)//scale for a in g]
                        assert disc([[v] for v in z])[0]<0
                        print("COUNTEREXAMPLE (r,q,n,k) =", (r,q,n,n-c),
                              "gamma =",z,"disc =",disc([[v] for v in z])[0])
                        raise SystemExit
                    h=[sum(comb(j,i)*p[j]*y**(j-i) for j in range(i,len(p)))
                       for i in range(len(p))]
                    if h[0]>0 and min(h)>=0:
                        results["excluded after additional power checks",n-n0] += 1
                        break
                else:
                    unresolved.append((r,q,c))
    print("rank",r,"slice results:",dict(results),"unresolved:",unresolved,flush=True)
```
