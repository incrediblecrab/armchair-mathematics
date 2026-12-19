```python
from functools import cache
from itertools import product
from math import isqrt

# Finite part of a trace-based exclusion. Keep one normalized coordinate per
# gateway type, removing p+r-2 eigenvalues equal to 1 from A+I. If y,x are
# the two leading eigenvalues and E is the remaining reduced squared mass,
# 2m-(y-1)^2-x^2 = E+2y-(k+h+3).
S = 1 << 36

@cache
def wt(d, e):
    return isqrt(S*S // (d*e))

@cache
def profile(k, p, r, a, b):
    out = []
    for u in range(max(0, a+b-k), min(a,b)+1):
        cells = [(i, n, k-1+p*(i&1)+r*(i>>1)) for i,n in
                 enumerate((k-a-b+u,a-u,b-u,u)) if n]
        v = sum(n*(n-1)//2*wt(d,d) for _,n,d in cells)
        v += sum(n*m*wt(d,e) for i,n,d in cells for j,m,e in cells if i<j)
        out.append((u, cells, v))
    return out

def side(P, p, r, D, H):
    return [(u, t+sum(n*((p*wt(d,D) if i&1 else 0)
                         +(r*wt(d,H) if i&2 else 0)) for i,n,d in cells))
            for u,cells,t in P]

def inertia(j, s, k, h, p, r, ep, a, b, c, d, ov):
    assert j>s
    K, H = j-k*s, j-h*s
    L = abs(K*H)
    B = s*s*L
    U, V = s**3*(L//K), s**3*(L//H)
    z = j*(s-j)*L
    X = z+p*((a+c)*B+a*a*U+c*c*V)
    Y = z+r*((b+d)*B+b*b*U+d*d*V)
    W = ep*j*s*L+ov*B+a*b*U+c*d*V
    det = X*Y-p*r*W*W
    return (K<0)+(H<0)+(1 if det<0 else (1+(det>0))*(X+Y>0))

for k in range(1,10):
    high = neg = checked = 0
    for h in (k,k+1):
        tau2 = k+h+3  # twice the Perron threshold
        l, t = tau2-2*k, tau2-2*h
        for p in range(1,10):
            for r in range(p,10):
                for a,c,b,d in product(range(1,k+1),range(1,h+1),
                                        range(1,k+1),range(1,h+1)):
                    nu = min(a,b)-max(0,a+b-k)+1
                    nv = min(c,d)-max(0,c+d-h)+1
                    # A core-means + one-type compression has top eigenvalue
                    # >= tau iff p*(a²/[k(tau-k)]+c²/[h(tau-h)]) >= tau-1.
                    if any(4*f*(i*i*h*t+j*j*k*l)>=(tau2-2)*k*h*l*t
                           for f,i,j in ((p,a,c),(r,b,d))):
                        high += 2*nu*nv
                        continue
                    # Core contrasts + one gateway coordinate give a negative
                    # eigenvalue (1-sqrt(1+4v))/2, v=f*sum i*(1-i/k).
                    if any(f*(i*(k-i)*h+j*(h-j)*k)>=5*k*h
                           for f,i,j in ((p,a,c),(r,b,d))):
                        neg += 2*nu*nv
                        continue
                    A, B = profile(k,p,r,a,b), profile(h,p,r,c,d)
                    for ep in (0,1):
                        D, H = a+c+ep*r,b+d+ep*p
                        I = ep*p*r*wt(D,H)
                        for (u,v1),(v,v2) in product(side(A,p,r,D,H),side(B,p,r,D,H)):
                            lo = I+v1+v2
                            if inertia(2*lo-1,2*S,k,h,p,r,ep,a,b,c,d,u+v)>=2:
                                m = k*(k-1)//2+h*(h-1)//2+p*(a+c)+r*(b+d)+ep*p*r
                                hi = 2*(lo+m)+1
                                print("NOT EXCLUDED",k,h,p,r,ep,a,b,c,d,u,v,
                                      "R interval numerators",lo,lo+m,"denominator",S,
                                      "positive count above upper bound",
                                      inertia(hi,2*S,k,h,p,r,ep,a,b,c,d,u+v))
                                raise SystemExit
                            checked += 1
    print(k, "Perron", high, "negative mode", neg, "direct R/inertia", checked, flush=True)
```

