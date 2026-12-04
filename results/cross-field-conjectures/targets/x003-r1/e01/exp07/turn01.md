```python
import itertools
from fractions import Fraction as F
from math import lcm
import numpy as np

T, R, K = 48, 24, 12                 # denominators of slips, shear, height
L = lcm(T*R, 3*K)
E = lcm(57*R*K, T)
p, q = (-5,3,2), (-2,5,-3)
c, d = (-8,1,7), (1,7,-8)
U, V = np.indices((T,T), dtype=np.int64) - T//2
z = np.arange(T, dtype=np.int64)
best, counts, bands, hits = {}, {}, {}, []

def scan(S, heights, group):
    Q = tuple(R*y+S*x for x,y in zip(p,q))       # R times Q
    plane = min(sum(abs(i*R*x+j*y) for x,y in zip(p,Q))*(L//R)
                for i,j in itertools.product(range(-2,3),range(-1,2)) if i or j)
    # For planar f, ||f+t e||_1 = max(3t, 2 max(f)-t, t-2 min(f)), t>=0.
    extrema = {}
    for k in range(1,11):
        u, v = (k*U+T//2)%T-T//2, (k*V+T//2)%T-T//2
        high, low = [], []
        for i,j in itertools.product(range(-2,3),range(-1,2)):
            f = [(T*i+u)*x*(L//T)+(T*j+v)*y*(L//(T*R)) for x,y in zip(p,Q)]
            high.append(2*np.maximum.reduce(f))
            low.append(-2*np.minimum.reduce(f))
        extrema[k] = np.stack(high), np.stack(low)

    for H in heights:
        P = np.full((T,T), plane, dtype=np.int64)
        for k in range(1,10*K//H+1):
            t = k*H*(L//(3*K))
            hi, lo = extrema[k]
            np.minimum(P, np.maximum(3*t,np.maximum(hi-t,lo+t).min(axis=0)), out=P)

        D = np.full_like(P, 3*E)                 # E times h times dual minimum
        B = 3*max(map(abs,Q))*K//(R*H)
        for a in range(15*K//H+1):
            for b in range(1 if a==0 else -B,B+1):
                w = sorted(H*(a*(R*x-S*y)+b*R*y)*(E//(57*R*K)) for x,y in zip(c,d))
                if w[2]-w[0] >= 3*E:
                    continue
                shift = z*(E//T)
                j = (shift-w[1])//E
                m = np.minimum(sum(abs(x+j*E-shift) for x in w),
                               sum(abs(x+(j+1)*E-shift) for x in w))
                np.minimum(D, m[(a*U+b*V)%T], out=D)

        prod = P*D*K
        den = L*E*H
        ix = np.unravel_index(prod.argmax(), prod.shape)
        point = (F(S,R),F(H,K),F(int(U[ix]),T),F(int(V[ix]),T))
        row = (F(int(prod[ix]),den),point,F(int(P[ix]),L),F(int(D[ix])*K,E*H))
        band = (group,H//K)
        if group not in best or row[0]>best[group][0]:
            best[group]=row
        if band not in bands or row[0]>bands[band][0]:
            bands[band]=row
        ct=counts.setdefault(group,[0,0,0])
        ct[0]+=prod.size
        ct[1]+=int(np.count_nonzero(prod==3*den))
        ct[2]+=int(np.count_nonzero(prod>3*den))
        if row[0]>3:
            hits.append(row)

scan(0,range(K,10*K),"zero")
for S in range(-R//2,R//2+1):
    if S:
        scan(S,range(K,4*K+1),"sheared")

def show(row):
    x,par,P,D=row
    return str(x), tuple(map(str,par)), str(P),str(D)

def certificate(row):
    _,(s,h,u,v),_,_=row
    Q=[y+s*x for x,y in zip(p,q)]
    r=[h/3+u*x+v*y for x,y in zip(p,Q)]
    M=lcm(*(F(x).denominator for b in (p,Q,r) for x in b))
    A=[tuple(int(M*x) for x in b) for b in (p,Q,r)]
    def cross(x,y):
        return tuple(x[(i+1)%3]*y[(i+2)%3]-x[(i+2)%3]*y[(i+1)%3] for i in range(3))
    C=[cross(A[(i+1)%3],A[(i+2)%3]) for i in range(3)]
    det=abs(sum(x*y for x,y in zip(A[0],C[0])))
    def shortest(G,J):
        cap=min(sum(map(abs,b)) for b in G)
        box=[cap*max(map(abs,b))//det for b in J]
        ans=min((sum(map(abs,x)),n,x) for n in itertools.product(*(range(-b,b+1) for b in box))
                if any(n) for x in [tuple(sum(n[i]*G[i][j] for i in range(3)) for j in range(3))])
        return box,ans
    bp,ap=shortest(A,C)
    bd,ad=shortest(C,A)
    assert F(ap[0],M)==row[2] and F(ad[0]*M,det)==row[3]
    print("M, integer basis rows A=M*Lambda, cofactor rows, absdet:",M,A,C,det)
    print("primal and cofactor coefficient boxes; (minimum, label, vector):",bp,ap,bd,ad)

for group in best:
    print(group,"counts (tested, equal, greater):",counts[group])
    print("best (product, (s,h,u,v), primal, dual):",show(best[group]))
    certificate(best[group])
    for key in sorted(k for k in bands if k[0]==group):
        print("height band",key[1],show(bands[key]))
if hits:
    print("best strict hit:",show(max(hits)))
```
