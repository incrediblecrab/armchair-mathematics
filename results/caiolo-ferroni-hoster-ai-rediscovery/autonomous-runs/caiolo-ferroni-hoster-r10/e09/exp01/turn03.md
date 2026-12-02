```python
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import comb, factorial, frexp, lcm, prod, sqrt
import time
import numpy as np

start = time.monotonic()

def columns(n):
    r = n-4
    bits = (factorial(n)<<n).bit_length()+2
    X = 1<<bits
    D = [(-1)**u*((X**(u+1)-1)//(X-1)) for u in range(r+1)]
    V = [(-X)**u for u in range(r+1)]
    @cache
    def inc(b):
        return comb(sum(b)-1,b[0]-1)*factorial(b[0])*inc(b[1:]) if b else 1
    @cache
    def pre(b):
        return -sum(D[len(b)-i]*comb(sum(b),sum(b[:i]))*inc(b[i:])*pre(b[:i])
                    for i in range(len(b))) if b else 1
    W = {}
    for i in range(r,0,-1):
        for j in range(r,i-1,-1):
            b = tuple(1+(k==i)+(k==j)+2*(k==r) for k in range(1,r+1))
            s = [0]
            for a in b:
                s.append(s[-1]+a)
            e = [a-k for k,a in enumerate(s)]
            v = Q(sum((V[r-k]-D[r-k])*comb(n,s[k])*inc(b[k:])*pre(b[:k])
                      for k in range(r)),2*prod(b))
            v -= sum(e[u]*(e[w]-1)*W[u,w] for u in range(i,r+1)
                     for w in range(max(j,u),r+1) if (u,w)!=(i,j))
            W[i,j] = v/(e[i]*(e[j]-1))
    den = lcm(*(w.denominator for w in W.values()))
    wi = {k:int(w*den) for k,w in W.items()}
    f = [factorial(i) for i in range(n+1)]
    packed = {}
    for p in range(3,n-1):
        for l in range(2,p):
            v = sum((f[l-2]//f[l+1-J])*(f[p-J]//f[p+1-K])*f[n-K]*wi[n-K,n-1-J]
                    for J in range(3,l+2) for K in range(J+1,p+2))
            packed[l,p] = l*(l-1)*(p-l)*(n-p)*v

    def decode(N):
        a,b = divmod(sum(packed[k]*v for k,v in N.items()),den*f[n])
        assert b == 0
        h = []
        for _ in range(r):
            h.append(a & (X-1))
            a >>= bits
        assert a==0 and h==h[::-1]
        g = []
        for i in range((r-1)//2+1):
            g.append(h[i]-sum(c*comb(r-1-2*j,i-j) for j,c in enumerate(g)))
        return tuple(g)

    # Invert on genuine matroids with one l-line in one p-plane,
    # including the l=2 case with no nontrivial line.
    R = {}
    for l in range(2,n-2):
        for p in range(l+1,n-1):
            N = Counter()
            N[l,p] += 1
            N[2,p] += comb(p,2)-comb(l,2)
            rem = comb(n,3)-comb(p,3)
            if l>2:
                N[l,l+1] += n-p
                N[2,l+1] += l*(n-p)
                rem -= comb(l,2)*(n-p)
            N[2,3] += 3*rem
            N = +N
            g = decode(N)
            a = N.pop((l,p))
            R[l,p] = tuple(Q(v-sum(k*R[key][j] for key,k in N.items()),a)
                           for j,v in enumerate(g))
    scale = lcm(*(v.denominator for row in R.values() for v in row))
    R = {k:tuple(int(c*scale) for c in row) for k,row in R.items()}
    U = decode({(2,3):3*comb(n,3)})
    assert tuple(3*comb(n,3)*v for v in R[2,3])==tuple(scale*v for v in U)
    return U,R

def cuts_for(g):
    roots = np.roots(np.array(g[::-1],dtype=float)/max(g))
    assert all(v.imag==0 and v.real<0 for v in roots)
    a = sorted(-v.real for v in roots)
    cuts = []
    for lo,hi in zip(a,a[1:]):
        v = sqrt(lo*hi)
        step = 2.0**(frexp(v)[1]-5)
        cuts.append(-Q.from_float(round(v/step)*step))
    return cuts

def signed(g,j,cuts):
    if j==0:
        return g[0]
    if j==len(g)-1:
        return g[-1]
    t = cuts[j-1]
    v,scale = g[-1],1
    for c in reversed(g[:-1]):
        scale *= t.denominator
        v = v*t.numerator+c*scale
    return (-1)**j*v

# An arbitrary simple rank-three restriction on each planted plane;
# all further points generic, and no optional cross-planes imposed.
# For overlap one, split lines by whether they contain the shared point.
for n in range(14,31):
    U,R = columns(n)
    cuts = cuts_for(U)
    bad = {0:set(),1:set()}
    shapes = {0:set(),1:set()}
    bad_by_j = Counter()
    worst = (Q(1),None)
    for j in range(len(U)):
        assert signed(U,j,cuts)>0
        w = {k:signed(row,j,cuts) for k,row in R.items()}
        w0 = w[2,3]
        uniform = 3*comb(n,3)*w0
        A = {p:comb(p,2)*w[2,p]-3*comb(p,3)*w0 for p in range(3,n-1)}
        def B(l,p):
            return w[l,p]-comb(l,2)*w[2,p]+3*comb(l,3)*w0
        F = {l:A[l+1]+B(l,l+1) for l in range(2,n-2)}
        delta = {(l,p):B(l,p)-3*comb(l,3)*w0+(n-p)*F[l]
                 for l,p in w}
        assert all(delta[2,p]==0 for p in A)
        density = {p:min(Q(delta[h,p],comb(h,2)) for h in range(2,p)) for p in A}
        dis = {p:A[p]+comb(p,2)*density[p] for p in A}
        # Given representative through-z size l, the residual off-z pair
        # budget is (p-1)(p-l)/2. Minimize its signed contribution.
        one = {(l,p):A[p]+Q(p-1,l-1)*delta[l,p]+Q((p-1)*(p-l),2)*density[p]
               for l,p in w}
        cross = {}
        for l in range(2,n-2):
            for m in range(2,n-2):
                k = l+m-1
                if k<=n-2:
                    e = A[k]+B(l,k)+B(m,k)-(m-1)*F[l]-(l-1)*F[m]
                    cross[l,m] = Q(e,(l-1)*(m-1))
                    if min(l,m)==2:
                        assert e==0
        for t in (0,1):
            for p in range(3,n-1):
                for q in range(3,min(p,n+t-p)+1):
                    shapes[t].add((p,q))
                    if t:
                        v,l,m = min((uniform+one[l,p]+one[m,q]+(p-1)*(q-1)*cross[l,m],l,m)
                                    for l in range(2,p) for m in range(2,q))
                    else:
                        v,l,m = uniform+dis[p]+dis[q],0,0
                    if v<=0:
                        bad[t].add((p,q))
                        bad_by_j[t,j] += 1
                    if v < worst[0]*uniform:
                        worst = (Q(v,uniform),(t,p,q,j,l,m))
    print("n",n,"shapes disjoint/meeting",*[len(shapes[t]) for t in (0,1)],
          "uncertified",*[len(bad[t]) for t in (0,1)],
          "failed cut indices",sorted({j for t,j in bad_by_j}),
          "worst corner (t,p,q,cut,l,m)",worst[1],
          "relative bound",round(float(worst[0]),6),
          "elapsed",round(time.monotonic()-start,1),flush=True)
```
