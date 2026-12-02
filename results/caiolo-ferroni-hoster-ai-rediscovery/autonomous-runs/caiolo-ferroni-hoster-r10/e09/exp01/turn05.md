```python
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import comb, factorial, frexp, lcm, prod, sqrt
from time import monotonic
import numpy as np

def columns(n):
    r = n-4
    bits = (factorial(n)<<n).bit_length()+2
    X = 1<<bits
    D = [(-1)**u*((X**(u+1)-1)//(X-1)) for u in range(r+1)]
    V = [(-X)**u for u in range(r+1)]
    @cache
    def increasing(b):
        return comb(sum(b)-1,b[0]-1)*factorial(b[0])*increasing(b[1:]) if b else 1
    @cache
    def prefix(b):
        return -sum(D[len(b)-i]*comb(sum(b),sum(b[:i]))*increasing(b[i:])*prefix(b[:i])
                    for i in range(len(b))) if b else 1
    W = {}
    for i in range(r,0,-1):
        for j in range(r,i-1,-1):
            b = tuple(1+(k==i)+(k==j)+2*(k==r) for k in range(1,r+1))
            s = [0]
            for a in b:
                s.append(s[-1]+a)
            e = [a-k for k,a in enumerate(s)]
            v = Q(sum((V[r-k]-D[r-k])*comb(n,s[k])*increasing(b[k:])*prefix(b[:k])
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
    out = []
    for lo,hi in zip(a,a[1:]):
        v = sqrt(lo*hi)
        step = 2.0**(frexp(v)[1]-5)
        out.append(-Q.from_float(round(v/step)*step))
    assert all(0>b>c for b,c in zip(out,out[1:]))
    return out

def signed(g,j,cuts):
    if j==0:
        return g[0]
    if j==len(g)-1:
        return g[-1]
    t = cuts[j-1]
    v,s = g[-1],1
    for c in reversed(g[:-1]):
        s *= t.denominator
        v = v*t.numerator+c*s
    return (-1)**j*v

def ceilprod(t,k):
    return -((-t.numerator*k)//t.denominator)

# Add *all* possible cross-plane choices, not just the free erection.
# For disjoint covering planes A,B this describes every possible matroid:
# each additional plane meeting both sides in >=2 points is the union
# of a line L on A and a line M on B. Ordinary 2-point lines count.
# For fixed L the matched M's are pairwise disjoint, and vice versa.
# If A,B do not cover, allow further points in generic position.
start = monotonic()
tot = Counter()
for n in range(14,31):
    U,R = columns(n)
    cuts = cuts_for(U)
    counts = Counter()
    failures = []
    worst = (Q(1),None)
    for j in range(len(U)):
        w = {k:signed(row,j,cuts) for k,row in R.items()}
        w0 = w[2,3]
        uniform = 3*comb(n,3)*w0
        assert uniform>0
        A = {p:comb(p,2)*w[2,p]-3*comb(p,3)*w0 for p in range(3,n-1)}
        def B(l,p):
            return w[l,p]-comb(l,2)*w[2,p]+3*comb(l,3)*w0
        F = {l:A[l+1]+B(l,l+1) for l in range(2,n-2)}
        d = {(l,p):B(l,p)-3*comb(l,3)*w0+(n-p)*F[l] for l,p in w}
        # In a merge L union M remove m copies of L+point and l of
        # M+point, and add exactly the new plane's incidence correction.
        # Triple baselines in A,B,F ensure this also works for l=m=2.
        edge = {(l,m):A[l+m]+B(l,l+m)+B(m,l+m)-m*F[l]-l*F[m]
                for l in range(2,n-3) for m in range(2,n-1-l)}
        assert all(v==edge[m,l] for (l,m),v in edge.items())
        low = {}
        for l in range(2,n-3):
            b = Q(0)
            for m in range(2,n-1-l):
                b = min(b,Q(edge[l,m],m))
                low[l,m] = b

        @cache
        def plane(p,q,h,g,alpha,condition):
            # For each line of size l, optional matches use <=q points.
            # Allocate alpha/2 of each edge to this side and the rest
            # to the other. All values below are doubled signed values.
            @cache
            def cost(l):
                return 2*d[l,p]+alpha*ceilprod(low[l,g],q)
            if condition:
                left = comb(p,2)-comb(h,2)
                cap = min(h,p-h+1)
                v = cost(h)
            else:
                left,cap,v = comb(p,2),h,0
            den = min(Q(cost(l),comb(l,2)) for l in range(2,cap+1))
            return 2*A[p]+v+ceilprod(den,left)

        def test(p,q,h,g,condition):
            return 2*uniform+max(plane(p,q,h,g,a,condition)+plane(q,p,g,h,2-a,condition)
                                 for a in range(3))

        for p in range(3,n-2):
            for q in range(3,min(p,n-p)+1):
                counts["shapes"] += (j==0)
                counts["cover_shapes"] += (j==0 and p+q==n)
                v = test(p,q,p-1,q-1,False)
                state = (p,q,j,0,0)
                if v<=0:
                    counts["conditional"] += 1
                    v,h,g = min((test(p,q,h,g,True),h,g)
                                for h in range(2,p) for g in range(2,q))
                    state = (p,q,j,h,g)
                if v<=0:
                    failures.append(state)
                    counts["failed_signs"] += 1
                    counts["failed_cover_signs"] += (p+q==n)
                if v<worst[0]*(2*uniform):
                    worst = (Q(v,2*uniform),state)
        plane.cache_clear()
    tot.update(counts)
    print(n,dict(counts),"worst ratio",round(float(worst[0]),6),"at",worst[1],
          "failed examples",failures[:3],"elapsed",round(monotonic()-start,1),flush=True)
print("TOTAL",dict(tot),flush=True)
```
