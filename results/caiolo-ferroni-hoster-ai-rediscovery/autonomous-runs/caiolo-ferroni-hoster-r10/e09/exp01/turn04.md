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

@cache
def parts(n,k):
    if n==0:
        return ((),)
    return tuple((a,)+b for a in range(min(n,k),0,-1) for b in parts(n-a,a))

@cache
def pencils(p):
    # All lines on the intersection point z partition the p-1 other
    # points into groups of sizes k=l-1, including singleton groups.
    return tuple((tuple(Counter(b).items()), len(b),
                  ((p-1)**2-sum(k*k for k in b))//2)
                 for b in parts(p-1,p-2))

def ceilprod(q,a):
    return -((-q.numerator*a)//q.denominator)

start = monotonic()
total = Counter()
global_worst = (Q(1),None)
for n in range(14,31):
    U,R = columns(n)
    cuts = cuts_for(U)
    bad = set()
    refined_shapes = set()
    num = Counter()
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
        dens = {}
        for p in A:
            v = Q(0)
            for h in range(2,p):
                v = min(v,Q(d[h,p],comb(h,2)))
                dens[h,p] = v
        dis = {p:A[p]+comb(p,2)*dens[p-1,p] for p in A}
        one = {(l,p):A[p]+Q(p-1,l-1)*d[l,p]+Q((p-1)*(p-l),2)*dens[p-1,p]
               for l,p in w}
        E,avg = {},{}
        for k in range(1,n-3):
            for m in range(1,n-3-k+1):
                P = k+m+1
                if P>n-2:
                    continue
                E[k,m] = A[P]+B(k+1,P)+B(m+1,P)-m*F[k+1]-k*F[m+1]
                avg[k,m] = Q(E[k,m],k*m)

        @cache
        def exact_pencil_bound(p):
            ans = []
            for hist,ngroups,budget in pencils(p):
                # Each off-z line uses at most one point of each group.
                # If an actual largest off-z line has size h, all others
                # meet it in at most one of the p-1 points distinct from z.
                off = 0
                for h in range(3,ngroups+1):
                    left = budget-comb(h,2)
                    cap = min(h,p-h)
                    if left<0 or (left and cap<2):
                        continue
                    v = d[h,p]+(ceilprod(dens[cap,p],left) if left else 0)
                    off = min(off,v)
                side = A[p]+sum(cnt*d[k+1,p] for k,cnt in hist)+off
                ans.append((hist,side))
            return ans

        for t in (0,1):
            for p in range(3,n-1):
                for q in range(3,min(p,n+t-p)+1):
                    num[t] += (j==0)
                    if not t:
                        v = uniform+dis[p]+dis[q]
                    else:
                        v = min(uniform+one[k+1,p]+one[m+1,q]+(p-1)*(q-1)*avg[k,m]
                                for k in range(1,p-1) for m in range(1,q-1))
                        if v<=0:
                            refined_shapes.add((p,q))
                            num["refined evaluations"] += 1
                            v = None
                            right = exact_pencil_bound(q)
                            for hist,side in exact_pencil_bound(p):
                                cost = [0]+[sum(a*E[k,m] for k,a in hist)
                                            for m in range(1,q-1)]
                                b = uniform+side+min(bside+sum(cnt*cost[m] for m,cnt in bhist)
                                                     for bhist,bside in right)
                                if v is None or b<v:
                                    v = b
                    if v<=0:
                        bad.add((t,p,q,j))
                    if v<worst[0]*uniform:
                        worst = (Q(v,uniform),(t,p,q,j))
        exact_pencil_bound.cache_clear()
    total.update(num)
    total["refined shapes"] += len(refined_shapes)
    total["uncertified evaluations"] += len(bad)
    if worst[0]<global_worst[0]:
        global_worst = (worst[0],(n,*worst[1]))
    print(n,"shapes",num[0],num[1],"needed integer pencil",len(refined_shapes),
          "still uncertified",len(bad),sorted(bad)[:3],"smallest signed bound / uniform",
          str(worst[0]),worst[1],"elapsed",round(monotonic()-start,1),flush=True)

print("TOTAL",dict(total),"global smallest certified bound",global_worst,flush=True)
```
