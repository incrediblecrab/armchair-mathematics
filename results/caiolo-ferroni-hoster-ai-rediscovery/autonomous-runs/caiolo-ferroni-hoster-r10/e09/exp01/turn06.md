```python
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations
from math import comb, factorial, frexp, lcm, prod, sqrt
from time import monotonic
import numpy as np
import sympy as sp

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
    return U,R,scale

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

def labeled_check(n,blocks,planted,R,scale):
    E = (1<<n)-1
    atoms = tuple(1<<i for i in range(n))
    pair = {}
    for L in blocks:
        for i,j in combinations((i for i in atoms if i&L),2):
            assert (i|j) not in pair
            pair[i|j] = L
    planes = set(planted)
    for L in blocks:
        for y in atoms:
            if not (L&y) and not any((L|y)&~P==0 for P in planted):
                planes.add(L|y)
    independent = {i|j|k for i,j,k in combinations(atoms,3)
                   if not (pair.get(i|j,i|j)&k)}
    seen = set()
    for P in planes:
        pp = tuple(i for i in atoms if i&P)
        assert P.bit_count()<=n-2 and all(not(pair.get(i|j,i|j)&~P)
                                          for i,j in combinations(pp,2))
        owned = {i|j|k for i,j,k in combinations(pp,3) if (i|j|k) in independent}
        assert owned and not (seen&owned)
        seen.update(owned)
    planes.update(independent-seen)
    N = Counter()
    for P in planes:
        ls = {pair.get(i|j,i|j) for i,j in combinations((i for i in atoms if i&P),2)}
        N.update((L.bit_count(),P.bit_count()) for L in ls)
    via_flags = tuple(Q(sum(k*R[key][a] for key,k in N.items()),scale)
                      for a in range((n-5)//2+1))
    rank = bytearray([4])*(E+1)
    for level,flats in ((3,planes),(2,set(blocks)|{i|j for i,j in combinations(atoms,2)}),
                        (1,atoms),(0,(0,))):
        for F in flats:
            s = F
            while s:
                rank[s] = level
                s = (s-1)&F
    rank[0]=0
    assert rank[E]==4 and all(rank[E^i]==4 for i in atoms)
    X = 1<<((factorial(n)<<n).bit_length()+2)
    D = [(-1)**u*((X**(u+1)-1)//(X-1)) for u in range(n-3)]
    h = [0]*(E+1)
    null = [s.bit_count()-r for s,r in enumerate(rank)]
    h[0]=1
    cyclic_count=1
    for s in range(1,E+1):
        if any(rank[s^i]<rank[s] for i in atoms if s&i):
            continue
        cyclic_count+=1
        a = null[s]
        sums = [0]*a
        sums[0]=1
        b = (s-1)&s
        while b:
            if h[b]:
                sums[null[b]]+=h[b]
            b=(b-1)&s
        h[s]=(-X)**a-sum(v*D[a-k] for k,v in enumerate(sums))
        assert h[s]>0
    packed=h[E]
    coeff=[]
    for _ in range(n-4):
        packed,v=divmod(packed,X)
        coeff.append(v)
    assert packed==0 and coeff==coeff[::-1]
    g=[]
    for i in range((n-5)//2+1):
        g.append(coeff[i]-sum(c*comb(n-5-2*j,i-j) for j,c in enumerate(g)))
    assert tuple(g)==via_flags
    t=sp.Symbol("t")
    P=sp.Poly.from_list(g[::-1],t)
    S=P.sqf_part()
    print("labeled check: long lines",blocks,"planted planes",planted,
          "dual flats",cyclic_count,"Gamma",g,"square-free degree, negative roots",
          S.degree(),S.count_roots(-sp.oo,0),flush=True)

start=monotonic()
tot=Counter()
minimum=(Q(1),None)
for n in range(14,31):
    U,R,scale=columns(n)
    cuts=cuts_for(U)
    if n==14:
        L,M=63,63<<7
        a,b=127,127<<7
        for extra in ([],[L|M]):
            labeled_check(n,[L,M],[a,b]+extra,R,scale)
    counts=Counter()
    bad=[]
    for j in range(len(U)):
        w={k:signed(row,j,cuts) for k,row in R.items()}
        w0=w[2,3]
        uniform=3*comb(n,3)*w0
        assert uniform==scale*signed(U,j,cuts)>0
        A={p:comb(p,2)*w[2,p]-3*comb(p,3)*w0 for p in range(3,n-1)}
        def B(l,p):
            return w[l,p]-comb(l,2)*w[2,p]+3*comb(l,3)*w0
        F={l:A[l+1]+B(l,l+1) for l in range(2,n-2)}
        d={(l,p):B(l,p)-3*comb(l,3)*w0+(n-p)*F[l] for l,p in w}
        edge={(l,m):A[l+m]+B(l,l+m)+B(m,l+m)-m*F[l]-l*F[m]
              for l in range(2,n-3) for m in range(2,n-1-l)}
        low={}
        outside={}
        for l in range(2,n-3):
            b=c=Q(0)
            low[l,0]=low[l,1]=outside[l,1]=Q(0)
            for m in range(2,n-1-l):
                b=min(b,Q(edge[l,m],m))
                c=min(c,Q(edge[l,m],m-1))
                low[l,m],outside[l,m]=b,c

        @cache
        def row(l,q,g,fixed):
            if not fixed:
                return ceilprod(low[l,g],q)
            # Fix one actual g-line G opposite L. If G is not matched
            # to L, every matched m-line uses at least m-1 points off G.
            k=q-g
            cap=min(g,k+1)
            omit=max(ceilprod(low[l,cap],q),ceilprod(outside[l,cap],k))
            include=edge[l,g]+ceilprod(low[l,min(g,k)],k)
            return min(omit,include)

        @cache
        def plane(p,q,h,g,a,fixed):
            cost=[0,0]+[2*d[l,p]+a*row(l,q,g,fixed) for l in range(2,h+1)]
            if fixed:
                left=comb(p,2)-comb(h,2)
                cap=min(h,p-h+1)
                v=cost[h]
            else:
                left,cap,v=comb(p,2),h,0
            den=min(Q(cost[l],comb(l,2)) for l in range(2,cap+1))
            return 2*A[p]+v+ceilprod(den,left)

        def test(p,q,h,g,fixed):
            return 2*uniform+max(plane(p,q,h,g,a,fixed)+plane(q,p,g,h,2-a,fixed)
                                 for a in range(3))

        for p in range(3,n-2):
            for q in range(3,min(p,n-p)+1):
                counts["shapes"]+=(j==0)
                counts["cover_shapes"]+=(j==0 and p+q==n)
                v=test(p,q,p-1,q-1,False)
                state=(n,p,q,j,0,0)
                if v<=0:
                    counts["conditional"]+=1
                    v,h,g=min((test(p,q,h,g,True),h,g)
                              for h in range(2,p) for g in range(2,q))
                    state=(n,p,q,j,h,g)
                if v<=0:
                    bad.append(state)
                if v<minimum[0]*2*uniform:
                    minimum=(Q(v,2*uniform),state)
        plane.cache_clear()
        row.cache_clear()
    counts["uncertified"]=len(bad)
    tot.update(counts)
    print(n,dict(counts),"unresolved",bad[:3],"elapsed",round(monotonic()-start,1),flush=True)
print("TOTAL",dict(tot),"smallest relative lower bound",minimum,flush=True)
```
