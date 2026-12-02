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

@cache
def parts(n,k):
    return ((),) if not n else tuple((a,)+b for a in range(min(n,k),0,-1)
                                      for b in parts(n-a,a))

@cache
def pencils(p):
    return tuple((tuple(Counter(b).items()),len(b),comb(p-1,2)-sum(comb(k,2) for k in b))
                 for b in parts(p-1,p-2))

@cache
def longest(p,s,B):
    # An off-z line takes at most one point of each of the s groups.
    # All other off-z lines meet that largest line in at most one point.
    return tuple(h for h in range(2,s+1) if comb(h,2)<=B and
                 (comb(h,2)==B or p-h>=2))

def ceilprod(t,k):
    return -((-t.numerator*k)//t.denominator)

def test_sign(n,j,w,uniform):
    w0 = w[2,3]
    assert 3*comb(n,3)*w0==uniform>0
    S = 2*lcm(*range(1,n+1),*(comb(k,2) for k in range(2,n)))**2
    A = {p:comb(p,2)*w[2,p]-3*comb(p,3)*w0 for p in range(3,n-1)}
    def B(l,p):
        return w[l,p]-comb(l,2)*w[2,p]+3*comb(l,3)*w0
    F = {l:A[l+1]+B(l,l+1) for l in range(2,n-2)}
    d = {(l,p):B(l,p)-3*comb(l,3)*w0+(n-p)*F[l] for l,p in w}

    # Every mixed plane through z is forced: it joins two lines through z.
    # All optional mergers not through z join two lines avoiding z.
    forced = {(k,m):A[k+m+1]+B(k+1,k+m+1)+B(m+1,k+m+1)-m*F[k+1]-k*F[m+1]
              for k in range(1,n-3) for m in range(1,n-2-k)}
    opt = {(l,m):A[l+m]+B(l,l+m)+B(m,l+m)-m*F[l]-l*F[m]
           for l in range(2,n-2) for m in range(2,n-1-l)}
    low,off = {},{}
    for l in range(2,n-2):
        v=b=Q(0)
        low[l,0]=low[l,1]=off[l,0]=off[l,1]=Q(0)
        for m in range(2,n-1):
            if (l,m) in opt:
                v=min(v,Q(opt[l,m],m))
                b=min(b,Q(opt[l,m],m-1))
            low[l,m],off[l,m]=v,b

    @cache
    def row(l,q,g,fixed):
        if not fixed:
            return ceilprod(low[l,g],q-1)
        # Disjoint matched off-z lines must fit on q-1 points. If an actual
        # longest opposite off-z line G is not selected, every match of
        # size m uses >=m-1 of the q-1-g points off G and off z.
        k=q-1-g
        cap=min(g,k+1)
        omit=max(ceilprod(low[l,cap],q-1),ceilprod(off[l,cap],k))
        if (l,g) not in opt:
            return omit
        return min(omit,opt[l,g]+ceilprod(low[l,min(g,k)],k))

    @cache
    def costs(p,q,h,g,a,fixed):
        vals=[0,0]+[2*d[l,p]+a*row(l,q,g,fixed) for l in range(2,h+1)]
        den=[0,0]
        for l in range(2,h+1):
            v=vals[l]*(S//comb(l,2))
            den.append(min(v,den[-1]) if l>2 else v)
        return vals,den

    @cache
    def corner(p,q,a):
        _,den=costs(p,q,p-1,q-1,a,False)
        return [2*S*A[p]+2*(p-1)*(S//k)*d[k+1,p]+
                ((p-1)*(p-1-k)*den[-1])//2 for k in range(1,p-1)]

    @cache
    def single_bound(p,q,h,g,a,fixed,budget):
        vals,den=costs(p,q,h,g,a,fixed)
        rem=budget-comb(h,2)
        return vals[h]-( (-den[min(h,p-h)]*rem)//S )

    @cache
    def pencil_bound(p,q,s,B,g,a):
        return min(single_bound(p,q,h,g,a,False,B) for h in longest(p,s,B))

    @cache
    def through(p):
        return [(hist,s,b,2*A[p]+2*sum(v*d[k+1,p] for k,v in hist))
                for hist,s,b in pencils(p)]

    counts=Counter()
    bad=[]
    worst=(Q(1),None)
    for p in range(3,n-1):
        for q in range(3,min(p,n+1-p)+1):
            counts["shape signs"]+=1
            counts["cover signs"]+=(p+q==n+1)
            ef=[[2*(p-1)*(q-1)*(S//(k*m))*forced[k,m] for m in range(1,q-1)]
                for k in range(1,p-1)]
            def cheap(a):
                left,right=corner(p,q,a),corner(q,p,2-a)
                return 2*S*uniform+min(c+min(x+y for x,y in zip(row_,right))
                                       for c,row_ in zip(left,ef))
            bound=cheap(1)
            if bound<=0:
                bound=max(bound,cheap(0),cheap(2))
            state=(n,p,q,j,"relaxed")
            if bound<=0:
                counts["pencil shape signs"]+=1
                best=None
                for ha,sa,ba,va in through(p):
                    vforced={m:2*sum(cnt*forced[k,m] for k,cnt in ha) for m in range(1,q-1)}
                    for hb,sb,bb,vb in through(q):
                        counts["pencil pairs"]+=1
                        base=2*uniform+va+vb+sum(cnt*vforced[m] for m,cnt in hb)
                        def both(a):
                            return base+pencil_bound(p,q,sa,ba,sb,a)+pencil_bound(q,p,sb,bb,sa,2-a)
                        v=both(1)
                        if v<=0:
                            v=max(v,both(0),both(2))
                        if v<=0:
                            counts["opposite longest pairs"]+=1
                            v=min(base+max(single_bound(p,q,h,g,a,True,ba)+
                                           single_bound(q,p,g,h,2-a,True,bb) for a in (0,1,2))
                                  for h in longest(p,sa,ba) for g in longest(q,sb,bb))
                        if best is None or v<best:
                            best=v
                            state=(n,p,q,j,ha,hb)
                bound=best*S
            if bound<=0:
                bad.append(state)
            if bound<worst[0]*2*S*uniform:
                worst=(Q(bound,2*S*uniform),state)
    return counts,bad,worst

start=monotonic()
tot=Counter()
minimum=(Q(1),None)
for n in range(14,31):
    U,R,scale=columns(n)
    cuts=cuts_for(U)
    counts=Counter()
    bad=[]
    for j in range(len(U)):
        w={k:signed(row,j,cuts) for k,row in R.items()}
        c,b,v=test_sign(n,j,w,scale*signed(U,j,cuts))
        counts.update(c)
        bad.extend(b)
        if v[0]<minimum[0]:
            minimum=v
    counts["uncertified"]=len(bad)
    tot.update(counts)
    print(n,dict(counts),"unresolved",bad[:2],"elapsed",round(monotonic()-start,1),flush=True)
print("TOTAL",dict(tot),"smallest signed bound / uniform",minimum,flush=True)
```
