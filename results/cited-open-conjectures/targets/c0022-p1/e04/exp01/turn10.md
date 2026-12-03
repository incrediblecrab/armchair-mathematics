```python
from collections import Counter
import numpy as np
import sympy as S

# Complete the priority search in a box without assuming bipartiteness.
# Enumerate antipodal r-covers, discarding r only if the stated analytic
# filter already excludes a strict reversal. No array is presumed realized.
NMAX, KMAX = 8192, 16
x = S.symbols("x")
def P(f): return S.Poly(f, x, domain=S.QQ)
X, one = P(x), P(1)

def candidates(d,k,r):
    m=d//2
    def extend(b,c,sizes,total,fac):
        h=len(b)
        for ch in ((1,) if h==1 else range(c[-1],b[-1]+1)):
            vh,rem=divmod(sizes[-1]*b[-1],ch)
            if rem: continue
            weight=1 if 2*h==d else r
            ntotal=total+weight*vh
            if ntotal>NMAX or (2*h==d and vh%r): continue
            fh=fac[-1]*ch
            if any(fh%(fac[i]*fac[h-i]) for i in range(1,h//2+1)): continue
            upper=min(b[-1],k-ch)
            if 2*h==d:
                opts=((r-1)*ch,) if (r-1)*ch<=upper else ()
            elif h==m:
                opts=range((r-1)*ch,upper+1,r-1)
            else:
                opts=range(ch,upper+1)
            for bh in opts:
                ah=k-bh-ch
                if vh*ah%2: continue
                B,C=b+(bh,),c+(ch,)
                if h>=2:
                    a1=k-B[1]-1
                    prev=k-b[-1]-c[-1]
                    t=ah+prev-a1
                    diag=b[-1]*ch+prev*(prev-a1)+c[-1]*b[-2]-k
                    vals=(ch*c[-1],b[-2]*b[-1],t*ch,t*b[-1],diag)
                    if any(z<0 or z%C[2] for z in vals): continue
                if h<m:
                    yield from extend(B,C,sizes+(vh,),ntotal,fac+(fh,))
                    continue
                # k_{d-i}=(r-1)k_i for i<d/2. At the middle the
                # flux identity gives b_m=(r-1)c_{ceil(d/2)}.
                if d%2:
                    fullb=B+C[::-1]
                    fullc=C+(bh//(r-1),)+B[-2::-1]
                else:
                    fullb=B+C[-2::-1]
                    fullc=C+B[-2::-1]
                n_i=[1]
                for i in range(d):
                    z,rem=divmod(n_i[-1]*fullb[i],fullc[i+1])
                    assert not rem
                    n_i.append(z)
                assert sum(n_i)==ntotal and n_i[-1]==r-1
                a=tuple(k-z-w for z,w in zip(fullb,fullc))
                if min(a)<0 or any(v*t%2 for v,t in zip(n_i,a)): continue
                yield fullb,fullc,a,tuple(n_i)
    yield from extend((k,),(0,),(1,),r,(1,))

def intersections(b,c,a,v):
    d=len(a)-1
    fac=[1]
    for ch in c[1:]: fac.append(fac[-1]*ch)
    if any(fac[h]%(fac[i]*fac[h-i]) for h in range(2,d+1)
           for i in range(1,h//2+1)): return False
    L=np.diag(a)+np.diag(b[:-1],1)+np.diag(c[1:],-1)
    old,M=np.eye(d+1,dtype=np.int64),L
    for i in range(1,d):
        Z=L@M-a[i]*M-b[i-1]*old
        if np.any(Z<0) or np.any(Z%c[i+1]): return False
        old,M=M,Z//c[i+1]
        if np.any(M.sum(1)!=v[i+1]): return False
    return np.array_equal(L@M-a[-1]*M,b[-2]*old)

def cont(b,c,a,start):
    p,q=P(0),one
    for i in range(start,len(a)):
        p,q=q,(X-a[i])*q-(b[i-1]*c[i] if i>start else 0)*p
    return q

def spectral(b,c,a,n):
    char=cont(b,c,a,0)
    tail=n*cont(b,c,a,1)
    der=char.diff()
    factors=char.factor_list()[1]
    total=0
    for f,m in factors:
        assert m==1
        z,w=tail.rem(f),der.rem(f)
        mult=z.LC()/w.LC()
        if not mult.is_Integer or mult<=0 or z!=mult*w: return None
        total+=int(mult)*f.degree()
    assert total==n
    return char,factors

def verify(b,c,a,r,char,factors):
    d,k=len(a)-1,b[0]
    roots=char.intervals(eps=S.Rational(1,10**9))
    assert len(roots)==d+1 and roots[-1]==((k,k),1)
    (lo,hi),_=roots[-2]
    h=X-lo if lo==hi else next(f for f,_ in factors if f.count_roots(lo,hi))
    u=[one,X.mul_ground(S.Rational(1,k)).rem(h)]
    for i in range(1,d):
        u.append((((X-a[i])*u[i]-c[i]*u[i-1])
                  .mul_ground(S.Rational(1,b[i]))).rem(h))
    assert ((X-a[d])*u[d]-c[d]*u[d-1]).rem(h).is_zero
    assert all(((r-1)*u[d-i]+u[i]).rem(h).is_zero for i in range((d+1)//2))
    def sign(v):
        nonlocal lo,hi
        v=v.rem(h)
        if v.is_zero: return 0
        while True:
            l=t=S.Integer(0)
            for coeff in v.all_coeffs():
                corners=l*lo,l*hi,t*lo,t*hi
                l,t=min(corners)+coeff,max(corners)+coeff
            if l>0: return 1
            if t<0: return -1
            lo,hi=h.refine_root(lo,hi,steps=6)
    assert all(sign(u[i]-u[i+1])>0 for i in range(d))
    z=[one-t for t in u]
    def cmp(i,j): return sign(i*i*z[j]-j*j*z[i])
    end=d if cmp(d,d-1)>=0 else d-1
    I=range(d//2+1,d-1)
    best=I[0]
    for i in I:
        if cmp(i,best)>0: best=i
    num,den=best**2*z[end],end**2*z[best]
    return (best,end,tuple((cmp(i,d-1),cmp(i,d)) for i in I),
            sign(1269*num-1100*den), num.eval(lo)/den.eval(lo) if lo==hi else None)

totals=Counter()
all_signs=Counter()
for d in range(7,13):
    counts=Counter()
    for r in range(2,(d*d-1)//(4*(d-1))+1):
        for k in range(3,KMAX+1):
            for b,c,a,v in candidates(d,k,r):
                counts["middle-completed"]+=1
                if not intersections(b,c,a,v): continue
                counts["intersection numbers"]+=1
                spec=spectral(b,c,a,sum(v))
                if spec is None: continue
                counts["multiplicities"]+=1
                best,end,signs,cut,ratio=verify(b,c,a,r,*spec)
                all_signs.update(signs)
                if any(a) or r>2:
                    print("additional class: d,r,k,n",d,r,k,sum(v),"IA",b[:-1],c[1:],
                          "best interior,endpoint",best,end,"ratio",ratio,
                          "vs finite Golay benchmark",cut,"signs",signs,
                          "STRICT ARRAY REVERSAL" if (1,1) in signs else "",flush=True)
    totals.update(counts)
    print("finished d",d,dict(counts),flush=True)
print("All antipodal covers, 7<=d<=12, 3<=k<=16, n<=8192, after analytic r-filter:",
      dict(totals),"all interior signs",dict(all_signs))
```
