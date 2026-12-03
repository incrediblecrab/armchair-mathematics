```python
from collections import Counter
from itertools import islice
import numpy as np
import sympy as S

# Finish the interrupted cover box. Before polynomial factorization, use
# tr(A^(pj)) == tr(A^j) mod p: rotate a closed pj-walk by j positions.
# The fixed walks are repetitions of closed j-walks. For a realized array
# tr(A^s) = n*(L^s)[0,0], so this sieve cannot discard a realized graph.
NMAX, KMAX = 8192, 16
x = S.symbols("x")
def P(f): return S.Poly(f,x,domain=S.QQ)
X,one = P(x),P(1)

def candidates(d,k,r):
    m=d//2
    def extend(b,c,sizes,total,fac):
        h=len(b)
        for ch in ((1,) if h==1 else range(c[-1],b[-1]+1)):
            vh,rem=divmod(sizes[-1]*b[-1],ch)
            nt=total+(1 if 2*h==d else r)*vh
            if rem or nt>NMAX or (2*h==d and vh%r): continue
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
                    if any(z<0 or z%C[2] for z in
                           (ch*c[-1],b[-2]*b[-1],t*ch,t*b[-1],diag)): continue
                if h<m:
                    yield from extend(B,C,sizes+(vh,),nt,fac+(fh,))
                else:
                    if d%2:
                        fb,fc=B+C[::-1],C+(bh//(r-1),)+B[-2::-1]
                    else:
                        fb,fc=B+C[-2::-1],C+B[-2::-1]
                    ns=sizes+(vh,)
                    ns+=tuple((r-1)*ns[d-i] for i in range(m+1,d+1))
                    a=tuple(k-y-z for y,z in zip(fb,fc))
                    if min(a)<0 or any(v*t%2 for v,t in zip(ns,a)): continue
                    assert sum(ns)==nt and ns[-1]==r-1
                    yield fb,fc,a,ns
    yield from extend((k,),(0,),(1,),r,(1,))

def walk_sieve(rows):
    b,c,a=[np.array([row[i] for row in rows],dtype=np.int32) for i in range(3)]
    n=np.array([sum(row[3]) for row in rows],dtype=np.int32)
    ids=np.arange(len(rows))
    for p in (13,17,19,11,23,29,31,37,41,43):
        if not len(ids): break
        v=np.zeros_like(a)
        v[:,0]=1
        keep=np.ones(len(n),dtype=bool)
        small={}
        for s in range(1,4*p+1):
            w=a*v
            w[:,1:]+=c[:,1:]*v[:,:-1]
            w[:,:-1]+=b[:,:-1]*v[:,1:]
            v=w%p
            t=v[:,0]
            if s<=4: small[s]=t.copy()
            if s%p==0:
                keep &= (n*(t-small[s//p]))%p==0
        b,c,a,n,ids=b[keep],c[keep],a[keep],n[keep],ids[keep]
    return [rows[int(i)] for i in ids]

def intersections(b,c,a,ns):
    d=len(a)-1
    L=np.diag(a)+np.diag(b[:-1],1)+np.diag(c[1:],-1)
    old,M=np.eye(d+1,dtype=np.int64),L
    for i in range(1,d):
        Z=L@M-a[i]*M-b[i-1]*old
        if np.any(Z<0) or np.any(Z%c[i+1]): return False
        old,M=M,Z//c[i+1]
        if np.any(M.sum(1)!=ns[i+1]): return False
    return np.array_equal(L@M-a[-1]*M,b[-2]*old)

def cont(b,c,a,start):
    p,q=P(0),one
    for i in range(start,len(a)):
        p,q=q,(X-a[i])*q-(b[i-1]*c[i] if i>start else 0)*p
    return q

def certify(b,c,a,ns):
    d,k=len(a)-1,b[0]
    char=cont(b,c,a,0)
    tail=sum(ns)*cont(b,c,a,1)
    der=char.diff()
    fac=char.factor_list()[1]
    total=0
    for f,m in fac:
        assert m==1
        g,v=tail.rem(f),der.rem(f)
        mult=g.LC()/v.LC()
        if not mult.is_Integer or mult<=0 or g!=mult*v: return None
        total+=int(mult)*f.degree()
    assert total==sum(ns)
    roots=char.intervals(eps=S.Rational(1,10**9))
    assert len(roots)==d+1 and roots[-1]==((k,k),1)
    (lo,hi),_=roots[-2]
    h=X-lo if lo==hi else next(f for f,_ in fac if f.count_roots(lo,hi))
    u=[one,X.mul_ground(S.Rational(1,k)).rem(h)]
    for i in range(1,d):
        u.append((((X-a[i])*u[i]-c[i]*u[i-1]).mul_ground(S.Rational(1,b[i]))).rem(h))
    assert ((X-a[d])*u[d]-c[d]*u[d-1]).rem(h).is_zero
    assert all((ns[-1]*u[d-i]+u[i]).rem(h).is_zero for i in range((d+1)//2))
    def sign(v):
        nonlocal lo,hi
        v=v.rem(h)
        if v.is_zero: return 0
        while True:
            l=t=S.Integer(0)
            for coeff in v.all_coeffs():
                g=l*lo,l*hi,t*lo,t*hi
                l,t=min(g)+coeff,max(g)+coeff
            if l>0: return 1
            if t<0: return -1
            lo,hi=h.refine_root(lo,hi,steps=6)
    assert all(sign(u[i]-u[i+1])>0 for i in range(d))
    z=[one-t for t in u]
    def cmp(i,j): return sign(i*i*z[j]-j*j*z[i])
    e=d if cmp(d,d-1)>=0 else d-1
    I=range(d//2+1,d-1)
    j=I[0]
    for i in I:
        if cmp(i,j)>0: j=i
    num,den=j*j*z[e],e*e*z[j]
    return j,e,(num.eval(lo)/den.eval(lo) if lo==hi else None),tuple((cmp(i,d-1),cmp(i,d)) for i in I)

totals=Counter()
signs=Counter()
for d in range(10,13):
    counts=Counter()
    for r in range(2,(d*d-1)//(4*(d-1))+1):
        for k in range(3,KMAX+1):
            gen=candidates(d,k,r)
            while batch:=list(islice(gen,1024)):
                counts["middle-completed"]+=len(batch)
                for b,c,a,ns in walk_sieve(batch):
                    counts["trace congruences"]+=1
                    if not intersections(b,c,a,ns): continue
                    counts["intersection numbers after congruences"]+=1
                    result=certify(b,c,a,ns)
                    if result is None: continue
                    counts["multiplicities"]+=1
                    j,e,ratio,sgn=result
                    signs.update(sgn)
                    print("d,r,k,n",d,r,k,sum(ns),"IA",b[:-1],c[1:],
                          "best interior,endpoint,ratio",j,e,ratio,"sign pairs",sgn,flush=True)
    totals.update(counts)
    print("finished d",d,dict(counts),flush=True)
print("Completed d=10..12 continuation:",dict(totals),"all signs",dict(signs))
```
