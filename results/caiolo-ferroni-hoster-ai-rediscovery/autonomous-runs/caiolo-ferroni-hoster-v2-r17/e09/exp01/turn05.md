```python
from functools import cache
from itertools import accumulate, combinations_with_replacement
from fractions import Fraction as Q
from math import comb, ceil, floor
import numpy as np

# Seek short all-field certificates: one affine separator per root gap,
# rather than a separate separator for each of up to 126 small integers q.
def J(d,terms,monomial=False):
    a=[0]*(d+2)
    a[d]=int(monomial)
    for c,h,k in terms:
        for i,v in enumerate(h):
            a[i]-=c*v
            a[i+k+1]+=c*v
    return tuple(accumulate(a[:-1]))

def mix(*terms):
    return tuple(sum(c*h[i] for c,h in terms) for i in range(len(terms[0][1])))

@cache
def engine(q):
    @cache
    def G(k,i):
        if i in (0,k): return 1
        return G(k-1,i-1)+q**i*G(k-1,i)
    @cache
    def aff(k):
        return J(k+1,[(1,(1,),k+1)]+[(G(k,i)*q**(k-i),aff(i),k-i) for i in range(k)])
    @cache
    def sub(k,i,a,b):
        if not a:
            return [(b,1)] if i==0 and b>=2 else []
        s=q**(k-i)
        return [(v,h*G(k,i)) for v,h in (
            (b,1),(1,b*(s-1)),(0,(q+1-b)*(s-1)+(s-1)*(s-q)))
            if h and a+v>=2]
    @cache
    def line(k,a,b):
        terms=[(1,(1,),k+2),(b,aff(0),k+1)]
        for i in range(k+1):
            terms.append((a*G(k,i)*q**(k-i),aff(i),k+1-i))
            if i<k:
                terms.extend((c,line(i,a,v),k-i) for v,c in sub(k,i,a,b))
        return J(k+2,terms)
    @cache
    def high(d):
        return J(d,[(G(d,i),high(d-i),i) for i in range(1,d+1)],True)
    @cache
    def suffix(d,p):
        return J(d+3-p,[(G(d,i)*q**((3-p)*(d-i)),high(d-i),i+3-p)
                        for i in range(d+1)],True)
    @cache
    def calc(r):
        m,n=r-3,r-1
        @cache
        def H(kind,a=0,b=0):
            if kind=='B': terms=[(1,(1,),suffix(m,0))]
            if kind=='T': terms=[(1,aff(0),suffix(m,1))]
            if kind=='F': terms=[(G(m,i)*q**(m-i),aff(i),suffix(m-i,1)) for i in range(m+1)]
            if kind=='L': terms=[(c,line(i,a,v),suffix(m-i,2)) for i in range(m+1)
                                  for v,c in sub(m,i,a,b)]
            out=[0]*(r+1)
            for c,h,s in terms:
                for i,u in enumerate(h):
                    for j,v in enumerate(s):
                        out[i+j]+=(-1)**r*c*u*v
            return tuple(out)
        def gamma(h):
            assert h[-1]==0 and h[:-1]==h[:-1][::-1]
            g=[]
            for j in range(n//2+1):
                g.append(h[j]-sum(v*comb(n-2*i,j-i) for i,v in enumerate(g)))
            return tuple(g)
        L=lambda a,b:H('L',a,b)
        delta=lambda a,b,c,d:mix((1,L(a,b)),(-1,L(c,d)))
        V=[gamma(mix((1,H('B')),(3,H('F')),(3,L(2,0))))]
        def add(kind,slopes,seeds):
            for seed in seeds:
                hh=mix((1,H(kind)),*((1,slopes[i]) for i in seed))
                for s in slopes:
                    V.append(gamma(mix((1,hh),(q+1-len(seed),s))))
        add('F',[L(0,0),L(2,0),delta(3,0,2,0)],[(1,1,1),(2,1),(2,2)])
        thin=[delta(0,1,0,0),delta(0,2,0,1),delta(0,3,0,2),
              delta(1,1,1,0),delta(1,2,1,1),delta(2,1,2,0)]
        add('T',thin,list(combinations_with_replacement((3,4),3))+[(5,j) for j in (3,4,5)])
        assert len(V)==52
        return V
    return calc

@cache
def windows(q,r):
    # Floating roots delimit PROPOSAL intervals only.
    mats=[]
    roots=[]
    for g in dict.fromkeys(engine(q)(r)):
        row=[v*(-(q-1))**i for i,v in enumerate(g)]
        norm=max(map(abs,row))
        if not norm: continue
        row=np.array([v/norm for v in row])
        rr=np.roots(np.trim_zeros(row[::-1],trim='f'))
        roots.append(sorted(float(z.real) for z in rr if z.real>0 and abs(z.imag)<1e-8*(1+abs(z.real))))
        mats.append(row)
    triangle=roots[0]
    assert len(triangle)==(r-1)//2
    ans=[]
    for j,(l,h) in enumerate(zip(triangle,triangle[1:])):
        cuts=sorted({l,h}|{z for rr in roots for z in rr if l<z<h})
        good=[]
        for a,b in zip(cuts,cuts[1:]):
            if b-a<1e-13: continue
            t=(a+b)/2
            if all((-1)**(j+1)*np.polynomial.polynomial.polyval(t,row)>=0 for row in mats):
                if good and abs(a-good[-1][1])<1e-11:
                    good[-1]=(good[-1][0],b)
                else:
                    good.append((a,b))
        assert good,(q,r,j)
        ans.append(max(good,key=lambda ab:ab[1]-ab[0]))
    return ans

def rationals(lo,hi,maxden,limit):
    if lo>=hi: return []
    out=[]
    mid=(lo+hi)/2
    for d in range(1,maxden+1):
        a,b=floor(lo*d)+1,ceil(hi*d)-1
        if a>b: continue
        nums={a,b,max(a,min(b,round(mid*d))),max(a,min(b,0))}
        for p in sorted(nums,key=lambda p:(abs(p),abs(p-mid*d))):
            v=Q(p,d)
            if v.denominator==d and v not in out:
                out.append(v)
                if len(out)==limit: return out
    return out

def value(g,n,b):
    v,p=g[-1],1
    for c in g[-2::-1]:
        p*=b
        v=-n*v+c*p
    return v

def candidate(r,j,start):
    qs=sorted({start,start+1,start+2,2*start,4*start,8*start,128,1024,32768})
    qs=[q for q in qs if q>=start]
    intervals=[(q-1,*windows(q,r)[j]) for q in qs]
    # Project constraints l_i*x_i < a*x_i+b < h_i*x_i onto the slope a.
    lo,hi=0.,100.
    for x,l,h in intervals:
        for y,L,H in intervals:
            if x<y: hi=min(hi,(H*y-l*x)/(y-x))
            if x>y: lo=max(lo,(H*y-l*x)/(y-x))
    for a in rationals(lo,hi,4096,15):
        bl=max(x*(l-float(a)) for x,l,h in intervals)
        bh=min(x*(h-float(a)) for x,l,h in intervals)
        for b in rationals(bl,bh,64,7):
            yield a,b

def newton(r,j,start,a,b):
    d=(r-1)//2
    D=comb(r,2)+1+d
    u,v,w=a.numerator*b.denominator,b.numerator*a.denominator,a.denominator*b.denominator
    def vals(q):
        return [(-1)**(j+1)*value(g,u*(q-1)+v,w) for g in engine(q)(r)]
    vs=[vals(q) for q in range(start,start+D+2)]
    if vs[0][0]<=0: return None
    small=None
    for row in zip(*vs):
        seq=list(row)
        for k in range(D+1):
            z=seq[0]
            if z<0: return None
            if z: small=z if small is None else min(small,z)
            seq=[x-y for x,y in zip(seq[1:],seq)]
        assert seq==[0]
    return small

for r in range(7,13):
    d=(r-1)//2
    answers=[]
    for j in range(d-1):
        hit=False
        for start in (2,3,4,8,16,32,64,128):
            for a,b in candidate(r,j,start):
                result=newton(r,j,start,a,b)
                if result is not None:
                    answers.append((start,a,b))
                    print("certified",r,"gap",j+1,"for q >=",start,
                          "positive separator magnitude",str(a),"*(q-1) +",str(b),
                          "least nonzero Newton difference",result,flush=True)
                    hit=True
                    break
            if hit: break
        if not hit:
            print("no simplified affine certificate",r,j+1,flush=True)
            break
    if len(answers)!=d-1: continue
    start=max(s for s,a,b in answers)
    slopes=[a for s,a,b in answers]
    initial=[a*(start-1)+b for s,a,b in answers]
    assert initial[0]>0 and all(x<y for x,y in zip(initial,initial[1:]))
    assert all(x<=y for x,y in zip(slopes,slopes[1:]))
    prefix=[]
    for q in range(2,start):
        zs=[]
        for j,(l,h) in enumerate(windows(q,r)):
            opts=rationals((q-1)*l,(q-1)*h,4096,20)
            z=next(z for z in opts if all(
                (-1)**(j+1)*value(g,z.numerator,z.denominator)>=int(k==0)
                for k,g in enumerate(engine(q)(r))))
            zs.append(z)
        assert zs[0]>0 and all(x<y for x,y in zip(zs,zs[1:]))
        prefix.append(tuple(map(str,zs)))
    print("rank",r,"all gaps ordered; exact finite prefix",prefix,flush=True)
```
