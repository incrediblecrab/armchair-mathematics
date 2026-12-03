```python
from math import comb, gcd
from fractions import Fraction as Q
from functools import lru_cache
from collections import defaultdict
from time import monotonic
import sympy as sp

def bc(n,k):
    return comb(n,k) if 0 <= k <= n else 0

@lru_cache(12000)
def factors(a,r):
    return [(bc(a+r-j,j),bc(a+r-j-1,j-1)) for j in range(r+1)]

def insert(F,r):
    out=defaultdict(int)
    if r==1:
        for (a,b,c),v in F.items():
            if a: out[a-1,b+1,c+1]+=a*v
            if b: out[a+1,b-1,c+1]+=b*v
            if c: out[a+1,b+1,c-1]+=c*v
        return out
    for (a,b,c),v in F.items():
        AA,BB,CC=(factors(j,r) for j in (a,b,c))
        for h,(U,u) in enumerate(AA):
            if not U: break
            for j in range(max(0,(r-h)-(c+r)//2), min(r-h,(b+r)//2)+1):
                k=r-h-j
                V,y=BB[j]; W,z=CC[k]
                e=(U*V-u*y)*W-(u*V+U*y+2*u*y)*z
                if e: out[a+r-2*h,b+r-2*j,c+r-2*k]+=v*e
    return out

def rows(F,N):
    n=N//2
    P=[[0]*(n-j+1) for j in range(n+1)]
    for (a,b,c),v in F.items():
        P[a//2][b//2]+=v
    assert all(R==R[::-1] for R in P)
    return P

def primitive(v):
    v=list(v)
    while v and v[-1]==0: v.pop()
    g=gcd(*v)
    return tuple(c//g for c in v)

@lru_cache(200)
def basis(d):
    a=tuple(comb(d,j) for j in range(d+1))
    out=[a[d%2::2]]
    for k in range(d):
        h=[a[0]]
        for x in a[1:-1]: h.append(x-h[-1])
        a=tuple(x-y for x,y in zip([0]+h,h+[0]))
        out.append(a[d%2::2])
    return tuple(zip(*out))

def angular(R,b):
    d=len(R)-1; e=d%2
    V=primitive(sum(a*c for a,c in zip(R,z)) for z in basis(d))
    C=[0]*len(V)
    for h,v in enumerate(V):
        k=e+2*h
        C[h]-=4*(k+b)**2*v
        if h: C[h-1]+=4*k*(k-1)*v
    # w=1-cos²(2theta). Remove the common positive endpoint factors
    # from f and f''. Keep their relative scaling for the sharp test.
    def shift(a):
        return tuple((-1)**j*sum(comb(k,j)*a[k] for k in range(j,len(a)))
                     for j in range(len(a)))
    return shift(V),shift(C)

def sgn(a): return (a>0)-(a<0)

def at(a,x):
    if not x: return sgn(a[0])
    if x==1: return sgn(sum(a))
    m=x.numerator; h=x.denominator.bit_length()-1
    v=a[-1]; g=0
    for c in reversed(a[:-1]):
        g+=h; v=v*m+(c<<g)
    return sgn(v)

def interval_sign(a,l,r):
    if not a: return 0
    D=max(l.denominator,r.denominator); h=D.bit_length()-1
    L=l.numerator*(D//l.denominator); R=r.numerator*(D//r.denominator)
    u=v=a[-1]; g=0
    for c in reversed(a[:-1]):
        g+=h
        u=u*(R if u<0 else L)+(c<<g)
        v=v*(L if v<0 else R)+(c<<g)
    return 1 if u>0 else -1 if v<0 else None

def remainder(a,b):
    if b[-1]<0: b=tuple(-x for x in b)
    while len(a)>=len(b):
        k=len(a)-len(b); g=gcd(a[-1],b[-1])
        q,v=b[-1]//g,a[-1]//g
        a=[q*c for c in a]
        for j,c in enumerate(b): a[k+j]-=v*c
        a=primitive(a)
    return a

def bisector(A,l,r):
    # Skip empty octaves near an exponentially small first root.
    if l:
        low=l.numerator.bit_length()-l.denominator.bit_length()-1
    else:
        low=abs(A[0]).bit_length()-abs(A[1]).bit_length()-2
    high=r.numerator.bit_length()-r.denominator.bit_length()
    if high-low>6:
        t=Q(1,1<<max(0,-((low+high)//2)))
        if l<t<r: return t
    return (l+r)/2

def detail(p,i,F,P,A,K,C,l,r):
    w,t=sp.symbols('w t')
    def pol(a,x=w): return sp.Poly.from_list(list(a[::-1]),x,domain=sp.QQ)
    N=sum(p); d=N//2-i; L=2*(d+1+N%2)
    a,k,c=map(pol,(A,K,C))
    l,r=map(sp.Rational,(l,r))
    if l!=r: assert a.count_roots(l,r)==1
    for h in (k,c,c-L*k):
        if l==r or a.gcd(h).count_roots(l,r): continue
        while h.count_roots(l,r):
            l,r=a.refine_root(l,r,steps=4)
    def sign(h):
        if l==r: return sp.sign(h.eval(l))
        return 0 if a.gcd(h).count_roots(l,r) else sp.sign(h.eval((l+r)/2))
    print("exception",p,"i",i,"w bracket",(l,r),"L",L,
          "signs K,C,C-LK",tuple(sign(h) for h in (k,c,c-L*k)))
    print("prefix rows ascending",P[i-1],P[i])
    print("A,K,C ascending",A,K,C)
    succ=rows(insert(F,2),N+2)[i]
    seq=pol(succ,t).sqf_part().sturm()
    def variations(xs):
        xs=[x>0 for x in xs if x]
        return sum(a!=b for a,b in zip(xs,xs[1:]))
    print("successor ascending",succ,"squarefree degree",seq[0].degree(),
          "Sturm variations -inf,0,+inf",
          tuple(variations(xs) for xs in ([h.LC()*(-1)**h.degree() for h in seq],
                                         [h.eval(0) for h in seq],[h.LC() for h in seq])),
          flush=True)

def probe(p):
    N=sum(p); n,b=divmod(N,2)
    F={(1,0,0):1}
    for r in p: F=insert(F,r)
    P=rows(F,N)
    A,_=angular(P[n-1],b)
    brackets=[]; positive=central=0; maxdepth=0
    for i in range(n-1,0,-1):
        d=n-i
        K,C=angular(P[i-1],b)
        assert len(brackets)==len(A)-1
        assert K[0]>0>C[0]
        anchors=brackets+([(Q(1),Q(1))] if d%2 else [])
        assert len(anchors)==len(K)-1==len(C)-1
        new=[]; last=Q(0); kr=cr=None
        for j,(l,r) in enumerate(anchors,1):
            target=(-1)**j
            al=at(A,l)
            if l!=r: assert al*at(A,r)<0
            depth=0
            while not (at(K,l)==at(K,r)==target and at(C,l)==at(C,r)==-target):
                if l==r:
                    detail(p,i,F,P,A,K,C,l,r)
                    return
                if depth%12==8:
                    if kr is None: kr,cr=remainder(K,A),remainder(C,A)
                    sk,sc=interval_sign(kr,l,r),interval_sign(cr,l,r)
                    if (sk is not None and sk!=target) or (sc is not None and sc!=-target):
                        detail(p,i,F,P,A,K,C,l,r)
                        return
                mid=bisector(A,l,r); am=at(A,mid)
                if am==0: l=r=mid
                elif am==al: l=mid
                else: r=mid
                depth+=1
                if depth>1500:
                    detail(p,i,F,P,A,K,C,l,r)
                    return
            assert last<l and at(K,last)==-target and at(C,last)==target
            new.append((last,l))
            last=r; maxdepth=max(maxdepth,depth)
        # Each gap has one root of K AND one of C. These exhaust both
        # degrees, so neither polynomial can vanish in an anchor bracket.
        positive+=len(brackets); central+=d%2
        brackets=new; A=K
    return n-1,2*positive+central,positive+central,maxdepth

def patterns(N):
    h=N//2; k=N//4
    return [(1,)*h+(N-h,), (h,N-h), (N-2*k,)+(1,)*k+(k,),
            (2,)*(h//2)+(N-2*(h//2),), (1,)*k+(N-2*k,)+(1,)*k,
            (3,N-8,5), (N//3,N//3,N-2*(N//3)), (N,)]

def main():
    assert rows(insert({(1,0,0):1},8),8)[1]==[20,400,400,20]
    start=monotonic()
    for N in (18,19,24,25,32,33,40,41,50,51,64,65,80,81,100,101,124,125,160,161):
        total=[0,0,0]; depth=0
        for j,p in enumerate(patterns(N),1):
            ans=probe(p)
            if ans is None: return
            total=[a+b for a,b in zip(total,ans[:3])]; depth=max(depth,ans[3])
            if monotonic()-start>210:
                print("partial N",N,"cases",j,"pairs/anchors/paired inflection gaps",total,
                      "max bisections",depth,flush=True)
                return
        print("N",N,"cases",j,"pairs/anchors/paired inflection gaps",total,
              "max bisections",depth,flush=True)
main()
```
