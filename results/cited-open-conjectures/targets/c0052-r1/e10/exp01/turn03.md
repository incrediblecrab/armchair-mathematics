```python
from math import comb, gcd
from functools import lru_cache
from collections import defaultdict
from random import Random
from time import monotonic
import sympy as sp

def B(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def first(r):
    def luc(k):
        return r*B(r-k,k)//(r-k)
    out={}
    for h in range((r-1)//2+1):
        for j in range(max(0,r-1-h-r//2),min(r//2,r-1-h)+1):
            k=r-1-h-j
            w=B(r-1-h,h)*luc(j)*luc(k)
            assert w%r==0
            out[r-1-2*h,r-2*j,r-2*k]=w//r
    return out

@lru_cache(32768)
def ext(a,b,c,r):
    out=[]
    for h in range(r+1):
        for j in range(r-h+1):
            k=r-h-j
            A,Bb,C=a+r-h,b+r-j,c+r-k
            U,V,W=B(A,h),B(Bb,j),B(C,k)
            if not U*V*W: continue
            u,v,w=B(A-1,h-1),B(Bb-1,j-1),B(C-1,k-1)
            e=U*V*W-u*v*W-u*V*w-U*v*w-2*u*v*w
            if e: out.append(((A-h,Bb-j,C-k),e))
    return out

def insert(F,r):
    out=defaultdict(int)
    for abc,w in F.items():
        for xyz,e in ext(*abc,r): out[xyz]+=w*e
    return out

def rows(F,N):
    n=N//2
    P=[[0]*(n-j+1) for j in range(n+1)]
    for (a,b,c),w in F.items(): P[a//2][b//2]+=w
    assert all(R==R[::-1] for R in P)
    return P

def trim(a):
    a=list(a)
    while a and not a[-1]: a.pop()
    return tuple(a)

def prim(a):
    a=trim(a)
    if not a: return ()
    g=gcd(*a)
    return tuple(x//g for x in a)

def mul(a,b):
    v=[0]*(len(a)+len(b)-1)
    for j,x in enumerate(a):
        for k,y in enumerate(b): v[j+k]+=x*y
    return trim(v)

def rem(a,b):
    if b[-1]<0: b=tuple(-x for x in b)
    while len(a)>=len(b):
        k=len(a)-len(b)
        g=gcd(a[-1],b[-1])
        u,v=b[-1]//g,a[-1]//g
        a=[u*x for x in a]
        for j,x in enumerate(b): a[k+j]-=v*x
        a=trim(a)
    return prim(a)

def var(a):
    s=[x>0 for x in a if x]
    return sum(i!=j for i,j in zip(s,s[1:]))

def taq(a,h):
    if len(a)<=1: return 0
    assert a[0] and sum(a)
    da=tuple(k*a[k] for k in range(1,len(a)))
    u,v=a,rem(mul(da,rem(h,a)),a) if h else ()
    left,right=[u[0]],[sum(u)]
    while v:
        left.append(v[0]); right.append(sum(v))
        u,v=v,tuple(-x for x in rem(u,v))
    return var(left)-var(right)

@lru_cache(256)
def basis(d):
    # Successive (s-1)^k (s+1)^(d-k), by exact division by s+1.
    a=tuple(comb(d,j) for j in range(d+1))
    out=[a[d%2::2]]
    for k in range(d):
        h=[a[0]]
        for x in a[1:-1]: h.append(x-h[-1])
        assert h[-1]==a[-1]
        a=tuple(x-y for x,y in zip([0]+h,h+[0]))
        out.append(a[d%2::2])
    return tuple(out)

def angular(R):
    return prim(sum(c*x for c,x in zip(R,col)) for col in zip(*basis(len(R)-1)))

def curvature(K,e,b):
    C=[0]*len(K)
    for h,w in enumerate(K):
        k=2*h+e
        C[h]-=4*(k+b)**2*w
        if h: C[h-1]+=4*k*(k-1)*w
    return trim(C)

def witness(p,i,F,P,A,K,C):
    v,t=sp.symbols('v t')
    def pol(a,z=v): return sp.Poly.from_list(list(a[::-1]),z,domain=sp.QQ)
    N=sum(p); d=N//2-i; L=2*(d+1+N%2)
    a,k,c=map(pol,(A,K,C))
    tests=(k,c,c-L*k)
    roots=([(0,0)] if d%2 else [])+[lr for lr,m in a.intervals(eps=sp.Rational(1,10**8)) if 0<lr[1] and lr[0]<1]
    for l,r in roots:
        zs=[(h.eval(l)==0 if l==r else bool(a.gcd(h).count_roots(l,r))) for h in tests]
        while l!=r and any(h.count_roots(l,r) for h,z in zip(tests,zs) if not z):
            l,r=a.refine_root(l,r,steps=4)
        sig=[0 if z else sp.sign(h.eval((sp.Rational(l)+r)/2)) for h,z in zip(tests,zs)]
        if sig[0] and sig[0]*sig[1]<=0: continue
        print("FAIL prefix",p,"i",i,"v=cos²(2theta) interval",l,r,"L",L,"signs K,C,C-LK",sig)
        print("prefix rows ascending",P[i-1],P[i])
        print("A,K,C ascending",A,K,C)
        print("ordinary rational remainders C and C-LK",c.rem(a).as_expr(),(c-L*k).rem(a).as_expr())
        succ=rows(insert(F,2),N+2)[i]
        ss=pol(succ,t); ch=ss.sqf_part().sturm()
        print("successor ascending",succ,"squarefree degree",ch[0].degree(),
              "variations -inf,0,+inf",var([h.LC()*(-1)**h.degree() for h in ch]),
              var([h.eval(0) for h in ch]),var([h.LC() for h in ch]),flush=True)
        return True
    return False

def probe(p,inds=None):
    F=first(p[0]); N=sum(p)
    for r in p[1:]: F=insert(F,r)
    P=rows(F,N); memo={}
    def ang(i):
        if i not in memo: memo[i]=angular(P[i])
        return memo[i]
    pairs=anchors=equal=0
    for i in (range(1,N//2) if inds is None else inds):
        d=N//2-i; A,K=ang(i),ang(i-1); m=len(A)-1
        C=curvature(K,(d+1)%2,N%2)
        H=mul(K,C)
        q=taq(A,H)
        if q!=-m or (d%2 and K[0]*C[0]>=0):
            assert taq(A,(1,))==m
            if witness(p,i,F,P,A,K,C): return None
            eq=m-taq(A,mul(H,H))
            assert q==-(m-eq)
            equal+=2*eq+int(d%2 and C[0]==0)
        pairs+=1; anchors+=2*m+d%2
    return pairs,anchors,equal

def sample(N):
    rng=Random(17053+N)
    yield (N,)
    yield (1,)*N
    yield (N//2,)+(1,)*(N-N//2)
    yield (N-2,2)
    yield (2,)*(N//2)+(1,)*(N%2)
    for j in range(3):
        q=[]; todo=N
        while todo:
            k=rng.randint(1,min(8,todo))
            q.append(k);todo-=k
        yield tuple(q)

def main():
    for r in range(1,16):
        assert first(r)==dict(ext(1,0,0,r))
    assert rows(first(8),8)[1]==[20,400,400,20]
    start=monotonic()
    for N in (16,17,20,21,24,25,30,31,40,41,50,51,60,61,72,73,84,85,100,101):
        tot=[0,0,0]
        for cnt,p in enumerate(sample(N),1):
            result=probe(p)
            if result is None: return
            tot=[a+b for a,b in zip(tot,result)]
            if monotonic()-start>210:
                print("partial N",N,"cases",cnt,"pairs/anchors/equal",tot); return
        print("N",N,"cases",cnt,"pairs/anchors/equal",tot,flush=True)
main()
```
