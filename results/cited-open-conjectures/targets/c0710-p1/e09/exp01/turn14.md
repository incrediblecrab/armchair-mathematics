```python
from itertools import combinations
from functools import lru_cache, reduce
from math import gcd, prod
from sympy import factorint

# Last reflection class: I={0,1,3,51,52,54}. At anchors 3,51 let
# s=u/v>0. In K=Q(sqrt(17)) all six pair-products of the four M-lines
# are squares: the two conjugate pairs are rational squares and turn
# 13 fixes the cross-product twist to 1. The two turn-3 patterns for
# the four L-lines differ by a common squareclass 3, so every pair
# L_i L_j has the single known squareclass T_i*T_j.
#
# Test the elliptic covers formed by two L-lines and two nonconjugate
# M-lines. Use full 2-descent since all three cubic roots are in K.
# Elements are (a,b)=a+b*w, w=(1+sqrt(17))/2, w^2=w+4.
O=(0,0); one=(1,0); D=(-1,2)
def ki(n): return (n,0)
def add(x,y): return (x[0]+y[0],x[1]+y[1])
def neg(x): return (-x[0],-x[1])
def sub(x,y): return add(x,neg(y))
def mul(x,y):
    a,b=x; c,d=y
    return (a*c+4*b*d,a*d+b*c+b*d)
def sc(k,x): return (k*x[0],k*x[1])
def conj(x): return (x[0]+x[1],-x[1])
def norm(x): return x[0]*(x[0]+x[1])-4*x[1]**2
def div(x,y):
    a,b=mul(x,conj(y)); n=norm(y)
    assert a%n==b%n==0
    return a//n,b//n
def power(x,h):
    ans=one
    while h:
        if h&1: ans=mul(ans,x)
        x=mul(x,x); h//=2
    return ans
@lru_cache(None)
def primes(n): return tuple(int(p) for p in factorint(abs(n)))
def sfi(n):
    return prod(int(p) for p,e in factorint(n).items() if e%2)
def realcl(x,sgn):
    a,b=2*x[0]+x[1],sgn*x[1]
    if not b: return int(a<0)
    if a*b>=0: return int(b<0)
    return int((a if a*a>17*b*b else b)<0)

# Minkowski bound sqrt(17)/2<2.1; both primes of norm 2 are principal.
# The fundamental unit 4+sqrt(17) has norm -1: any smaller unit >1
# would have w-coefficient 1 (no norm +/-1) or 0.
@lru_cache(None)
def places(p):
    if p==17: return (D,)
    if p!=2 and pow(17%p,(p-1)//2,p)!=1: return (ki(p),)
    for b in range(1,2*p+5):
        for a in range(-3*b-p,3*b+p+1):
            t=(a,b)
            if abs(norm(t))==p:
                return t,conj(t)
    raise AssertionError(p)

@lru_cache(None)
def rootmod(p,pi):
    return -pi[0]*pow(pi[1],-1,p)%p

def divides(x,p,pi):
    if pi[1]==0: return x[0]%p==x[1]%p==0
    return (x[0]+rootmod(p,pi)*x[1])%p==0

@lru_cache(None)
def angular2(pi):
    roots=[w for w in range(16) if (w*w-w-4)%16==0 and w%2==rootmod(2,pi)]
    assert len(roots)==1
    z=(pi[0]+pi[1]*roots[0])%16
    assert z%4==2
    return roots[0], z//2

@lru_cache(maxsize=250000)
def valu(x,p,pi):
    assert x!=O
    v=0
    while divides(x,p,pi):
        x=div(x,pi); v+=1
    return v,x

@lru_cache(maxsize=250000)
def cl(x,p,pi):
    if p==0: return realcl(x,pi)
    v,u=valu(x,p,pi)
    if p==2:
        w,j=angular2(pi)
        z=(u[0]+u[1]*w)*(j if v%2 else 1)%8
        return (v&1)|{1:0,3:6,5:4,7:2}[z]
    z=norm(u)%p if pi[1]==0 else (u[0]+rootmod(p,pi)*u[1])%p
    return (v&1)|(2*int(pow(z,(p-1)//2,p)!=1))

def hilb(x,y,p,pi):
    if p==0: return x&y
    v,w=x&1,y&1
    s,t=(x>>1)&1,(y>>1)&1
    if p==2: return (s*t+v*(y>>2)+w*(x>>2))&1
    q=p*p if pi[1]==0 else p
    return (v*t+w*s+v*w*((q-1)//2))&1

def insert(B,z):
    while z:
        j=z.bit_length()-1
        if j not in B: B[j]=z; return
        z^=B[j]

def certify(E):
    dif=[sub(a,b) for a,b in combinations(E,2)]
    ps=sorted({2}|{p for g in dif for p in primes(norm(g))})
    fin=[(p,pi) for p in ps for pi in places(p)]
    G=[ki(-1),add(ki(4),D)]+[pi for p,pi in fin]
    constraints={}
    short=[]
    for p,pi in [(0,1),(0,-1)]+fin:
        w=1 if p==0 else 3 if p==2 else 2
        B={}
        def addvec(v):
            assert reduce(int.__xor__,v)==0
            insert(B,sum(z<<(i*w) for i,z in enumerate(v)))
        for r in E:
            other=[sub(r,e) for e in E if e!=r]
            addvec([cl(sub(r,e) if e!=r else mul(*other),p,pi) for e in E])
        if p and len(B)<w:
            H=max(valu(z,p,pi)[0] for z in dif)
            units=([ki(a) for a in range(1,32,2)] if p==2 else
                   [ki(a) for a in range(1,p)] if pi[1] else
                   [(a,b) for a in range(p) for b in range(p) if a or b])
            for h in range(-2,H+6):
                if len(B)==w: break
                den=power(pi,max(-h,0)); m=power(pi,max(h,0))
                cd=cl(den,p,pi)
                for r in E:
                    if len(B)==w: break
                    base=[mul(sub(r,e),den) for e in E]
                    for u in units:
                        t=[add(z,mul(u,m)) for z in base]
                        if O in t: continue
                        v=[cl(z,p,pi)^cd for z in t]
                        if reduce(int.__xor__,v)==0: addvec(v)
                        if len(B)==w: break
        assert len(B)<=w
        if len(B)<w: short.append((p,pi,len(B),w))
        # Local Kummer image is isotropic for the product Hilbert pairing.
        for z in B.values():
            v=[(z>>(i*w))&((1<<w)-1) for i in range(3)]
            row=sum(hilb(cl(g,p,pi),v[i]^v[2],p,pi)<<(i*len(G)+j)
                    for i in range(2) for j,g in enumerate(G))
            insert(constraints,row)
    n=2*len(G)
    return n,len(constraints),n-len(constraints)-2,short

L=[(ki(-1),ki(5)),(one,ki(5)),(ki(7),ki(-1)),(ki(7),one)]
T=[1,6,6,2]
U=[(one,D),(ki(-1),D),(D,one),(D,ki(-1))]
hist={}
for i,j in combinations(range(4),2):
    a,b=L[i]; c,d=L[j]
    delta=sfi(T[i]*T[j])
    for h,k in [(0,2),(0,3),(1,2),(1,3)]:
        def transform(F):
            g,l=F
            return sub(mul(l,c),mul(g,d)),sub(mul(g,b),mul(l,a))
        P,Q=transform(U[h]); R,S=transform(U[k])
        # X=delta*P*R*(L_i/L_j), roots 0,-delta*Q*R,-delta*S*P.
        mult=sc(delta,mul(P,R))
        E=(O,sc(-delta,mul(Q,R)),sc(-delta,mul(S,P)))
        g=reduce(gcd,(abs(c) for r in E for c in r))
        scale=prod(int(p)**(int(e)//2) for p,e in factorint(g).items())
        E=tuple((a//scale**2,b//scale**2) for a,b in E)
        n,cod,ub,short=certify(E)
        hist[ub]=hist.get(ub,0)+1
        print("L",i,j,"M",h,k,"rank <=",ub,"=",n,"-",cod,"- 2",
              "incomplete local spans",short,flush=True)
        if ub<=1:
            print("  LOW RANK: roots",E,"X multiplier numerator",mult,
                  "denominator",scale**2,"times L_i/L_j",flush=True)
print("rank-upper-bound histogram",hist)
```
