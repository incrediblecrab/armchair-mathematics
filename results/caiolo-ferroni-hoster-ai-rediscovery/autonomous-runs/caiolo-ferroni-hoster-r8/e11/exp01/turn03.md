```python
from functools import cache
from itertools import product
from collections import Counter
from fractions import Fraction
from math import comb
import sympy as sp

def cls(a):
    assert a % 5
    return 1 if a % 5 in (1, 4) else 2

def lines(n):
    return (5**n - 1)//4

@cache
def norms(k,e):
    if not k:
        assert e == 1
        return (1,0,0,0,0)
    a = norms(k-1,1)
    return tuple(sum(a[(i-e*j*j)%5] for j in range(5)) for i in range(5))

def block(A,B):
    return tuple(r+(0,)*len(B) for r in A)+tuple((0,)*len(A)+r for r in B)

def dot(a,b):
    return sum(i*j for i,j in zip(a,b))%5

@cache
def core(T):
    n,k,e,m,t=T
    A=l=w=()
    if m in "RF":
        A=((0,),); l=(int(m=="F"),); w=(1,) if m=="R" else ()
    if m in "DW":
        A=((t,),) if t else ((0,1),(1,0))
        l=A[0]; w=(1,)+(0,)*(len(A)-1) if m=="W" else ()
    j=len(A) if m in "DW" else 0
    return A,l,w,k-j,cls(e*(t if j and t else 1)),n-k-(len(A)-j)

@cache
def classify(G,l,inside,wn):
    nonzero=any(l)
    A=[list(r) for r in G]; b=list(l); k=0; e=1; t=0
    while A:
        I=range(len(A))
        i=next((i for i in I if A[i][i]),None)
        if i is None:
            ij=next(((i,j) for i in I for j in range(i) if A[i][j]),None)
            if ij is None: break
            i,j=ij; d=(2*A[i][j])%5
            for z in I:
                if z!=i: A[z][i]=A[i][z]=(A[i][z]+A[j][z])%5
            A[i][i]=d; b[i]=(b[i]+b[j])%5
        a=A[i][i]; inv=pow(a,-1,5); J=[j for j in I if j!=i]
        t=(t+b[i]**2*inv)%5; e=cls(e*a); k+=1
        b=[(b[j]-A[j][i]*b[i]*inv)%5 for j in J]
        A=[[(A[j][z]-A[j][i]*A[i][z]*inv)%5 for z in J] for j in J]
    if inside:
        assert not any(b)
        return k,e,"W" if nonzero else "R",wn
    if any(b): return k,e,"F",0
    return (k,e,"D",t) if nonzero else (k,e,"Z",0)

@cache
def cut(G,l,w,h,t):
    i=next(i for i,v in enumerate(h) if v)
    J=[j for j in range(len(h)) if j!=i]
    c=[-h[j]*pow(h[i],-1,5)%5 for j in J]
    B=tuple(tuple((G[j][z]+a*G[i][z]+b*G[j][i]+a*b*G[i][i])%5
                  for z,b in zip(J,c)) for j,a in zip(J,c))
    v=tuple((l[j]+a*l[i])%5 for j,a in zip(J,c))
    return classify(B,v,bool(w) and dot(w,h)==0,t if w else 0)

@cache
def hyper(T):
    n,k,e,m,t=T
    if n==0: return {}
    A,l,w,j,ed,u=core(T); ans=Counter()
    for s,cnt in [(-1,1)]+[(s,v-(s==0)) for s,v in enumerate(norms(j,ed))]:
        if not cnt: continue
        B=() if s<0 else (((s,),) if s else ((0,1),(1,0)))
        rem=j-len(B); re=cls(ed*(s if s>0 else 1))
        for f,fr in ((0,1),(1,5**u-1)):
            if not fr: continue
            G=block(block(A,B),((0,),) if f else ())
            pad=(0,)*(len(B)+f)
            for a in product(range(5),repeat=len(A)):
                h=a+(B[0] if B else ())+((1,) if f else ())
                if not any(h): continue
                kk,ee,mm,tt=cut(G,l+pad,w+pad if w else (),h,t)
                ans[n-1,kk+rem,cls(ee*re),mm,tt]+=cnt*fr
    assert all(v%4==0 for v in ans.values())
    ans={a:v//4 for a,v in ans.items()}
    assert sum(ans.values())==lines(n)
    return ans

@cache
def down(T):
    row={T:1}; out=dict(row)
    for d in range(1,T[0]+1):
        nxt=Counter()
        for a,v in row.items():
            for b,c in hyper(a).items(): nxt[b]+=v*c
        den=lines(d)
        assert all(v%den==0 for v in nxt.values())
        row={b:v//den for b,v in nxt.items()}
        out.update(row)
    return out

BOT=(0,0,1,"Z",0)
@cache
def points(T,m):
    r={}
    for p,v in down(T).items():
        n,k,e,mode,t=p
        if n!=1: continue
        inH=mode in "ZR"
        if (bool(m & (2*e if k else 1)) if inH else k==0): r[p]=v
    return r

@cache
def count(T,m): return sum(points(T,m).values())

@cache
def flat(T,m): return all(count(K,m)<count(T,m) for K in hyper(T))

# Exact Kronecker encoding. Even summing absolute chain weights at x=1
# costs at most 4^14 times the number of full flags (times 2^14 for H).
X=1<<320
assert 8**14 * __import__("math").prod(lines(i) for i in range(1,15)) < X
R=[(-X)**d for d in range(15)]
B=[(-1)**d*((X**(d+1)-1)//(X-1)) for d in range(15)]
def decode(h,n=14):
    v=[]
    for i in range(n):
        h,c=divmod(h,X); v.append(c)
    assert h==0 and v==v[::-1] and v[0]>0
    return tuple(v)

@cache
def lower(T,m):
    # F* = B^{-1}; H* = F* R. Lower intervals via exact subspace counts.
    n=T[0]
    if n==0: return 1,1
    if not flat(T,m): return 0,0
    a=[0]*(n+1)
    for K,v in down(T).items():
        if K!=T: a[n-K[0]]+=v*lower(K,m)[0]
    f=-sum(b*c for b,c in zip(B,a))
    return f,f+sum(b*c for b,c in zip(R,a))

def upper(T,m):
    size=down(T)
    h={b:R[T[0]-b[0]]*v for b,v in size.items() if flat(b,m)}
    for a in sorted(h,reverse=True):
        n=a[0]; g=h[a]; coeff=[-g*b for b in B[:n+1]]
        for b,v in down(a).items():
            if b!=a and b in h: h[b]+=v*coeff[n-b[0]]
        h[a],r=divmod(g,size[a]); assert r==0
    assert h[BOT]==lower(T,m)[1]
    return h

def singles(T,m):
    h=upper(T,m); size=down(T); agg=Counter()
    for U,g in h.items():
        if U[0]<2: continue
        du=points(U,m)
        for K,v in hyper(U).items():
            if not flat(K,m) or count(U,m)-count(K,m)!=1: continue
            dk=points(K,m)
            p,=(p for p in du if du[p]!=dk.get(p,0))
            agg[p]+=size[U]*v*lower(K,m)[1]*g
    out={}
    for p in points(T,m):
        a,r=divmod(agg[p],size[p]); assert r==0
        out[p]=decode(h[BOT]-(1+X)*h[p]-X*a)
    return out

z=sp.Symbol("z")
def gamma(h):
    d=len(h)-1; g=[]
    for i in range(d//2+1):
        g.append(h[i]-sum(c*comb(d-2*j,i-j) for j,c in enumerate(g)))
    return tuple(g)

@cache
def gaps(h,gam=False):
    a=gamma(h) if gam else h
    P=sp.Poly.from_list([(-1)**i*a[i] for i in reversed(range(len(a)))],z)
    iv=P.intervals(eps=sp.Rational(1,10**24),inf=0,
                   **({} if gam else {"sup":sp.Integer(1)}))
    assert len(iv)==(6 if gam else 7) and all(k==1 for _,k in iv)
    def frac(x): return Fraction(int(x.p),int(x.q))
    iv=[(frac(l),frac(u)) for (l,u),k in iv]
    r=[(v[0]/u[1],v[1]/u[0]) for u,v in zip(iv,iv[1:])]
    j=min(range(len(r)),key=lambda i:r[i][0])
    assert all(i==j or r[j][1]<v[0] for i,v in enumerate(r))
    return j+1,r[j],iv

def compare(a,b):
    if a[1]<b[0]: return -1
    if b[1]<a[0]: return 1
    if a==b: return 0
    raise ArithmeticError("insufficient isolation")

def enclosure(iv,d=15):
    s=10**d
    return (iv[0]*s).__floor__(),(iv[1]*s).__ceil__()

total=number=0
for e,t in product((1,2),(0,1,2)):
    T=(14,14,e,"W",t)
    base=decode(lower(T,1)[1])
    for m in (0,2,3,4,5,6,7):
        h=decode(lower(T,m)[1])
        gsel=compare(gaps(h,True)[1],gaps(base,True)[1])<0
        i,rm,iv=gaps(h)
        hsel=compare(rm,gaps(base)[1])<0
        if not(gsel or hsel): continue
        post=singles(T,m); total+=len(post)
        for p,a in post.items():
            j,ra,va=gaps(a)
            if compare(ra,rm)<0:
                number+=1
                print("NARROW", (e,t,m,p), "pair(before,after)",(i,j),
                      "post |x| isolators / 10^15", [enclosure(v) for v in va[j-1:j+1]],
                      "ratios before,after / 10^15",enclosure(rm),enclosure(ra),flush=True)
    print("finished",e,t,"cumulative singles,narrowed",total,number,flush=True)
print("TOTAL",total,number)
```
