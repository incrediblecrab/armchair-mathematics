```python
from itertools import combinations, product
from collections import Counter, defaultdict
from functools import reduce, cache
from fractions import Fraction as F
from math import gcd, isqrt
from operator import and_, or_
from hashlib import sha256
import numpy as np
from sympy import factorint

def mask(I):
    return sum(1 << i for i in set(I))
def inds(m):
    return tuple(i for i in range(57) if int(m)>>i&1)
def digest(x):
    return sha256(np.sort(x).astype("<u8").tobytes()).hexdigest()
def counts(x):
    if hasattr(np,"bitwise_count"):
        return np.bitwise_count(x)
    x=x-((x>>1)&np.uint64(0x5555555555555555))
    x=(x&np.uint64(0x3333333333333333))+((x>>2)&np.uint64(0x3333333333333333))
    return (((x+(x>>4))&np.uint64(0x0f0f0f0f0f0f0f0f))*np.uint64(0x0101010101010101))>>56
def placements(S):
    D=max(S)
    return {mask(t+k*i for i in R) for k in range(1,56//D+1)
            for R in (S,[D-i for i in S]) for t in range(57-k*D)}
def anyof(x,ws):
    y=np.zeros(len(x),dtype=bool)
    for w in ws:
        w=np.uint64(w)
        y|=(x&w)==w
    return y
bench=(0,1,2,5,7,12,15,22,26,35,40,51)
other=sorted(set(range(57))-set(bench))
parts=[]
for k in (10,11,12):
    a=np.array([mask(S) for S in combinations(bench,k)],dtype="uint64")
    b=np.array([mask(S) for S in combinations(other,13-k)],dtype="uint64")
    parts.append((a[:,None]|b).ravel())
x=np.concatenate(parts)
for d in range(1,19):
    x=x[(x&(x>>d)&(x>>(2*d))&(x>>(3*d)))==0]
for n,L in enumerate((7,12,15,22,26,35,40,51),start=5):
    for d in range(1,56//(n-1)+1):
        for t in range(57-(n-1)*d):
            if t+(L-1)*d<=56 or t<d:
                w=np.uint64(mask(range(t,min(t+L*d,57),d)))
                x=x[counts(x&w)<n]
old=[(1,2,31,53,55),(1,11,12,23,24),(2,24,26,53,55),(3,22,25,51,54),
     (1,3,13,53,54),(1,23,41,52,54),(1,2,12,53,55),(1,11,30,41,52)]
P=x[~anyof(x,set.union(*(placements((0,*s)) for s in old)))]
assert digest(P)=="455d66388d200bcc81f549f16c75c5e2bb8bcd3ec69e9db5a54ed915176f6c7a"
rows=[
((2,13,18,31,53),(19,23)), ((2,13,18,41,53),(19,29,31)),
((2,13,27,41,53),(19,29,31)), ((2,13,31,41,53),(19,23)),
((2,13,18,48,53),(19,29,31)), ((1,12,22,51,53),(19,23)),
((1,22,35,40,53),(19,23,29)), ((2,13,31,52-21,52),(19,23)),
((2,13,31,46,53),(19,)), ((2,27,38,41,53),(23,29,31)),
((1,12,15,51,53),(23,29,31)), ((1,12,17,30,51),(19,23,31)),
((2,18,27,31,51),(19,)), ((5,22,35,40,53),(19,23,29)),
((2,27,31,48,53),(19,)), ((1,12,37,40,52),(19,23,29,31))]
rows[7]=((2,13,18,31,52),(19,23))
bad={}
for p in (19,23,29,31):
    qr={j*j%p for j in range(1,p)}
    fits=np.zeros(len(P),dtype=bool)
    for t in range(p):
        for pos in (False,True):
            reject=mask(i for i in range(57) if (i+t)%p and (((i+t)%p in qr)!=pos))
            fits|=(P&np.uint64(reject))==0
    bad[p]=~fits
rm=np.zeros(len(P),dtype=bool)
for S,ps in rows:
    rm|=anyof(P,placements((0,*S))) & reduce(or_,(bad[p] for p in ps))
assert digest(P[rm])=="c4ff36dfc3d9da7efcff1ec9b2324023278e60427c3a77e61dd8b9b552712b44"
R=P[~rm]
def pack(z):
    return int.from_bytes(np.packbits(z,bitorder="little").tobytes(),"little")
def unpack(b):
    return np.unpackbits(np.frombuffer(b.to_bytes((len(R)+7)//8,"little"),dtype=np.uint8),
                         bitorder="little")[:len(R)].astype(bool)
bits=[pack((R & np.uint64(1<<i))!=0) for i in range(57)]
ALL=(1<<len(R))-1
def support(I):
    return reduce(and_,(bits[i] for i in I),ALL)
def sq(z):
    if z<0:
        return None
    a,b=isqrt(z.numerator),isqrt(z.denominator)
    return F(a,b) if a*a==z.numerator and b*b==z.denominator else None
def compatible(vals):
    v=next((x for x in vals if x),0)
    return all(sq(x*v) is not None for x in vals)
@cache
def possible(x):
    vals=[x.numerator+i*x.denominator for i in range(57)]
    zeros=[i for i,n in enumerate(vals) if not n]
    groups=[]
    for i,n in enumerate(vals):
        if not n:
            continue
        for g in groups:
            h=n*vals[g[0]]
            if h>=0 and isqrt(h)**2==h:
                g.append(i)
                break
        else:
            groups.append([i])
    b=0
    for g in groups:
        if len(g)+len(zeros)>=13:
            I=g+zeros
            q=x.denominator*vals[g[0]]
            a=x.numerator*vals[g[0]]
            print("WIN at 57, a,q,indices:",a,q,I,flush=True)
            b|=pack((R & np.uint64(mask(I)))==R)
    return b

def orient(s):
    s=sorted(s)
    d=reduce(gcd,(j-s[0] for j in s))
    K=tuple((j-s[0])//d for j in s)
    T=tuple(K[-1]-j for j in reversed(K))
    return (K,s[0],d) if K<=T else (T,s[-1],-d)

def add(P,Q,h,k):
    if P is None or Q is None:
        return Q if P is None else P
    x,y=P; z,w=Q
    if x==z and y==-w:
        return None
    m=(w-y)/(z-x) if x!=z else (3*x*x+2*h*x+k)/(2*y)
    u=m*m-h-x-z
    return u,m*(x-u)-y

def insert(B,w):
    while w:
        j=w.bit_length()-1
        if j not in B:
            B[j]=w
            return
        w^=B[j]
def loc(n,p):
    if not p:
        return int(n<0)
    v=0
    while n%p==0:
        v+=1
        n//=p
    if p==2:
        return (v%2)|(2*int(n%4==3))|(4*int(n%8 in (3,5)))
    return (v%2)|(2*int(pow(n%p,(p-1)//2,p)!=1))
def descent(a,b):
    ps=[0,*sorted(factorint(2*a*b*(b-a)))]
    gens=[-1,*ps[1:]]
    eq={}
    for p in ps:
        dim=1 if not p else 3 if p==2 else 2
        B={}
        def use(n,den=1):
            f=[n,n+a*den,n+b*den]
            if 0 in f:
                k=f.index(0)
                f[k]=f[(k+1)%3]*f[(k+2)%3]
            l,m,o=[loc(j,p) for j in f]
            if l^m^o==0:
                insert(B,l|(m<<dim))
        for r in (0,-a,-b):
            use(r)
        if p:
            for v in range(32):
                if len(B)==dim:
                    break
                for r in (0,-a,-b):
                    for j in range(1,min(2*p+8,160)):
                        if j%p:
                            use(r+j*p**v)
                            use(r-j*p**v)
                    if len(B)==dim:
                        break
                if p==2 and v==0:
                    for j in range(1,64,2):
                        use(j,4)
        assert len(B)==dim,(a,b,p,B)
        cols=[loc(n,p)<<shift for shift in (0,dim) for n in gens]
        for h in range(1,1<<(2*dim)):
            if all((h&u).bit_count()%2==0 for u in B.values()):
                insert(eq,sum(((h&u).bit_count()%2)<<j for j,u in enumerate(cols)))
    return 2*len(gens)-len(eq)

@cache
def finite(S):
    _,e,f,g=S
    a,b=e*(g-f),f*(g-e)
    h,k=a+b,a*b
    D=(F(e*f),F(e*f*g))
    T=D
    for n in range(2,9):
        T=add(T,D,h,k)
        if T is None:
            break
    else:
        return None
    if descent(a,b)!=2:
        return None
    roots=(0,-a,-b)
    tors0={None,*[(F(r),F(0)) for r in roots]}
    tors=set(tors0)
    T=None
    for _ in range(n-1):
        T=add(T,D,h,k)
        tors.update(add(T,U,h,k) for U in tors0)
    if len(tors)==8:
        for x,y in [T for T in tors if T is not None and T[1]]:
            rs=[sq(x-r) for r in roots]
            if None in rs:
                continue
            for i,j,l in product(*[(r,-r) for r in rs]):
                if i*j*l!=-y:
                    continue
                u=x+i*j+i*l+j*l
                H=(u,-y-(i+j+l)*(u-x))
                assert add(H,H,h,k)==(x,y)
                tors.update(add(H,T,h,k) for T in list(tors))
                break
            if len(tors)==16:
                break
    assert len(tors) in (8,12,16)
    ts={F(0)}|{F(e*f*g,T[0]-e*f) for T in tors if T is not None and T[0]!=e*f}
    return tuple(sorted(t for t in ts if compatible([t+j for j in S])))

# Direct applications are an overlap control, not credited to the projection.
direct=0
direct_shapes=Counter()
for g in range(3,57):
    for e,f in combinations(range(1,g),2):
        S=(0,e,f,g)
        if gcd(gcd(e,f),g)!=1 or S>(0,g-f,g-e,g):
            continue
        ts=finite(S)
        if ts is None:
            continue
        for w in placements(S):
            I=inds(w)
            b=support(I)
            if not b:
                continue
            _,s,d=orient(I)
            b&=~reduce(or_,(possible(d*t-s) for t in ts),0)
            direct|=b
            direct_shapes[S]+=int(bool(b))
print("direct finite-quartet control: mask count and active shapes:",
      direct.bit_count(),len(direct_shapes),flush=True)

pts=sorted((i+j,i*j,i,j) for j in range(57) for i in range(j+1))
lines={}
for k,(s,t,i,j) in enumerate(pts):
    groups=defaultdict(list)
    for z,w,l,r in pts[k+1:]:
        if z==s or i in (l,r) or j in (l,r):
            continue
        u,v=w-t,z-s
        g=gcd(u,v)
        groups[u//g,v//g].append((z,l,r))
    for (u,v),hs in groups.items():
        key=(u,v,v*t-u*s)
        if len(hs)>=3 and key not in lines:
            lines[key]=[(s,i,j)]+hs

projected=0
byshape=defaultdict(int)
bydiag=defaultdict(int)
best=[]
for (u,v,c),ps in lines.items():
    data=[(s,i,j,ALL if i==j else bits[i]&bits[j]) for s,i,j in ps]
    for ss in combinations([row for row in data if row[3]],4):
        b=reduce(and_,(z[3] for z in ss))
        if not b:
            continue
        S,s,d=orient(z[0] for z in ss)
        ts=finite(S)
        if ts is None:
            continue
        xs={F(-u,v)}
        for t in ts:
            L=s-d*t
            delta=L*L-4*(c+u*L)/v
            r=sq(delta)
            if r is not None:
                xs.update(((-L+r)/2,(-L-r)/2))
        pairs=tuple((i,j) for z,i,j,_ in ss)
        I=sorted({n for i,j in pairs if i!=j for n in (i,j)})
        xs=sorted(x for x in xs if compatible([x+i for i in I]))
        b&=~reduce(or_,(possible(x) for x in xs),0)
        if not b:
            continue
        byshape[S]|=b
        bydiag[sum(i==j for i,j in pairs)]|=b
        projected|=b
        fresh=b&~direct
        sample=fresh or b
        best.append((fresh.bit_count(),b.bit_count(),tuple(I),(u,v,c),pairs,S,
                     tuple(map(str,ts)),tuple(map(str,xs)),inds(R[(sample&-sample).bit_length()-1])))
print("projected distinct, overlap with direct, projected only, union, untouched:",
      projected.bit_count(),(projected&direct).bit_count(),(projected&~direct).bit_count(),
      (projected|direct).bit_count(),(ALL&~(projected|direct)).bit_count())
for label,b in (("projected",projected),("projected only",projected&~direct),
                ("after both",ALL&~(projected|direct))):
    print(label,"digest:",digest(R[unpack(b)]))
print("projected coverage by number of free diagonals (total, beyond direct):",
      [(j,b.bit_count(),(b&~direct).bit_count()) for j,b in sorted(bydiag.items())])
print("by shape (total, beyond direct):",
      [(S,b.bit_count(),(b&~direct).bit_count()) for S,b in sorted(byshape.items())])
print("witness rows: fresh / total / required / line / pairs / sum shape / t list / original x list / sample")
for row in sorted(best,reverse=True)[:12]:
    print(row)
```
