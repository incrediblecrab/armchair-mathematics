```python
from itertools import combinations
from functools import reduce, cache
from collections import Counter, defaultdict
from operator import and_, or_
from fractions import Fraction as F
from math import gcd, isqrt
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
    b=np.zeros(len(x),dtype=bool)
    for w in ws:
        w=np.uint64(w)
        b|=(x&w)==w
    return b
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
rows=[
((2,13,18,31,53),(19,23)), ((2,13,18,41,53),(19,29,31)),
((2,13,27,41,53),(19,29,31)), ((2,13,31,41,53),(19,23)),
((2,13,18,48,53),(19,29,31)), ((1,12,22,51,53),(19,23)),
((1,22,35,40,53),(19,23,29)), ((2,13,18,31,52),(19,23)),
((2,13,31,46,53),(19,)), ((2,27,38,41,53),(23,29,31)),
((1,12,15,51,53),(23,29,31)), ((1,12,17,30,51),(19,23,31)),
((2,18,27,31,51),(19,)), ((5,22,35,40,53),(19,23,29)),
((2,27,31,48,53),(19,)), ((1,12,37,40,52),(19,23,29,31))]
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
R=P[~rm]
assert digest(R)=="ab44df78beb3a274a488b4b8cf6253483e0dbbcf1e0aef9f94983a35838ba060"
def pack(z):
    return int.from_bytes(np.packbits(z,bitorder="little").tobytes(),"little")
bits=[pack((R & np.uint64(1<<i))!=0) for i in range(57)]
ALL=(1<<len(R))-1
def support(I):
    return reduce(and_,(bits[i] for i in I),ALL)
def sel(b):
    z=np.unpackbits(np.frombuffer(b.to_bytes((len(R)+7)//8,"little"),dtype=np.uint8),
                    bitorder="little")[:len(R)]
    return R[z.astype(bool)]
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
@cache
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
        assert len(B)==dim
        cols=[loc(n,p)<<shift for shift in (0,dim) for n in gens]
        for h in range(1,1<<(2*dim)):
            if all((h&u).bit_count()%2==0 for u in B.values()):
                insert(eq,sum(((h&u).bit_count()%2)<<j for j,u in enumerate(cols)))
        if (a,b)==(1,16):
            print("E=X(X+1)(X+16), place/local echelon basis/cumulative rank:",p,sorted(B.values()),len(eq))
    return 2*len(gens)-len(eq)
def cubic(S):
    _,e,f,g=S
    a,b=e*(g-f),f*(g-e)
    return a,b,(F(e*f),F(e*f*g))
@cache
def finite(S):
    a,b,D=cubic(S)
    T=D
    for _ in range(2,9):
        T=add(T,D,a+b,a*b)
        if T is None:
            return descent(a,b)==2
    return False

# Turn 6 checked every permitted original ratio for these finite direct shapes.
left=ALL
for g in range(3,57):
    for e,f in combinations(range(1,g),2):
        S=(0,e,f,g)
        if gcd(gcd(e,f),g)==1 and S<=(0,g-f,g-e,g) and finite(S):
            for w in placements(S):
                left &= ~support(inds(w))
assert digest(sel(left))=="4ede594900865a70e40f1b2b23670ed1968dc25f43fa887161d555c7cc7c9841"
print("ten direct-control survivors, and max hits in contiguous windows of lengths 52,54:")
for H in sorted(map(int,sel(left))):
    print(inds(H),tuple(max((H & (((1<<n)-1)<<t)).bit_count() for t in range(58-n)) for n in (52,54)))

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
shapes=defaultdict(int)
for ps in lines.values():
    data=[(s,ALL if i==j else bits[i]&bits[j]) for s,i,j in ps]
    for size in range(4,len(data)+1):
        anyhit=False
        for ss in combinations(data,size):
            h=reduce(and_,(z[1] for z in ss))
            if h:
                anyhit=True
                shapes[orient(z[0] for z in ss)[0]]|=h
        if not anyhit:
            break

# Check whether the sum positions themselves admit four or five strictly
# positive squares in a nonconstant progression. This is not a lift to H.
def square_example(t,S):
    if t is None:
        return None
    n,d=t.numerator,t.denominator
    vals=[n+d*i for i in S]
    a,q=n*n,n*d
    if q and all(z*n>0 and isqrt(z*n)**2==z*n for z in vals):
        return a,q
    return None

@cache
def multiples(S):
    a,b,D=cubic(S)
    _,e,f,g=S
    T=D
    ts=[]
    for j in range(2,10):
        T=add(T,D,a+b,a*b)
        if T is None:
            break
        if j%2 and T[0]!=e*f:
            t=F(e*f*g,T[0]-e*f)
            if square_example(t,S):
                ts.append(t)
    return tuple(ts)
def find_example(S):
    for K in combinations(S,4):
        T,s,d=orient(K)
        for t in multiples(T):
            z=square_example(d*t-s,S)
            if z:
                return z
    # Ratio of the roots of the first two hits; both directions are included.
    e=S[1]
    for den in range(1,151):
        for num in range(1,151):
            if den!=num and gcd(den,num)==1:
                v=num*num-den*den
                if all((z:=e*e*den*den+e*i*v)>0 and isqrt(z)**2==z for i in S[2:]):
                    return e*e*den*den,e*v
    return None

examples={S:find_example(S) for S in shapes}
for S,z in examples.items():
    if z is not None:
        a,q=z
        assert q and all(a+i*q>0 and isqrt(a+i*q)**2==a+i*q for i in S)
for k in sorted(set(map(len,shapes))):
    sk=[S for S in shapes if len(S)==k]
    active=reduce(or_,(shapes[S] for S in sk),0)
    unknown=reduce(or_,(shapes[S] for S in sk if not examples[S]),0)
    print("order, normalized shapes, shapes exhibiting positive nonconstant squares, masks active,",
          "active among last ten, lacking a sum witness among last ten:",
          k,len(sk),sum(bool(examples[S]) for S in sk),active.bit_count(),
          (active&left).bit_count(),(unknown&left).bit_count())
for S,b in sorted(shapes.items()):
    if b&left:
        print("last-ten active sum pattern:",S,"mask count",(b&left).bit_count(),
              "square-progression certificate (a,q):",examples[S])
print("per remaining mask: number of supported normalized quartet and quintet shapes")
for H in sorted(map(int,sel(left))):
    j=int(np.flatnonzero(R==H)[0])
    print(H,tuple(sum(b>>j&1 for S,b in shapes.items() if len(S)==k) for k in (4,5)))
```
