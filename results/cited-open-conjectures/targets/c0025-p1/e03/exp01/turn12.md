```python
from itertools import product, combinations
from math import comb
from fractions import Fraction
from sympy import Matrix
import numpy as np

def add(x,y,t=1): return tuple(a+t*b for a,b in zip(x,y))
def sc(k,x): return tuple(k*a for a in x)
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def refl(r,s): return add(r,s,-(2*dot(r,s)//dot(s,s)))
e=[tuple(int(i==j) for j in range(4)) for i in range(4)]
short=[sc(s,x) for x in e for s in (2,-2)]+list(product((1,-1),repeat=4))
long=[add(sc(s,e[i]),e[j],t) for i,j in combinations(range(4),2) for s,t in product((2,-2),repeat=2)]
roots=set(short+long)
a=[add(sc(2,e[1]),e[2],-2),add(sc(2,e[2]),e[3],-2),sc(2,e[3]),(1,-1,-1,-1)]
b=[add(sc(2,e[0]),e[1],-2),*a[:3]]
cor=[add(e[1],e[2],-1),add(e[2],e[3],-1),*a[2:]]
iv=Matrix(cor).T.inv()
coords={r:tuple(map(int,iv*Matrix(r))) for r in short}
Id=tuple(1<<j for j in range(26));I=Id[:8]
def rt(r):
    M=list(Id)
    for i,s in enumerate(short):
        if s==sc(-1,r):
            M[i]^=sum((v%2)<<(24+j) for j,v in enumerate(coords[r][2:]))^(1<<short.index(r))
        else:
            p=sum(add(s,r,-j) in roots for j in (1,2))
            for k in (1,2):
                t=add(s,r,k)
                if t in roots and comb(p+k,k)%2: M[i]^=1<<short.index(t)
    for j,c in enumerate(cor[2:]):
        if (dot(r,c)//2)%2: M[24+j]^=1<<short.index(r)
    return tuple(M)
def image(M,x):
    y=0
    while x:
        b=x&-x;y^=M[b.bit_length()-1];x^=b
    return y
def mul(A,B):return tuple(image(A,x) for x in B)
def power(A,k):
    R=Id[:len(A)]
    while k:
        if k&1:R=mul(R,A)
        A=mul(A,A);k//=2
    return R
def rank(cols):
    piv={}
    for x in cols:
        while x and x.bit_length() in piv:x^=piv[x.bit_length()]
        if x:piv[x.bit_length()]=x
    return len(piv)
def batch(M,X):
    y=np.zeros_like(X)
    for k in range(0,len(M),8):
        t=[0]
        for c in M[k:k+8]:t += [a^c for a in t]
        y ^= np.array(t,dtype=X.dtype)[(X>>k)&255]
    return y
dual=dict(zip(a,a[::-1]));todo=list(a)
for r in todo:
    for s,t in zip(a,a[::-1]):
        u,v=refl(r,s),refl(dual[r],t)
        if u not in dual:dual[u]=v;todo.append(u)
        assert dual[u]==v
gg=[rt(sc(s,r)) for r in a for s in (1,-1)]
X=np.array([1<<24],dtype=np.uint32)
while True:
    Y=np.unique(np.concatenate([X]+[batch(M,X) for M in gg]))
    if len(Y)==len(X):break
    X=Y
assert len(X)==69888
hg=[(rt(sc(s,r)),rt(dual[sc(s,r)])) for r in b for s in (1,-1)]
def proj(M):return tuple(x&255 for x in M[:8])
def pair(x,y):return (x&(((y&85)<<1)|((y&170)>>1))).bit_count()%2
def trans(v):return tuple(z^(v if pair(z,v) else 0) for z in I)
hs=[proj(A) for A,B in hg]
i,v=next((i,v) for i,M in enumerate(hs) for v in range(1,256) if M==trans(v))
T={v:hg[i]};todo=[v]
for v in todo:
    for m,L in zip(hs,hg):
        w=image(m,v)
        if w not in T:
            T[w]=tuple(mul(g,mul(t,g)) for g,t in zip(L,T[v]));todo.append(w)
def lift(M):
    A=M;L=(Id,Id)
    for i,b in enumerate(I):
        u=A[i]
        if u==b:continue
        if pair(u,b):seq=[u^b]
        else:
            c=next(c for c in range(256) if pair(u,c) and pair(b,c)
                   and all(not pair(c^u,z) for z in I[:i]))
            seq=[u^c,c^b]
        for v in seq:
            A=mul(trans(v),A);L=tuple(mul(l,t) for l,t in zip(L,T[v]))
    assert A==I and proj(L[0])==M
    return L

# For the order-12 classes whose semisimple part has fixed dimensions
# (14,8), extract a short intrinsic label; in particular, there are two
# classes of centralizer order 1152, but only one has element order 12.
for z,c in [('040a1022150280c0',384),('0205041e342480c0',1152),('04080102201080c0',1152)]:
    A,B=lift(tuple(bytes.fromhex(z)))
    n=next(n for n in (3,6,12) if power(B,n)==Id)
    U=power(B,9)
    print("order, centralizer, rank(u-1), fixed cosets:",n,c,rank(x^y for x,y in zip(U,Id)),
          int(np.count_nonzero(batch(B,X)==X)))

# Identify the missing 21-class by the 7-class of its cube, using the
# torus labels of turn 8. This avoids a primitive-root convention.
iv=Matrix(a).T.inv()
rc={r:tuple(map(int,iv*Matrix(r))) for r in roots}
for t in ((1,2,6,9),(1,2,11,1)):
    print("order-21 torus label",t,"fixed dimensions of its cube:",
          tuple(2+sum(dot(rc[r],t)%7==0 for r in R) for R in (short,long)))

# Independently evaluate the advertised bit-mask representatives on every
# coset, including the root order and the direction of multiplication.
pos=sorted((r for r in roots if min(rc[r])>=0),key=lambda r:(sum(rc[r]),rc[r]))
rows={
    4:[(262665,7077888),(3,5505024),(11,196608),(8203,65536),(4464651,12288)],
    8:[(2099470,1024),(295179,1024),(8454407,1024),(7,1536),(263,1536),(65543,2048),(65799,2048)],
    16:[(15,64),(8207,64),(271,64),(8463,64)]}
for n,items in rows.items():
    for mask,c in items:
        M=Id
        for i,r in enumerate(pos):
            if mask>>i&1:M=mul(M,rt(r))
        assert power(M,n)==Id and power(M,n//2)!=Id and not np.any(batch(M,X)==X)
    print("order",n,"verified absent unipotent words:",[m for m,c in items])
print("Independent fixed-pair sum:")
hist={1:19214386560,3:2632089600,4:11316940800,5:5428684800,7:3684925440,
      9:400982400,12:779878400,13:171085824,16:1855143360,17:174787200,
      28:1128038400,32:329011200,48:92534400,57:620160,64:15422400,80:77112000,
      96:65802240,192:1285200,256:1285455,336:3655680,448:3855600,1280:80325,
      5376:5355,69888:1}
H=sum(hist.values());G=69888*H
D=G-69888*sum(Fraction(k,f) for f,k in hist.items())
print("H, G, D, 325D, 89G, margin:",H,G,D,325*D,89*G,325*D-89*G)
```
