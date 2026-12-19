```python
from itertools import product, combinations
from math import comb
from fractions import Fraction
import numpy as np
from sympy import Matrix

def add(x,y,t=1): return tuple(a+t*b for a,b in zip(x,y))
def sc(k,x): return tuple(k*a for a in x)
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def refl(r,s): return add(r,s,-(2*dot(r,s)//dot(s,s)))
e=[tuple(int(i==j) for j in range(4)) for i in range(4)]
short=[sc(s,x) for x in e for s in (2,-2)]+list(product((1,-1),repeat=4))
roots=set(short)|{add(sc(s,e[i]),e[j],t) for i,j in combinations(range(4),2) for s,t in product((2,-2),repeat=2)}
a=[add(sc(2,e[1]),e[2],-2),add(sc(2,e[2]),e[3],-2),sc(2,e[3]),(1,-1,-1,-1)]
b=[add(sc(2,e[0]),e[1],-2),*a[:3]]
cor=[add(e[1],e[2],-1),add(e[2],e[3],-1),*a[2:]]
iv=Matrix(cor).T.inv()
coords={r:tuple(map(int,iv*Matrix(r))) for r in short}
Id=tuple(1<<j for j in range(26))
I=Id[:8]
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
        b=x&-x; y^=M[b.bit_length()-1]; x^=b
    return y
def mul(A,B): return tuple(image(A,x) for x in B)
def batch(M,X):
    y=np.zeros_like(X)
    for k in range(0,len(M),8):
        t=[0]
        for c in M[k:k+8]: t += [a^c for a in t]
        y ^= np.array(t,dtype=X.dtype)[(X>>k)&255]
    return y
def power(A,k):
    R=Id[:len(A)]
    while k:
        if k&1:R=mul(R,A)
        A=mul(A,A); k//=2
    return R
def order(M):
    P=M; n=1
    while P!=Id[:len(M)]:
        n+=1; P=mul(P,M)
        assert n<256
    return n
def rank(cols):
    piv={}
    for x in cols:
        while x and x.bit_length() in piv: x^=piv[x.bit_length()]
        if x:piv[x.bit_length()]=x
    return len(piv)

dual=dict(zip(a,a[::-1])); todo=list(a)
for r in todo:
    for s,t in zip(a,a[::-1]):
        u,v=refl(r,s),refl(dual[r],t)
        if u not in dual: dual[u]=v; todo.append(u)
        assert dual[u]==v
gg=[rt(sc(s,r)) for r in a for s in (1,-1)]
X=np.array([1<<24],dtype=np.uint32)
while True:
    Y=np.unique(np.concatenate([X]+[batch(M,X) for M in gg]))
    if len(Y)==len(X): break
    X=Y
assert len(X)==69888
hg=[(rt(sc(s,r)),rt(dual[sc(s,r)])) for r in b for s in (1,-1)]
def proj(M):return tuple(x&255 for x in M[:8])
def pair(x,y):return (x&(((y&85)<<1)|((y&170)>>1))).bit_count()%2
def trans(v):return tuple(z^(v if pair(z,v) else 0) for z in I)
hs=[proj(A) for A,B in hg]
i,v=next((i,v) for i,M in enumerate(hs) for v in range(1,256) if M==trans(v))
T={v:hg[i]}; todo=[v]
for v in todo:
    for m,L in zip(hs,hg):
        w=image(m,v)
        if w not in T:
            T[w]=tuple(mul(g,mul(t,g)) for g,t in zip(L,T[v]));todo.append(w)
assert len(T)==255
def lift(M):
    A=M;L=(Id,Id)
    for i,b in enumerate(I):
        u=A[i]
        if u==b:continue
        if pair(u,b): seq=[u^b]
        else:
            c=next(c for c in range(256) if pair(u,c) and pair(b,c)
                   and all(not pair(c^u,z) for z in I[:i]))
            seq=[u^c,c^b]
        for v in seq:
            A=mul(trans(v),A);L=tuple(mul(l,t) for l,t in zip(L,T[v]))
    assert A==I and proj(L[0])==M
    return L

# H classes whose 3-part acts only on a symplectic plane and whose order is 3*2^k.
# Their centralizers in H are full G-centralizers, by the semisimple computation.
raw = '''
0203040810204080 4354560
01020408201080c0 69120
01021020040880c0 13824
01020804201080c0 4608
01021020080480c0 576
0102081c381080c0 576
04080102201080c0 1152
02011020080480c0 96
040a1022150280c0 384
0205041e342480c0 1152
04081022021180c0 48
040a0217321080c0 48
'''
rows=[(z,int(c)) for z,c in zip(*[iter(raw.split())]*2)]
G=3311126603366400
miss=[]
for z,c in rows:
    M=tuple(bytes.fromhex(z)); n=order(M); s=power(M,n//3)
    assert n%3==0 and (n//3)&(n//3-1)==0 and order(s)==3
    assert rank([x^y for x,y in zip(s,I)])==2
    A,B=lift(M)
    fix=[int(np.count_nonzero(batch(L,X)==X)) for L in (A,B)]
    if fix[1]==0:miss.append((z,n,c))
    print("order",n,"representative",z,"centralizer",c,"fixed cosets before/after graph automorphism",fix)
assert sum(4354560//c for z,c in rows)==2**18
print("Graph-transformed missing classes in the 3-series with fixed dimensions (14,8):",miss)
print("Subtotal:",sum(G//c for z,n,c in miss))
for z,c in [('010210204080080c',54),('020110204080080c',18),('0203102840801408',21)]:
    M=tuple(bytes.fromhex(z));A,B=lift(M)
    print("Further class and graph image:",z,order(M),c,
          [int(np.count_nonzero(batch(L,X)==X)) for L in (A,B)])
```
