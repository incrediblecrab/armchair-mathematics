```python
from itertools import product, combinations
from collections import Counter, defaultdict
from math import comb, prod
from fractions import Fraction
import numpy as np
from sympy import Matrix

def image(M,x):
    y=0
    while x:
        b=x&-x
        y^=M[b.bit_length()-1]
        x^=b
    return y
def mul(A,B):
    return tuple(image(A,x) for x in B)
def batch(M,X):
    y=np.zeros_like(X)
    for k in range(0,len(M),8):
        t=[0]
        for c in M[k:k+8]:
            t += [a^c for a in t]
        y ^= np.array(t,dtype=X.dtype)[(X>>k)&255]
    return y

I=tuple(1<<j for j in range(8))
I26=tuple(1<<j for j in range(26))
def add(a,b,k=1): return tuple(x+k*y for x,y in zip(a,b))
def sc(k,a): return tuple(k*x for x in a)
def dot(a,b): return sum(x*y for x,y in zip(a,b))
e=[tuple(int(i==j) for j in range(4)) for i in range(4)]
short=[sc(s,x) for x in e for s in (2,-2)]+list(product((1,-1),repeat=4))
roots=set(short)|{add(sc(s,e[i]),e[j],t) for i,j in combinations(range(4),2) for s,t in product((2,-2),repeat=2)}
a=[add(sc(2,e[1]),e[2],-2),add(sc(2,e[2]),e[3],-2),sc(2,e[3]),(1,-1,-1,-1)]
b=[add(sc(2,e[0]),e[1],-2),*a[:3]]
cor=[add(e[1],e[2],-1),add(e[2],e[3],-1),*a[2:]]
inv=Matrix(cor).T.inv()
coords={r:tuple(map(int,inv*Matrix(r))) for r in short}
def root(r):
    M=list(I26)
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
def gens(rr): return [root(sc(i,r)) for r in rr for i in (1,-1)]
gg,hg=gens(a),gens(b)
v0=1<<24
assert all(mul(M,M)==I26 for M in gg+hg) and all(image(M,v0)==v0 for M in hg)
X=np.array([v0],dtype=np.uint32)
while True:
    Y=np.unique(np.concatenate([X]+[batch(M,X) for M in gg]))
    if len(Y)==len(X): break
    X=Y
assert len(X)==69888
def proj(M): return tuple(x&255 for x in M[:8])
def pair(x,y): return (x&(((y&85)<<1)|((y&170)>>1))).bit_count()%2
def trans(v): return tuple(z^(v if pair(z,v) else 0) for z in I)
hs=list(map(proj,hg))
i,v=next((i,v) for i,M in enumerate(hs) for v in range(1,256) if M==trans(v))
T={v:hg[i]}
todo=[v]
for v in todo:
    for m,L in zip(hs,hg):
        w=image(m,v)
        if w not in T:
            T[w]=mul(L,mul(T[v],L)); todo.append(w)
assert len(T)==255 and all(proj(L)==trans(v) for v,L in T.items())
def lift(M):
    A=M; L=I26
    for i,b in enumerate(I):
        u=A[i]
        if u==b: continue
        if pair(u,b):
            seq=[u^b]
        else:
            c=next(c for c in range(256) if pair(u,c) and pair(b,c)
                   and all(not pair(c^u,z) for z in I[:i]))
            seq=[u^c,c^b]
        for v in seq:
            A=mul(trans(v),A); L=mul(L,T[v])
    assert A==I and proj(L)==M
    return L

def pmul(a,b): return image(tuple(a<<i for i in range(b.bit_length())),b)
def rem(a,b):
    while a.bit_length()>=b.bit_length(): a^=b<<(a.bit_length()-b.bit_length())
    return a
def eliminate(xs):
    piv={}; ker=[]
    for i,x in enumerate(xs):
        w=1<<i
        while x and x.bit_length() in piv:
            y,v=piv[x.bit_length()]; x^=y; w^=v
        if x: piv[x.bit_length()]=(x,w)
        else: ker.append(w)
    return piv,ker
pairs=list(combinations(range(8),2))
def rows(v):
    a=[0]*8
    for i,(r,s) in enumerate(pairs):
        if v>>i&1: a[r]^=1<<s; a[s]^=1<<r
    return a
def pull(v,M):
    a=rows(v); u=[image(a,m) for m in M]
    return sum(((u[r]&M[s]).bit_count()%2)<<j for j,(r,s) in enumerate(pairs))
def sympbasis(v):
    a=rows(v); V=list(I); S=[]
    while V:
        x=V.pop(0); rx=image(a,x)
        y=next((y for y in V if (rx&y).bit_count()%2),0)
        if not y: return None
        V.remove(y); ry=image(a,y)
        V=[z^(x if (ry&z).bit_count()%2 else 0)^(y if (rx&z).bit_count()%2 else 0) for z in V]
        S.extend((x,y))
    return S
ir=[]; opts=[]
for f in range(3,512,2):
    if any(not rem(f,h) for h in ir if 2*(h.bit_length()-1)<=f.bit_length()-1): continue
    ir.append(f); p=1
    for k in range(1,8//(f.bit_length()-1)+1):
        p=pmul(p,f); opts.append((f,k,p,p.bit_length()-1))
def types(start,left,bs):
    if left:
        for i in range(start,len(opts)):
            if opts[i][3]<=left: yield from types(i,left-opts[i][3],bs+[opts[i]])
    else:
        cnt=Counter((f,k) for f,k,p,d in bs)
        if all(cnt[int(bin(f)[2:][::-1],2),k]==m for (f,k),m in cnt.items()): yield bs

def classes(bs):
    A=[]; starts=[]
    for f,k,p,d in bs:
        s=len(A); starts.append(s)
        A.extend(1<<(s+i+1) if i+1<d else (p^(1<<d))<<s for i in range(d))
    B=eliminate(pull(1<<j,A)^(1<<j) for j in range(28))[1]
    if not B: return
    piv,_=eliminate(B)
    def coord(x):
        w=0
        while x:
            y,v=piv[x.bit_length()]; x^=y; w^=v
        return w
    C=1<<sum((f.bit_length()-1)*min(k,l) for f,k,p,d in bs for g,l,_,_ in bs if f==g)
    for (f,k),m in Counter((f,k) for f,k,_,_ in bs).items():
        for i in range(1,m+1):
            t=1<<(i*(f.bit_length()-1)); assert C%t==0
            C=C//t*(t-1)
    gen=set()
    for i,(f,k,p,d) in enumerate(bs):
        for j,(g,l,h,e0) in enumerate(bs):
            if f!=g: continue
            if i==j: imgs=[u for u in range(1,1<<d) if rem(u,f)]
            else: imgs=[x for x,w in eliminate(u for u in range(1,1<<d) if not rem(pmul(u,h),p))[0].values()]
            for u in imgs:
                L=list(I); w=u<<starts[i]
                for t in range(e0):
                    pos=starts[j]+t; L[pos]=(0 if i==j else L[pos])^w; w=image(A,w)
                V=tuple(coord(pull(v,L)) for v in B)
                if any(c!=1<<r for r,c in enumerate(V)): gen.add(V)
    Z=np.arange(1<<len(B),dtype=np.uint32)
    perms=[batch(M,Z) for M in gen]; labels=Z.copy()
    while True:
        old=labels.copy()
        for perm in perms: np.minimum(labels,labels[perm],out=labels)
        labels=labels[labels]
        if np.array_equal(old,labels): break
    reps,sizes=np.unique(labels,return_counts=True)
    for r,size in zip(reps,sizes):
        S=sympbasis(image(B,int(r)))
        if S is not None:
            dct={image(S,x):x for x in range(256)}; size=int(size)
            assert C%size==0
            yield mul(tuple(dct[x] for x in I),mul(A,S)),C//size

H=47377612800; G=3311126603366400
sp6=2**9*prod(2**i-1 for i in (2,4,6))
cc=[(I,H),(trans(1),H//255),((2,3,*I[2:]),3*sp6)]
for bs in types(0,8,[]):
    if len(bs)<7: cc.extend(classes(bs))
print("H classes:",len(cc),"size sum:",sum(H//c for M,c in cc),"expected:",H,flush=True)
assert all(H%c==0 for M,c in cc) and sum(H//c for M,c in cc)==H
hist=Counter()
records=[]
for M,c in cc:
    L=lift(M); f=int(np.count_nonzero(batch(L,X)==X))
    assert f>0
    hist[f]+=H//c
    records.append((bytes(M).hex(),c,f))
d=1-sum(Fraction(n,H*f) for f,n in hist.items())
D=d*G
print("fixed cosets -> number of H elements:",sorted(hist.items()))
print("delta =",d,"D =",D,"325D - 89|G| =",325*D-89*G)
print("H class records (representative columns, centralizer, fixed cosets):",records)
```
