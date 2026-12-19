```python
from itertools import product, combinations, permutations
from collections import Counter
from fractions import Fraction
from math import comb
from sympy import Matrix

def add(x,y,t=1): return tuple(a+t*b for a,b in zip(x,y))
def sc(k,x): return tuple(k*a for a in x)
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def image(M,x):
    y=0
    while x:
        b=x&-x; y^=M[b.bit_length()-1]; x^=b
    return y
def mul(A,B): return tuple(image(A,x) for x in B)
def power(A,k):
    R=tuple(1<<j for j in range(len(A)))
    while k:
        if k&1:R=mul(R,A)
        A=mul(A,A); k//=2
    return R
def xor(A,B): return tuple(x^y for x,y in zip(A,B))
def rank(cols):
    piv={}
    for x in cols:
        while x and x.bit_length() in piv:x^=piv[x.bit_length()]
        if x:piv[x.bit_length()]=x
    return len(piv)

e=[tuple(int(i==j) for j in range(4)) for i in range(4)]
short=[sc(s,x) for x in e for s in (2,-2)]+list(product((1,-1),repeat=4))
roots=set(short)|{add(sc(s,e[i]),e[j],t) for i,j in combinations(range(4),2) for s,t in product((2,-2),repeat=2)}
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
hg=[rt(sc(s,r)) for r in b for s in (1,-1)]
def proj(M):return tuple(x&255 for x in M[:8])
def pair(x,y):return (x&(((y&85)<<1)|((y&170)>>1))).bit_count()%2
def trans(v):return tuple(z^(v if pair(z,v) else 0) for z in I)
hs=list(map(proj,hg))
i,v=next((i,v) for i,M in enumerate(hs) for v in range(1,256) if M==trans(v))
T={v:hg[i]};todo=[v]
for v in todo:
    for m,L in zip(hs,hg):
        w=image(m,v)
        if w not in T:T[w]=mul(L,mul(T[v],L));todo.append(w)
def lift(M):
    A=M;L=Id
    for i,b in enumerate(I):
        u=A[i]
        if u==b:continue
        if pair(u,b):seq=[u^b]
        else:
            c=next(c for c in range(256) if pair(u,c) and pair(b,c)
                   and all(not pair(c^u,z) for z in I[:i]))
            seq=[u^c,c^b]
        for v in seq:A=mul(trans(v),A);L=mul(L,T[v])
    assert A==I and proj(L)==M
    return L

S=lift((2,3,8,12,32,48,64,128))
S0=Id
for r in short[:6:2]:S0=mul(S0,mul(rt(r),rt(sc(-1,r))))
assert S0==S
def signature(s,u):
    assert mul(s,u)==mul(u,s) and power(s,3)==power(u,4)==Id
    P=xor(Id,xor(s,power(s,2)))
    N=xor(u,Id)
    return tuple((rank(power(N,j)),rank(mul(power(N,j),P))) for j in (1,2,3))

# Distinguish the two absent classes having a present class of the same
# order and centralizer in the semisimple series (3; fixed dimensions 8,8).
for c,txt in [
(96,"fcfcc3 100c3c1 13003d0 10ccce0 130f0c8 ffcccc 10000c0 2bdd6ff 13030c0 310dc49 333300 1eddedf c0c000 bc7ceb 1ccccc0 3b8888a 3000 130d3d9 10033c0 2f0d299 100c0c0 2038381 100ccc0 30f4464 c33fc0 2303089"),
(864,"1a8a883 8281 1aa888c 80284 1aaa0b0 200290 80 26bbdff aaaa80 2fffd95 222200 9bb99f a0a00 a7adb7 20280 3ab0116 aa00 aa7dbd 2280 3a0b119 a80 3888d25 280 3800380 1822a80 2aaaa15")]:
    U=tuple(int(x,16) for x in txt.split())
    print("ABSENT c =",c,"(ranks on V, on V^s) for powers 1,2,3 of u-I:",signature(S,U))

for f,repstring in [
(4, "02011028140880c0 0201080c40802030 020110284080081c 0201102840801408 0408020140a05020 02070e0440a05020 0408020140802030 02070e0440802030 0408102040800201 040a10204047c240"),
(12,"01021028140880c0 0102080c40802030 010210284080081c")]:
    for z in repstring.split():
        M=tuple(bytes.fromhex(z))
        if power(M,12)!=I or power(M,6)==I or power(M,4)==I:continue
        if rank(xor(power(M,4),I))!=6:continue
        L=lift(M)
        print("PRESENT c =",96 if f==4 else 864,z,signature(power(L,4),power(L,9)))

# In either 7-series the six vanishing roots give A2 and the centralizer
# has order 1176 = 7*|SL3(2)|, not the unitary order. Check the three
# unipotent class sizes of SL3(2) directly.
J=(1,2,4)
sl3=[M for M in permutations(range(1,8),3) if rank(M)==3]
def inv(M):
    d={image(M,x):x for x in range(8)}
    return tuple(d[y] for y in J)
seen=set();labels=[]
for M in sl3:
    if M in seen or power(M,4)!=J:continue
    cl={mul(t,mul(M,inv(t))) for t in sl3};seen.update(cl)
    n=next(n for n in (1,2,4) if power(M,n)==J)
    labels.append((7*n,7*168//len(cl)))
print("Both 7-series (order, G-centralizer):",sorted(labels))
assert sorted(labels)==[(7,1176),(14,56),(28,28)]

G=3311126603366400
rows=[
("unipotent",4,[7077888,5505024,196608,65536,12288]),
("unipotent",8,[1024]*3+[1536]*2+[2048]*2),
("unipotent",16,[64]*4),
("3 (14,8)",12,[384,1152]),
("3 (14,8)",24,[48]*2),
("3 (8,8)",12,[48]*3+[96,864]),
("7 (2,8)",7,[1176]),("7 (2,8)",14,[56]),("7 (2,8)",28,[28]),
("7 (8,2)",28,[28]),
("9 (2,4)",9,[54]),("9 (2,4)",18,[18]),
("13",13,[13]),("21 missing toral class",21,[21])]
D=0;counts=Counter()
for ser,n,cs in rows:
    assert all(G%c==0 for c in cs)
    subtotal=sum(G//c for c in cs)
    D+=subtotal;counts[n]+=len(cs)
    print(ser,"order",n,"centralizers",cs,"size sum",subtotal)
print("Absent classes by order:",sorted(counts.items()),"total",sum(counts.values()))
print("D =",D,"delta =",Fraction(D,G),"325D - 89|G| =",325*D-89*G)
assert D==1575353238220800
```
