```python
from fractions import Fraction as F
from collections import Counter, defaultdict
from itertools import combinations
from functools import reduce
from operator import xor
import random
import numpy as np
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form

N = 4157776806543360000
ALL = 2**24-1
I = tuple(range(24))
def perm(*cycles):
    p = list(I)
    for c in cycles:
        for i,j in zip(c,c[1:]+c[:1]):
            p[i-1] = j-1
    return tuple(p)
def mul(p,q): return tuple(p[i] for i in q)
def shape(p):
    seen = set(); lens = []
    for i in I:
        if i not in seen:
            j=i; k=0
            while j not in seen:
                seen.add(j); j=p[j]; k+=1
            lens.append(k)
    return tuple(sorted(lens))
def pmask(x,p):
    y=0
    while x:
        b=x&-x; y |= 1<<p[b.bit_length()-1]; x-=b
    return y
def bits(x): return np.array([(x>>i)&1 for i in I], dtype=np.int64)
def canon(x): return min(x,x^ALL)

a=perm(tuple(range(1,24)))
b=perm((3,17,10,7,9),(4,13,14,19,5),(8,18,11,12,23),(15,20,22,21,16))
c=perm((1,24),(2,23),(3,12),(4,16),(5,18),(6,10),(7,20),(8,14),(9,21),(11,17),(13,22),(15,19))
gens=(a,b,c)
for exps in [(0,1,5,6,7,9,11),(0,2,4,5,6,10,11)]:
    poly=sum(1<<j for j in exps)
    cb=[(poly<<j) | (1<<23) for j in range(12)]
    code=[0]
    for v in cb: code += [x^v for x in code]
    cs=set(code)
    if all(pmask(x,p) in cs for x in cb for p in gens): break
else: raise ValueError("M24 generators do not preserve either cyclic Golay code")
assert Counter(x.bit_count() for x in code)=={0:1,8:759,12:2576,16:759,24:1}
signs=sorted({canon(x) for x in code})
assert len(signs)==2048

# ATLAS M24 cycle index, combining power-conjugate classes. Each
# entry gives cycle lengths, centralizer order, and number of classes.
spec=[
([1]*24,244823040,1),([1]*8+[2]*8,21504,1),([2]*12,7680,1),
([1]*6+[3]*6,1080,1),([3]*8,504,1),([2]*4+[4]*4,384,1),
([1]*4+[2]*2+[4]*4,128,1),([4]*6,96,1),([1]*4+[5]*4,60,1),
([1]*2+[2]*2+[3]*2+[6]*2,24,1),([6]*4,24,1),([1]*3+[7]*3,42,2),
([1]*2+[2,4,8,8],16,1),([2,2,10,10],20,1),([1,1,11,11],11,1),
([2,4,6,12],12,1),([12,12],12,1),([1,2,7,14],14,2),
([1,3,5,15],15,2),([3,21],21,2),([1,23],23,2)]
assert sum(F(m,z) for _,z,m in spec)==1
weights={tuple(sorted(s)):F(m,z) for s,z,m in spec}
reps={shape(I):I}; rng=random.Random(1937); p=I
for it in range(100000):
    p=mul(p,rng.choice(gens))
    if it%4: continue
    q=p
    while q!=I:
        sh=shape(q)
        assert sh in weights,sh
        reps.setdefault(sh,q); q=mul(p,q)
    if len(reps)==len(weights): break
assert set(reps)==set(weights),set(weights)-set(reps)

# Columns of B form an integral basis for the Leech lattice in
# sqrt(8)-scaled coordinates: 4D24, the doubled code, and (-3,1^23).
u=np.ones(24,dtype=np.int64); u[0]=-3
dd=4*np.eye(24,dtype=np.int64); dd[-1,:-1]=-4; dd[-1,-1]=8
cols=np.column_stack([dd]+[2*bits(x) for x in cb]+[u])
BM=hermite_normal_form(Matrix(cols))
assert abs(BM.det())==2**36
B=np.array(BM,dtype=np.int64); J=np.array(8*BM.inv(),dtype=np.int64)
assert np.array_equal(J@B,8*np.eye(24,dtype=np.int64))
Gram=B.T@B//8
assert np.array_equal(8*Gram,B.T@B) and not any(Gram.diagonal()%2)
pol=[sum(1<<j for j in I if Gram[i,j]%2) for i in I]
diag=sum(1<<i for i in I if (Gram[i,i]//2)%2)
def polar(x):
    v=0
    while x:
        t=x&-x; v^=pol[t.bit_length()-1]; x-=t
    return v
def quad(x):
    v=(x&diag).bit_count()
    while x:
        t=x&-x; x-=t; v+=(x&pol[t.bit_length()-1]).bit_count()
    return v%2
def fixed_stats(A):
    piv={}; ker=[]
    for j in I:
        v=(1<<j)^sum(1<<i for i in I if A[i,j]&1); t=1<<j
        while v and v.bit_length() in piv:
            w,s=piv[v.bit_length()]; v^=w; t^=s
        if v: piv[v.bit_length()]=(v,t)
        else: ker.append(t)
    d=len(ker); gs=1
    while ker:
        x=ker.pop(); px=polar(x)
        k=next((k for k,y in enumerate(ker) if (px&y).bit_count()%2),None)
        if k is None:
            gs*=0 if quad(x) else 2
        else:
            y=ker.pop(k); py=polar(y)
            gs*= -2 if quad(x) and quad(y) else 2
            ker=[t^(x if (py&t).bit_count()%2 else 0)
                   ^(y if (px&t).bit_count()%2 else 0) for t in ker]
    return d,((1<<d)-gs)//2

# One vector per antipodal pair of norm 4. A residue of type 2 is
# fixed precisely when its pair is fixed; type 3 means Q=1.
V=np.zeros((98280,24),dtype=np.int8); k=0
for i,j in combinations(I,2):
    for e in (-4,4):
        V[k,i]=4; V[k,j]=e; k+=1
for x in code:
    if x.bit_count()!=8: continue
    ids=[i for i in I if (x>>i)&1]
    for t in range(0,256,2):
        if t.bit_count()%2==0:
            V[k,ids]=[(-2 if (t>>j)&1 else 2) for j in range(8)]; k+=1
for s in signs:
    e=1-2*bits(s)
    V[k:k+24]=e
    for j in I: V[k+j,j]=-3*e[j]
    k+=24
assert k==98280 and np.all((V.astype(np.int16)**2).sum(axis=1)==32)
W=abs(V)
mass=defaultdict(F)
for sh,p in reps.items():
    img={canon(x^pmask(x,p)) for x in signs}
    todo=set(signs); packets=[]
    while todo:
        t=min(todo)
        packet={canon(x^t) for x in img}
        assert packet<=todo
        todo-=packet; packets.append((t,len(packet)))
    if p==I:
        freq=Counter(min(x.bit_count(),24-x.bit_count()) for x in signs)
        packets=[(next(x for x in signs if min(x.bit_count(),24-x.bit_count())==w),n)
                 for w,n in freq.items()]
    inv=np.argsort(p)
    subset=V[np.all(W==W[:,inv],axis=1)]
    moved=np.ascontiguousarray(subset[:,inv])
    for t,n in packets:
        e=1-2*bits(t)
        A=(J[:,list(p)]*e)@B
        assert not np.any(A%8)
        d,f3=fixed_stats(A//8)
        v=moved*e[inv].astype(np.int8)
        f2=int(np.sum(np.all(v==subset,axis=1))+np.sum(np.all(v==-subset,axis=1)))
        f4=(1<<d)-1-f2-f3
        assert f4>0,(sh,t,d,f2,f3)
        mass[f2,f3,f4]+=weights[sh]*F(n,2048*f4)
assert (98280,8386560,8292375) in mass
assert sum(m*f[2] for f,m in mass.items())==1
assert all((N*m).denominator==1 for m in mass.values())
D4=N*(1-sum(mass.values()))
print("2^11:M24 exact D, delta, margin:",D4,D4/N,325*D4-89*N)
for i,h in enumerate(("Co2","Co3")):
    # First bound counts disjoint derangements: ones fixing a frame,
    # and 13-singular ones (which cannot fix any of the three types).
    direct=sum(m for f,m in mass.items() if not f[i])+F(1,13)
    # Second bound: delta=E[(fix-1)_+], retaining only elements
    # for which the monomial stabilizer determines the population.
    excess=sum(m*max(0,f[i]-1) for f,m in mass.items())
    print(h,"exact lower bounds",direct,excess,
          "certified integer margin >=",325*N*max(direct,excess)-89*N)
print("Frame-fixing mass",sum(mass.values()),"distinct fixed-count triples",len(mass))
```
