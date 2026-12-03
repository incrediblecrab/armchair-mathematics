```python
from pathlib import Path
from fractions import Fraction
import itertools, random, time
import numpy as np
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form

start = time.monotonic()
G = 4157776806543360000
I = np.eye(24, dtype=np.int16)
E = 8*I
poly = sum(1 << i for i in [0,1,5,6,7,9,11])
rows = [(poly << i) | (1 << 23) for i in range(12)]
code = [0]
for r in rows:
    code += [x ^ r for x in code]
octads = [x for x in code if x.bit_count() == 8]
def bits(x):
    return [i for i in range(24) if x >> i & 1]
def vec(x):
    return np.array([x >> i & 1 for i in range(24)], dtype=np.int16)
cw = np.array([vec(x) for x in code])
signs = 1-2*cw
odd = np.ones(24,dtype=np.int16)
odd[0] = -3
seeds = np.vstack((4*(I[:-1]-I[-1]), E[-1], 2*np.array([vec(x) for x in rows]), odd))
b = hermite_normal_form(Matrix(seeds.T)).T
B = np.array(b.tolist(), dtype=np.int32)
J = np.array((8*b.inv()).tolist(), dtype=np.int32)
assert np.array_equal(B@J,E) and abs(b.det()) == 8**12
def lattice_action(a):
    s = B@a@J
    assert not np.any(s%64) and np.array_equal(a@a.T,8*E)
    return s//64

sextet = [15]+[o^15 for o in octads if o&15 == 15]
assert len(sextet)==6 and sum(sextet)==2**24-1
T = E.copy()
for col in sextet:
    c = bits(col)
    T[np.ix_(c,c)] -= 4
T[bits(15)] *= -1
cycle = list(range(1,23))+[0,23]
invperm = [23 if x==0 else (-pow(x,-1,23))%23 for x in range(23)]+[0]
for a in [T,E[cycle],E[invperm]]+[E*(1-2*vec(r)) for r in rows]:
    lattice_action(a)
perms = [np.arange(24)]
for i in range(22):
    perms.append(perms[-1][cycle])

X = np.zeros((196560,24), dtype=np.int16)
n = 0
for i,j in itertools.combinations(range(24),2):
    for e,f in itertools.product([-4,4],repeat=2):
        X[n,i],X[n,j]=e,f
        n+=1
sg = np.array([[2*(-1)**(x>>j&1) for j in range(8)]
               for x in range(256) if not x.bit_count()%2],dtype=np.int16)
for o in octads:
    X[n:n+128,bits(o)]=sg
    n+=128
for i in range(24):
    X[n:n+4096]=signs
    X[n:n+4096,i]*=-3
    n+=4096
assert n==len(X)
Y=X[X[np.arange(n),np.argmax(X!=0,axis=1)]>0].copy()
assert len(Y)==98280
del X
weights = 1<<np.arange(24,dtype=np.int32)
coords = Y@J
assert not np.any(coords%8)
short = set(map(int,((coords//8)&1)@weights))
assert len(short)==98280
del coords

def element(seed):
    rng=random.Random(seed)
    a=E.copy()
    for _ in range(16):
        a=a[:,perms[rng.randrange(23)]]
        if rng.randrange(2): a=a[:,invperm]
        a=(a*signs[rng.randrange(4096)]@T)//8
    return a

def powers(a):
    p=[E]
    for _ in range(200):
        u=(p[-1]@a)//8
        if np.array_equal(u,E): return p
        p.append(u)
    raise ArithmeticError("lift did not close")

def key(p):
    t=tuple(int(np.trace(p[k%len(p)]))//8 for k in range(1,25))
    u=tuple(-z if i%2==0 else z for i,z in enumerate(t))
    return max(t,u),t==u

def fixed(a):
    piv={}
    null=[]
    for i,r in enumerate(((lattice_action(a)-I)%2)@weights):
        s,t=int(r),1<<i
        while s and s.bit_length() in piv:
            v,w=piv[s.bit_length()]
            s,t=s^v,t^w
        if s: piv[s.bit_length()]=(s,t)
        else: null.append(t)
    if len(null)>16:
        z=Y@a
        f4=int(np.sum(np.all(z==8*Y,axis=1) | np.all(z==-8*Y,axis=1)))
    else:
        space=[0]
        for v in null: space += [x^v for x in space]
        f4=sum(x in short for x in space)
    lifts=np.array([vec(v)@B for v in null],dtype=np.int64).reshape(-1,24)
    gram=lifts@lifts.T
    assert not np.any(gram%8) and not np.any(gram.diagonal()%16)
    h6=bool(np.any((gram.diagonal()//16)%2) or np.any((gram//8)%2))
    return f4,h6,len(null)

def extend(piv,v):
    v=v.astype(np.int64)%101
    for j in range(24):
        if not v[j]: continue
        if j not in piv:
            piv[j]=(v*pow(int(v[j]),-1,101))%101
            return True
        v=(v-v[j]*piv[j])%101
    return False

# An exact upper bound on the centralizer: choose short vectors one by
# one. Possible images must have identical autocorrelations, and identical
# inner products with all vectors already fixed by the current stabilizer.
# Independent rows modulo 101 are also independent over the rationals.
def refine(labels, dots):
    lo,hi=int(dots.min()),int(dots.max())
    packed=labels*(hi-lo+1)+(dots-lo)
    return np.unique(packed,return_inverse=True)[1].reshape(-1).astype(np.int32)

def c_bound(p,symmetric):
    labels=np.zeros(len(Y),dtype=np.int32)
    for k in range(1,min(12,len(p)//2)+1):
        z=Y@p[k]
        d=np.einsum('ij,ij->i',z,Y,dtype=np.int32)
        assert not np.any(d%64)
        labels=refine(labels,d//64)
    labels=np.tile(labels,2)
    piv={}
    product=1
    while len(piv)<24:
        free=[j for j in range(24) if j not in piv]
        ann=np.zeros((24,len(free)),dtype=np.int16)
        ann[free,:]=np.eye(len(free),dtype=np.int16)
        for j in sorted(piv,reverse=True):
            ann[j]=(-piv[j]@ann)%101
        outside=np.any((Y@ann)%101!=0,axis=1)
        assert np.any(outside)
        counts=np.bincount(labels)[labels[:len(Y)]]
        i=int(np.argmin(np.where(outside,counts,2*len(Y)+1)))
        product*=int(counts[i])
        new=[]
        for g in p:
            v=(Y[i]@g)//8
            if extend(piv,v): new.append(v)
        assert new
        if len(piv)==24: break
        for v in new:
            d=(Y@v)//8
            labels=refine(labels,np.r_[d,-d].astype(np.int32))
    assert product%2==0
    return product if symmetric else product//2

seen=set()
totals=[Fraction(),Fraction()]
print("lattice, generators and shortest shell verified",flush=True)
for seed in range(2000):
    if time.monotonic()-start>242: break
    a=element(seed)
    p=powers(a)
    sig,sym=key(p)
    f4,h6,dim=fixed(a)
    invariant=(sig,f4,h6,dim)
    if invariant in seen: continue
    seen.add(invariant)
    if f4 and h6: continue
    c=c_bound(p,sym)
    order=next((k for k in range(1,len(p)) if np.array_equal(p[k],-E)),len(p))
    assert c>=order
    for i,miss in enumerate((f4==0,not h6)):
        if miss: totals[i]+=Fraction(1,c)
    print("seed/order/fix4/hit6/dim/centralizer-upper:",seed,order,f4,int(h6),dim,c,
          "lower bounds so far:",*(round(float(x),6) for x in totals),flush=True)
print("distinct invariants",len(seen),"seeds tested",seed+1,flush=True)
for norm,q in zip((4,6),totals):
    print("norm",norm,"certified delta >=",q,"difference from target",q-Fraction(89,325))
```
