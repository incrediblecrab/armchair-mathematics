```python
from collections import defaultdict, Counter
from itertools import combinations
from fractions import Fraction as Q
from math import lcm
import random
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

rng=random.Random(314159)
n=6; N=64; FULL=(1<<64)-1
L=[6-2*x.bit_count() for x in range(N)]
def walsh(f):
    v=[1-2*(f>>x&1) for x in range(N)]
    for i in range(6):
        for x in range(N):
            if not x>>i&1:
                a,b=v[x],v[x^(1<<i)]
                v[x],v[x^(1<<i)]=a+b,a-b
    return v
def translate(f,s):
    return sum(((f>>(x^s))&1)<<x for x in range(N))
def align(f):
    v=walsh(f)
    return translate(f,sum((v[1<<i]<0)<<i for i in range(6)))

# Odd cubics: f(0,x)=parity(x)*b(x) for x on five bits. The only
# forbidden Walsh coefficients of f(0,.) are levels 4,5, so b must
# be balanced and correlation immune of order one. Each 4-bit slice
# of its negative set has size eight; the remaining four imbalances cancel.
G=defaultdict(list)
for h in combinations(range(16),8):
    k=tuple(2*sum(x>>i&1 for x in h)-8 for i in range(4))
    G[k].append(sum(1<<x for x in h))
keys=list(G)
wt=[len(G[k])*len(G[tuple(-x for x in k)]) for k in keys]
print("odd cubic raw count",sum(wt))
par=sum((x.bit_count()%2)<<x for x in range(32))
def odd(a):
    return a | (sum((1-(a>>x&1))<<(31-x) for x in range(32))<<32)
def generate():
    for k in rng.choices(keys,weights=wt,k=2400):
        a=rng.choice(G[k]); b=rng.choice(G[tuple(-x for x in k)])
        yield align(odd(par ^ (a|(b<<16))))

# Include the 6-variable, degree-three, sensitivity-six design explicitly.
ts=list(combinations(range(6),3))
def design(C):
    if len(C)==10:
        return all(sum(i in t and j in t for t in C)==2 for i,j in combinations(range(6),2))
    return False
C=next(c for c in combinations(ts,10) if design(c))
T=[sum(1<<i for i in t) for t in C]
def kush(x):
    k=x.bit_count()
    return k-k*(k-1)//2+sum(x&t==t for t in T)
assert all(kush(x) in (0,1) for x in range(64))
F0=align(sum(kush(x)<<x for x in range(64)))

# All affine cells; store integer cost |B| * (mean of L on B)^2.
cs=[]; spaces={(0,)}
while spaces:
    nxt=set()
    for H in spaces:
        seen=set()
        for a in range(N):
            if a in seen: continue
            B=tuple(sorted(x^a for x in H)); seen.update(B)
            if a: nxt.add(tuple(sorted(H+B)))
            s=sum(L[x] for x in B)
            assert s%len(B)==0
            cs.append((sum(1<<x for x in B), B, s*s//len(B)))
    spaces=nxt

def opt(f):
    # Antipodal symmetry duplicates the other color with the same cost.
    assert all(((f>>x)^(f>>(63-x)))&1 for x in range(64)) and f.bit_count()==32
    I=[x for x in range(N) if f>>x&1]; idx={x:i for i,x in enumerate(I)}
    col=[(B,c) for m,B,c in cs if m&f==m]
    rows=[idx[x] for B,c in col for x in B]
    lens=[len(B) for B,c in col]
    A=csc_matrix((np.ones(len(rows)),rows,np.cumsum([0]+lens)),shape=(32,len(col)))
    c=[c for B,c in col]
    r=linprog(c,A_eq=A,b_eq=np.ones(32),bounds=(0,None),method="highs")
    assert r.success
    y=[Q(float(z)).limit_denominator(10000) for z in r.eqlin.marginals]
    u=[(j,Q(float(z)).limit_denominator(10000)) for j,z in enumerate(r.x) if z>1e-8]
    d=lcm(*(q.denominator for q in y))
    Y={x:int(q*d) for x,q in zip(I,y)}
    assert all(sum(Y[x] for x in B)<=d*c0 for B,c0 in col)
    mass=[Q(0)]*64; v=Q(0)
    for j,q in u:
        assert q>=0
        B,c0=col[j]; v+=q*c0
        for x in B: mass[x]+=q
    assert all(mass[x]==1 for x in I) and v==sum(y)
    return v/32, (I,Y,d), [(col[j][0],q) for j,q in u]

def layerProfile(f):
    return tuple(sum((f>>x&1) for x in range(64) if x.bit_count()==k) for k in range(7))
def signature(f):
    v=walsh(f)
    assert all(a==0 for s,a in enumerate(v) if s.bit_count() not in (1,3))
    return (tuple(sorted(v[1<<i] for i in range(6))),layerProfile(f),
            tuple(sorted(abs(a) for s,a in enumerate(v) if s.bit_count()==3)))
sample=defaultdict(list)
for f in [F0,*generate()]:
    k=signature(f)
    if len(sample[k])<5 and f not in sample[k]: sample[k].append(f)
stats=Counter(); worst=(Q(-1),None); bad=[]
print("cells",len(cs),"signatures",len(sample),"sample size",sum(map(len,sample.values())))
for fs in sample.values():
    for f in fs:
        v,cert,primal=opt(f); stats[v]+=1
        if f==F0: print("design",hex(f),signature(f)[0:2],"optimum",v)
        if v>worst[0]: worst=(v,hex(f))
        if v>3 and len(bad)<3: bad.append((v,hex(f),cert,primal))
print("optimum census of sample",sorted(stats.items()),"worst",worst)
print("sharp-cost counterexamples",bad)
```
