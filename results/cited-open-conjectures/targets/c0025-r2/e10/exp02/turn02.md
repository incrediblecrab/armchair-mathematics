```python
from pathlib import Path
src = r'''
import itertools, random, time
from fractions import Fraction
import numpy as np
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form

I = np.eye(24, dtype=np.int16)
E = 8*I
# Extended binary Golay code: cyclic [23,12,7] generator, then parity.
poly = sum(1 << i for i in [0,1,5,6,7,9,11])
rows = [(poly << i) | (((poly << i).bit_count() % 2) << 23) for i in range(12)]
code = [0]
for r in rows:
    code += [x ^ r for x in code]
octads = [x for x in code if x.bit_count() == 8]
assert len(octads) == 759
def bits(x):
    return [i for i in range(24) if x >> i & 1]
def vec(x):
    return np.array([x >> i & 1 for i in range(24)], dtype=np.int16)
cw = np.array([vec(x) for x in code])
odd = np.ones(24,dtype=np.int16)
odd[0] = -3
seeds = np.vstack((4*(I[:-1]-I[-1]), E[-1], 2*np.array([vec(x) for x in rows]), odd))
b = hermite_normal_form(Matrix(seeds.T).applyfunc(int)).T
B = np.array(b.tolist(), dtype=np.int32)
J = np.array((8*b.inv()).tolist(), dtype=np.int32)
assert np.array_equal(B@J, E)
def on_lattice(a):
    s = B@a@J
    assert not np.any(s % 64) and np.array_equal(a@a.T,8*E)
    return s//64

# A sextet consists of the starting tetrad and its five octad complements.
tetrad = 15
sextet = [tetrad]+[o^tetrad for o in octads if o&tetrad == tetrad]
assert len(sextet)==6 and sum(sextet)==2**24-1
T = E.copy()
for col in sextet:
    c = bits(col)
    T[np.ix_(c,c)] -= 4
T[bits(tetrad)] *= -1
on_lattice(T)
P = E[list(range(1,23))+[0,23]]
on_lattice(P)
invperm = [23 if x==0 else (-pow(x,-1,23))%23 for x in range(23)]+[0]
U = E[invperm]
on_lattice(U)
for r in rows:
    on_lattice(E*(1-2*vec(r)))
perms = [np.arange(24)]
for i in range(22):
    perms.append(perms[-1][list(range(1,23))+[0,23]])

# All shortest vectors in integral coordinates (actual norm is x.x/8).
X = np.zeros((196560,24), dtype=np.int16)
n = 0
for i,j in itertools.combinations(range(24),2):
    for e,f in itertools.product([-4,4],repeat=2):
        X[n,i],X[n,j]=e,f
        n+=1
even_signs = np.array([[2*(-1)**(x>>j&1) for j in range(8)]
                       for x in range(256) if not x.bit_count()%2],dtype=np.int16)
for o in octads:
    X[n:n+128,bits(o)] = even_signs
    n+=128
signs=1-2*cw
for i in range(24):
    X[n:n+4096]=signs
    X[n:n+4096,i]*=-3
    n+=4096
assert n==len(X)
Y=X[X[np.arange(n),np.argmax(X!=0,axis=1)]>0]
assert len(Y)==98280
coords = (Y@J)
assert not np.any(coords%8)
weights = 1<<np.arange(24,dtype=np.int32)
short = set(map(int,((coords//8)&1)@weights))
assert len(short)==98280
del coords

def element(seed):
    rng=random.Random(seed)
    a=E.copy()
    for _ in range(16):
        a=a[:,perms[rng.randrange(23)]]
        if rng.randrange(2): a=a[:,invperm]
        a=a*signs[rng.randrange(4096)]
        a=(a@T)//8
    return a

def powers(a):
    p=[E]
    for k in range(1,201):
        p.append((p[-1]@a)//8)
        if np.array_equal(p[-1],E):
            break
    else: raise ArithmeticError("lift did not close")
    return p[:-1]

def key(p):
    traces=tuple(int(np.trace(p[k%len(p)]))//8 for k in range(1,25))
    neg=tuple((-z if i%2==0 else z) for i,z in enumerate(traces))
    return max(traces,neg), traces==neg
def fixed(a):
    m=(on_lattice(a)-I)%2
    piv={}
    null=[]
    for i,r in enumerate(m@weights):
        s,t=int(r),1<<i
        while s and s.bit_length() in piv:
            v,w=piv[s.bit_length()]
            s,t=s^v,t^w
        if s: piv[s.bit_length()]=(s,t)
        else: null.append(t)
    if len(null)>16:
        # Count fixed short pairs directly, avoiding a large binary subspace.
        z=Y@a
        f4=int(np.sum(np.all(z==8*Y,axis=1) | np.all(z==-8*Y,axis=1)))
    else:
        space=[0]
        for v in null: space += [x^v for x in space]
        f4=sum(x in short for x in space)
    # A binary fixed subspace contains a nonsingular vector iff Q is nonzero
    # on a basis vector or its polar form is nonzero on a basis pair.
    lifts=np.array([vec(v)@B for v in null],dtype=np.int64).reshape(-1,24)
    gram=lifts@lifts.T
    assert not np.any(gram%8) and not np.any(gram.diagonal()%16)
    hit6=bool(np.any((gram.diagonal()//16)%2) or np.any((gram//8)%2))
    return f4,hit6,len(null)

def extend(piv,v):
    v=v.astype(np.int64)%101
    for j in range(24):
        if not v[j]: continue
        if j not in piv:
            piv[j]=(v*pow(int(v[j]),-1,101))%101
            return True
        v=(v-v[j]*piv[j])%101
    return False

def c_bound(p,symmetric,seed):
    # Bound the lift centralizer by an orbit-stabilizer chain on short vectors.
    # Images preserve autocorrelations. Once v is fixed, its whole orbit
    # is fixed pointwise and gives inner-product constraints at later steps.
    rng=random.Random(seed)
    piv={}
    prior=[]
    product=1
    while len(piv)<24:
        while True:
            v=X[rng.randrange(len(X))]
            if extend(piv,v): break
        w=X
        for u in prior:
            w=w[(w@u)==(v@u)]
            if len(w)==1: break
        new=[v]
        for k,g in enumerate(p[1:],1):
            u=(v@g)//8
            if len(w)>1 and k<=len(p)//2:
                target=int(v@u)*8
                score=np.einsum('ij,ij->i',w@g,w,dtype=np.int32)
                w=w[score==target]
            if extend(piv,u): new.append(u)
        assert len(w)>0
        product*=len(w)
        prior.extend(new)
    assert product%2==0
    # If g and -g are conjugate then all odd power traces vanish.
    return product if symmetric else product//2

def scan(limit=110, seconds=185):
    start=time.monotonic()
    seen={}
    totals=[Fraction(),Fraction()]
    for seed in range(limit):
        if time.monotonic()-start>seconds: break
        a=element(seed)
        p=powers(a)
        sig,sym=key(p)
        if sig in seen: continue
        seen[sig]=seed
        f4,h6,dim=fixed(a)
        if f4 and h6: continue
        c=c_bound(p,sym,seed)
        order=next((i for i in range(1,len(p)) if np.array_equal(p[i],-E)),len(p))
        assert c>=order
        for i,miss in enumerate([f4==0,not h6]):
            if miss: totals[i]+=Fraction(1,c)
        print("seed",seed,"ord",order,"fix4",f4,"hit6",int(h6),"dim",dim,
              "centralizer_upper",c,flush=True)
    print("distinct trace keys",len(seen),"seconds",round(time.monotonic()-start,1))
    print("separate certified lower bounds",*(str(q) for q in totals))
    print("above 89/325?",*[325*q>89 for q in totals])
'''
path = Path("co1_shell_experiment_24.py")
if path.exists():
    assert path.read_text() == src
else:
    with path.open("x") as f:
        f.write(src)
import co1_shell_experiment_24 as experiment
experiment.scan()
```
