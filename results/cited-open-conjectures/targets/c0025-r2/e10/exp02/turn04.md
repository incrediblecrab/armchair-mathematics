```python
import itertools, random, time
from fractions import Fraction
import numpy as np
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form

# Count actual projective centralizers of selected common derangement
# witnesses, rather than estimating them from orbit-size upper bounds.
start = time.monotonic()
G = 4157776806543360000
I = np.eye(24, dtype=np.int16)
E = 8*I
poly = sum(1 << i for i in [0,1,5,6,7,9,11])
rows = [(poly << i) | (1 << 23) for i in range(12)]
code = [0]
for r in rows:
    code += [x ^ r for x in code]
def vec(x):
    return np.array([x >> i & 1 for i in range(24)], dtype=np.int16)
def bits(x):
    return [i for i in range(24) if x >> i & 1]
signs = 1-2*np.array([vec(x) for x in code])
octads = [x for x in code if x.bit_count()==8]
odd = np.ones(24,dtype=np.int16)
odd[0] = -3
b = hermite_normal_form(Matrix(np.vstack(
    (4*(I[:-1]-I[-1]),E[-1],2*np.array([vec(x) for x in rows]),odd)).T)).T
B = np.array(b.tolist(),dtype=np.int32)
J = np.array((8*b.inv()).tolist(),dtype=np.int32)
assert np.array_equal(B@J,E) and abs(b.det())==8**12
def preserves(a):
    return np.array_equal(a@a.T,8*E) and not np.any((B@a@J)%64)

T = E.copy()
for col in [15]+[o^15 for o in octads if o&15==15]:
    c = bits(col)
    T[np.ix_(c,c)] -= 4
T[bits(15)] *= -1
cycle = list(range(1,23))+[0,23]
inv = [23 if x==0 else (-pow(x,-1,23))%23 for x in range(23)]+[0]
perms = [np.arange(24)]
for i in range(22):
    perms.append(perms[-1][cycle])
assert all(preserves(a) for a in [T,E[cycle],E[inv]]+[E*(1-2*vec(r)) for r in rows])
def element(seed):
    rng = random.Random(seed)
    a = E.copy()
    for _ in range(16):
        a = a[:,perms[rng.randrange(23)]]
        if rng.randrange(2): a = a[:,inv]
        a = (a*signs[rng.randrange(4096)]@T)//8
    assert preserves(a)
    return a

Y = np.zeros((98280,24),dtype=np.int16)
n = 0
for i,j in itertools.combinations(range(24),2):
    for e in [-4,4]:
        Y[n,i],Y[n,j]=4,e
        n+=1
sg = np.array([[2*(-1)**(x>>j&1) for j in range(8)]
               for x in range(256) if not x%2 and not x.bit_count()%2],dtype=np.int16)
for o in octads:
    Y[n:n+64,bits(o)] = sg
    n+=64
for i in range(24):
    z = signs.copy()
    z[:,i] *= -3
    Y[n:n+2048] = z[z[:,0]>0]
    n+=2048
assert n==len(Y) and not np.any((Y@J)%8)
X=np.vstack((Y,-Y))
def powers(a):
    p=[E]
    for _ in range(200):
        u=(p[-1]@a)//8
        if np.array_equal(u,E): return p
        p.append(u)
    raise ArithmeticError("lift did not close")
def misses(a):
    z=Y@a
    m4=not np.any(np.all(z==8*Y,axis=1) | np.all(z==-8*Y,axis=1))
    w=1<<np.arange(24,dtype=np.int32)
    piv={}
    null=[]
    for i,r in enumerate((((B@a@J)//64-I)%2)@w):
        s,t=int(r),1<<i
        while s and s.bit_length() in piv:
            v,u=piv[s.bit_length()]
            s,t=s^v,t^u
        if s: piv[s.bit_length()]=(s,t)
        else: null.append(t)
    lifts=np.array([vec(v)@B for v in null],dtype=np.int64).reshape(-1,24)
    gram=lifts@lifts.T
    assert not np.any(gram%8) and not np.any(gram.diagonal()%16)
    # A norm-6 pair would yield a fixed vector with Q(x)=x.x/16 odd.
    m6=not (np.any((gram.diagonal()//16)%2) or np.any((gram//8)%2))
    return m4,m6,len(null)
def extend(piv,v):
    v=v.astype(np.int64)%101
    for j in range(24):
        if not v[j]: continue
        if j not in piv:
            piv[j]=v*pow(int(v[j]),-1,101)%101
            return True
        v=(v-v[j]*piv[j])%101
    return False
def refine(labels,d):
    lo,hi=int(d.min()),int(d.max())
    return np.unique(labels*(hi-lo+1)+(d-lo),return_inverse=True)[1].reshape(-1).astype(np.int32)

def centralizer(a,p,symmetric):
    # Choose short vectors whose orbits together span, preferring small
    # candidate image sets. All scalar products use the integral coordinates.
    N=len(Y)
    labels=np.zeros(N,dtype=np.int32)
    corr=[]
    for k in range(1,min(12,len(p)//2)+1):
        d=np.einsum('ij,ij->i',Y@p[k],Y,dtype=np.int32)//8
        corr.append(d.astype(np.int16))
        labels=refine(labels,d)
    labs=np.tile(labels,2)
    piv={}
    chain=[]
    basis=[]
    while len(piv)<24:
        free=[j for j in range(24) if j not in piv]
        ann=np.zeros((24,len(free)),dtype=np.int16)
        ann[free,:]=np.eye(len(free),dtype=np.int16)
        for j in sorted(piv,reverse=True):
            ann[j]=(-piv[j]@ann)%101
        outside=np.any((Y@ann)%101!=0,axis=1)
        counts=np.bincount(labs)[labs[:N]]
        i=int(np.argmin(np.where(outside,counts,2*N+1)))
        assert outside[i]
        ks=[]
        prior=len(basis)
        for k,g in enumerate(p):
            v=(Y[i]@g)//8
            if extend(piv,v):
                ks.append(k)
                basis.append(v)
        assert ks
        chain.append((i,ks,prior))
        if len(piv)<24:
            for v in basis[prior:]:
                labs=refine(labs,(X@v).astype(np.int32))
    P=np.array(basis,dtype=np.int32)
    R=np.array(Matrix(P).inv_mod(101).tolist(),dtype=np.int32)
    assert np.array_equal((P@R)%101,I)

    def count(s):
        choices=[]
        for i,ks,prior in chain:
            if s==1:
                idx=np.flatnonzero(labels==labels[i])
            else:
                mask=np.ones(N,dtype=bool)
                for k,d in enumerate(corr,1):
                    mask &= d==s**k*int(d[i])
                idx=np.flatnonzero(mask)
            # Modulo the central inversion exactly one image of the first
            # vector has positive leading nonzero coordinate.
            if prior: idx=np.r_[idx,N+idx]
            choices.append((X[idx],(P[:prior]@Y[i]),ks))
        def dfs(level,Q):
            if level==len(chain):
                q=np.array(Q,dtype=np.int32)
                # 8e_i lies in the lattice, so a lattice isometry has its
                # scaled entries integral in [-8,8]; residues determine them.
                u=(8*R@q+50)%101-50
                if np.any(np.abs(u)>8) or not np.array_equal(P@u,8*q): return 0
                return int(preserves(u) and np.array_equal(a@u,s*(u@a)))
            cand,target,ks=choices[level]
            for v,d in zip(Q,target):
                cand=cand[(cand@v)==d]
                if not len(cand): return 0
            return sum(dfs(level+1,Q+[s**k*((w@p[k])//8) for k in ks]) for w in cand)
        return dfs(0,[])
    pos=count(1)
    neg=count(-1) if symmetric else 0
    assert pos>0 and neg in (0,pos)
    return pos,neg

seen=set()
mass=Fraction()
for seed in [1,2,11,12,20,27,35,61,93,112,131,226,0,69,45,39,23,24,75,77,78]:
    if time.monotonic()-start>235: break
    a=element(seed)
    p=powers(a)
    t=tuple(int(np.trace(p[k%len(p)]))//8 for k in range(1,25))
    u=tuple(-v if i%2==0 else v for i,v in enumerate(t))
    m4,m6,dim=misses(a)
    assert m4 and m6
    key=(max(t,u),dim)
    assert key not in seen
    seen.add(key)
    c1,c2=centralizer(a,p,t==u)
    c=c1+c2
    order=next((k for k in range(1,len(p)) if np.array_equal(p[k],-E)),len(p))
    assert G%c==0 and c%order==0
    mass+=Fraction(1,c)
    print("seed",seed,"order",order,"binary fixed dim",dim,"C+,C- mod signs",c1,c2,
          "common missed mass",mass,flush=True)
    if mass>Fraction(89,325): break
D0=G*mass
assert D0.denominator==1
print("exact witnessed D0",D0,"325D0 - 89|G|",325*D0-89*G,
      "excess proportion",mass-Fraction(89,325),flush=True)
```
