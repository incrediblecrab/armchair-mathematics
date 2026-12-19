```python
from pathlib import Path
src = r'''
import itertools as it
import math
from collections import Counter
from fractions import Fraction
import numpy as np
from random import Random

rng = Random(2471)
U = (1 << 24) - 1
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b
def span(B):
    L = [0]
    for b in B:
        L += [x ^ b for x in L]
    return L
def piv(B):
    P = {}
    for x in B:
        while x and x.bit_length() in P:
            x ^= P[x.bit_length()]
        if x:
            P[x.bit_length()] = x
    return P
def red(x,P):
    for k in sorted(P,reverse=True):
        if x & (1<<(k-1)):
            x ^= P[k]
    return x
def perm(x,p):
    return sum(1<<p[i] for i in bits(x))
def compose(p,q):
    return tuple(p[i] for i in q)
def shape(p):
    unseen = set(range(24))
    ans = []
    while unseen:
        j = next(iter(unseen)); t = 0
        while j in unseen:
            unseen.remove(j); j = p[j]; t += 1
        ans.append(t)
    return tuple(sorted(ans))
gen = sum(1<<i for i in (0,1,5,6,7,9,11))
B = [(gen<<i) | (1<<23) for i in range(12)]
code = span(B)
cs = set(code)
octads = [x for x in code if x.bit_count()==8]
assert len(octads)==759 and U in cs
O = octads[0]
A = list(bits(O)); V = list(bits(U^O)); v0 = V[0]
tets = [sum(1<<i for i in t) for t in it.combinations(A,4)]
def signatures(v):
    W = [x for x in octads if x>>v&1 and (x&O).bit_count()==4]
    return {i:frozenset(x&O for x in W if x>>i&1) for i in V}
sig = signatures(v0)
assert len(set(sig.values()))==16
def octperm():
    while True:
        T=A.copy(); rng.shuffle(T)
        part=dict(zip(A,T))
        m={s:sum(1<<part[i] for i in bits(s)) for s in tets}
        w=rng.choice(V); back={s:i for i,s in signatures(w).items()}
        images={v:back.get(frozenset(m[t] for t in sig[v])) for v in V}
        if None not in images.values():
            part.update(images)
            p=tuple(part[i] for i in range(24))
            assert all(perm(x,p) in cs for x in B)
            return p
I=tuple(range(24))
rot=tuple((i+1)%23 for i in range(23))+(23,)
assert all(perm(x,rot) in cs for x in B)
gens=[rot]+[octperm() for _ in range(5)]
def random_reps():
    reps={shape(I):I}
    p=I
    for _ in range(25000):
        p=compose(rng.choice(gens),p)
        reps.setdefault(shape(p),p)
    return reps

def calc():
    from sympy import Matrix
    from sympy.matrices.normalforms import hermite_normal_form
    reps=random_reps()
    print("M24 cycle shapes:",len(reps),flush=True)
    # ATLAS centralizers; inverse classes with the same shape contribute jointly.
    data=[
      ((1,)*24,244823040,1), ((1,)*8+(2,)*8,21504,1), ((2,)*12,7680,1),
      ((1,)*6+(3,)*6,1080,1), ((3,)*8,504,1),
      ((2,)*4+(4,)*4,384,1), ((1,)*4+(2,)*2+(4,)*4,128,1), ((4,)*6,96,1),
      ((1,)*4+(5,)*4,60,1), ((1,1,2,2,3,3,6,6),24,1), ((6,)*4,24,1),
      ((1,)*3+(7,)*3,42,2), ((1,1,2,4,8,8),16,1), ((2,2,10,10),20,1),
      ((1,1,11,11),11,1), ((2,4,6,12),12,1), ((12,12),12,1),
      ((1,2,7,14),14,2), ((1,3,5,15),15,2), ((3,21),21,2), ((1,23),23,2)]
    mass=sum(Fraction(k,c) for _,c,k in data)
    print("M24 mass:",mass,"deficit:",1-mass,"missing shapes:",set(t for t,_,_ in data)-reps.keys(),flush=True)
    if mass!=1 or any(t not in reps for t,_,_ in data):
        return
    e=np.eye(24,dtype=np.int64)
    A0=[np.ones(24,dtype=np.int64)-4*e[0],8*e[0]]
    A0.extend(4*(e[i]-e[0]) for i in range(1,24))
    A0.extend(2*np.array([(x>>i)&1 for i in range(24)]) for x in B)
    Ls=hermite_normal_form(Matrix(np.array(A0).T.tolist()))
    L=np.array(Ls,dtype=np.int64); inv=np.array(8*Ls.inv(),dtype=np.int64)
    assert np.array_equal(inv@L,8*e)
    Q=(L.T@L)//8
    assert np.array_equal(8*Q,L.T@L)
    qr=[sum(1<<j for j in range(i+1,24) if Q[i,j]%2) | (((Q[i,i]//2)%2)<<i) for i in range(24)]
    def q(x):
        return sum((x&qr[i]).bit_count() for i in bits(x))%2
    powers=1<<np.arange(24,dtype=np.int64)
    short_perm=[]
    def addshort(rows):
        if not len(rows): return
        coords=np.array(rows)@inv.T
        assert np.all(coords%8==0)
        short_perm.extend(((coords//8%2)@powers).tolist())
    addshort([4*(e[i]+s*e[j]) for i in range(24) for j in range(i) for s in (-1,1)])
    for o in octads:
        pts=list(bits(o))
        vals=np.zeros((64,24),dtype=np.int64)
        for j in range(64):
            signs=[1]+[1-2*(j>>k&1) for k in range(6)]+[1-2*(j.bit_count()&1)]
            vals[j,pts]=2*np.array(signs)
        addshort(vals)
    signs=np.array([[1-2*(x>>i&1) for i in range(24)] for x in code if not x&1],dtype=np.int64)
    for i in range(24):
        addshort(signs*(1-4*e[i]))
    short=np.array(short_perm,dtype=np.int64)
    tab=np.zeros(1<<24,dtype=np.bool_)
    tab[short]=True
    assert len(short)==tab.sum()==98280
    def fixed(S):
        mat=inv@S
        assert not np.any(mat%8)
        m=(mat//8-e)%2
        cols=(powers@m).tolist()
        P={}; ker=[]
        for i,col in enumerate(cols):
            x=col; y=1<<i
            while x and x.bit_length() in P:
                a,b=P[x.bit_length()]; x^=a; y^=b
            if x: P[x.bit_length()]=(x,y)
            else: ker.append(y)
        d=len(ker)
        if d<=14:
            vs=span(ker)
            a=int(tab[vs].sum())
        else:
            rows=m@powers
            z=short.copy()
            for row in rows:
                if row:
                    t=z&row
                    for shift in (16,8,4,2,1): t^=t>>shift
                    z=z[t%2==0]
            a=len(z)
        # Quadratic Gauss sum on the fixed space, by splitting hyperbolic pairs.
        def bil(x,y): return q(x^y)^q(x)^q(y)
        sg=1; basis=ker[:]; k=0
        while basis:
            u=basis.pop()
            v=next((v for v in basis if bil(u,v)),None)
            if v is None:
                if q(u): sg=0; break
                k+=1
            else:
                basis.remove(v)
                sg*=(-1)**(q(u)*q(v)); k+=1
                basis=[w^(u if bil(w,v) else 0)^(v if bil(w,u) else 0) for w in basis]
        b=((1<<d)-sg*(1<<k))//2
        return (a,b,(1<<d)-1-a-b)
    hist=Counter()
    for t,cent,mult in data:
        p=reps[t]
        pc=piv([U]+[x^perm(x,p) for x in B])
        orbits=Counter(red(x,pc) for x in code)
        if t==(1,)*24:
            weights=Counter()
            for x,w in orbits.items():
                k=min(x.bit_count(),24-x.bit_count())
                if k not in weights: weights[k]=[x,0]
                weights[k][1]+=w
            orbits={x:w for x,w in weights.values()}
        for s,w in orbits.items():
            eps=np.array([1-2*(s>>i&1) for i in range(24)])
            f=fixed(eps[:,None]*L[np.argsort(p)])
            assert f[2]>=1
            hist[f]+=Fraction(w*mult,4096*cent)
    assert sum(hist.values())==1
    N=2**21*3**9*5**4*7**2*11*13*23
    covered={f:prob/f[2] for f,prob in hist.items()}
    for j in range(3):
        mass0=sum(v for f,v in covered.items() if not f[j])
        excess=sum(v*max(0,f[j]-1) for f,v in covered.items())
        print(j,"known zero mass",mass0,"known excess",excess,"missing first moment",1-sum(v*f[j] for f,v in covered.items()))
    d=(1-sum(covered.values()))*N
    assert d.denominator==1
    print("frame D, delta, margin:",d,d/N,325*d-89*N)
    print("histogram (a,b,c,H4 count):",[(f,int(v*2048*244823040)) for f,v in sorted(hist.items())])
if __name__=="__main__": calc()
'''
path = Path("co1_leech_experiment.py")
if path.exists() and path.read_text()!=src:
    raise RuntimeError("Experiment filename already in use")
if not path.exists():
    path.write_text(src)
exec(compile(src,str(path),"exec"))
```
