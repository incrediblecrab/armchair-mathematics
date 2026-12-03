```python
from fractions import Fraction as F
from collections import Counter, defaultdict
from itertools import combinations
from math import gcd, lcm
import random
import numpy as np
import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form
from sympy.combinatorics import Permutation, PermutationGroup

I = tuple(range(24))
E = np.eye(24, dtype=np.int64)
U = 8*E
ii = np.arange(24, dtype=np.int64)
wt = 1 << ii
ALL = (1 << 24)-1
def mask(it): return sum(1 << int(i) for i in it)
def bits(w): return (w >> ii) & 1
def pw(p,w): return mask(p[i] for i in I if w >> i & 1)
def cycles(p):
    rem = set(I)
    out = []
    while rem:
        i = min(rem); c = []
        while i in rem:
            c.append(i); rem.remove(i); i=p[i]
        out.append(c)
    return out
shift = tuple((i+1)%23 for i in I[:-1])+(23,)
inv = tuple(23 if i==0 else (-pow(i,-1,23))%23 for i in I[:-1])+(0,)
b = list(I)
for c in [(3,17,10,7,9),(4,13,14,19,5),(8,18,11,12,23),(15,20,22,21,16)]:
    for x,y in zip(c,c[1:]+c[:1]): b[x-1]=y-1
gens=[shift,inv,tuple(b)]
for exps in [(0,1,5,6,7,9,11),(0,2,4,5,6,10,11)]:
    rows=[mask(i+j for j in exps)|(1<<23) for i in range(12)]
    words=[0]
    for w in rows: words += [x^w for x in words]
    code=set(words)
    if all(pw(p,w) in code for p in gens for w in rows): break
else: raise ValueError("code convention")
M=PermutationGroup([Permutation(list(p)) for p in gens])
assert M.order()==244823040
rng=random.Random(224)
rep={}; p=I
while len(rep)<21:
    h=rng.choice(gens); p=tuple(h[i] for i in p)
    cs=cycles(p); n=lcm(*map(len,cs))
    for k in sp.divisors(n):
        a=list(I)
        for c in cs:
            for j,i in enumerate(c): a[i]=c[(j+k)%len(c)]
        rep.setdefault(tuple(sorted(map(len,cycles(a)))),tuple(a))

v=np.ones(24,dtype=np.int64); v[0]=-3
L=hermite_normal_form(sp.Matrix(np.column_stack([v]+[2*bits(w) for w in rows]+
           [4*(E[i]-E[-1]) for i in range(23)]+[8*E[-1]])))
B=np.array(L,dtype=np.int64); T=np.array(8*L.inv(),dtype=np.int64)
assert np.array_equal(T@B,U) and L.det()==8**12
gram=(B.T@B)//8
def q(w):
    v=bits(w); return int(v@gram@v)//2%2
lo=np.arange(4096,dtype=np.int32)
par=np.array([i.bit_count()%2 for i in range(4096)],dtype=np.uint8)
ql=np.array([q(int(i)) for i in lo],dtype=np.uint8)
types=np.empty(1<<24,dtype=np.uint8)
for hi in range(4096):
    v=bits(hi<<12)
    z=int(wt[:12]@((gram[:12]@v)&1))
    types[hi<<12:(hi+1)<<12]=4-(ql^q(hi<<12)^par[lo&z])
def mark(X):
    V=np.asarray(X)@T.T
    assert not (V%8).any()
    ids=((V//8)&1)@wt
    assert (types[ids]!=3).all()
    types[ids]=2
for i,j in combinations(I,2): mark([4*(E[i]+E[j]),4*(E[i]-E[j])])
sg=np.array([[1-2*(s>>j&1) for j in range(8)] for s in range(128) if s.bit_count()%2==0])
for w in words:
    if w.bit_count()==8:
        X=np.zeros((len(sg),24),dtype=np.int64); X[:,bits(w).astype(bool)]=2*sg; mark(X)
odd=np.array([1-2*bits(w) for w in words])
for i in I:
    X=odd.copy(); X[:,i]*=-3; mark(X)
types[0]=0
degrees=(98280,8386560,8292375)
assert tuple(np.bincount(types)[[2,3,4]])==degrees

def mon(p,s): return (1-2*bits(s))[:,None]*U[np.argsort(p)]
def mul(A,B): return (A@B)//8
def shape(A):
    a=A; tr=[]
    for j in range(12):
        tr.append(int(np.trace(a))//8)
        if j<11: a=mul(a,A)
    tr=tuple(tr); neg=tuple((-v if i%2==0 else v) for i,v in enumerate(tr))
    return (neg,-A) if neg>tr else (tr,A)
def fix(A):
    if np.array_equal(A,U) or np.array_equal(A,-U): return degrees
    V=T@A@B
    assert not (V%64).any()
    piv={}; basis=[]
    for j,u in enumerate(wt@((V//64)&1)):
        v,x=int(u)^(1<<j),1<<j
        while v and v.bit_length() in piv:
            t,a=piv[v.bit_length()]; v^=t; x^=a
        if v: piv[v.bit_length()]=v,x
        else: basis.append(x)
    ix=np.zeros(1<<len(basis),dtype=np.int32)
    for j,x in enumerate(basis): ix[1<<j:2<<j]=ix[:1<<j]^x
    return tuple(map(int,np.bincount(types[ix],minlength=5)[[2,3,4]]))

frames=defaultdict(F); stored={}
for key,p in rep.items():
    n=lcm(*key)
    c=int(M.order() if n==1 else M.centralizer(Permutation(list(p))).order())
    mu=F(2 if n in (7,14,15,21,23) else 1,c)
    if p==I:
        signs=[(next(w for w in words if w.bit_count()==k),m) for k,m in [(0,2),(8,1518),(12,2576)]]
    else:
        sub={0,ALL}
        for w in rows:
            v=w^pw(p,w); sub.update([x^v for x in sub])
        signs=[]; rem=code.copy()
        while rem:
            w=min(rem); rem.difference_update(x^w for x in sub); signs.append((w,len(sub)))
    for s,m in signs:
        tr,A=shape(mon(p,s)); f=fix(A)
        assert f[2]>0
        stored[tr,f]=A
        frames[tr,f]+=mu*F(m,4096*f[2])
assert sum(m*f[2] for (_,f),m in frames.items())==1
frame_delta=1-sum(frames.values())
print("Frame action delta:",frame_delta,flush=True)
for j,H in [(1,"Co3"),(0,"Co2")]:
    zero=sum(m for (_,f),m in frames.items() if not f[j])
    surplus=sum(m*max(0,f[j]-1) for (_,f),m in frames.items())
    print(H,"zero lower bound",zero,"surplus lower bound",surplus,
          "surplus minus target",surplus-F(89,325),flush=True)

tetrad=15
sextet=[tetrad]+[w^tetrad for w in words if w.bit_count()==8 and w&tetrad==tetrad]
S=-U.copy()
for w in sextet:
    v=bits(w); S+=4*np.outer(v,v)
S[:4]*=-1
assert np.array_equal(S@S.T,64*E) and not (T@S@B%64).any()
moves=[mon(p,0) for p in gens]
A=U.copy(); expanded=set()
for j in range(5500):
    for k in range(3): A=mul(A,rng.choice(moves))
    A=mul(S,(1-2*bits(rng.choice(words)))[:,None]*A)
    tr,A=shape(A); f=fix(A); key=(tr,f)
    stored.setdefault(key,A)
    if key not in expanded:
        expanded.add(key); V=mul(A,A)
        for k in range(2,161):
            if np.array_equal(V,U) or np.array_equal(V,-U): break
            t,W=shape(V); u=fix(W); stored.setdefault((t,u),W)
            V=mul(V,A)
        else: raise ValueError("order")
print("Signature counts: total, frame-hitting, frameless:",len(stored),len(frames),len(stored)-len(frames),flush=True)

# Characteristic polynomial labels, with exact rational class mass whenever
# available. A factor d^e denotes Phi_d^e, for the canonical choice of sign.
x=sp.Symbol("x")
cyc=[(n,sp.Poly(sp.cyclotomic_poly(n,x),x)) for n in range(1,161) if sp.totient(n)<=24]
def label(tr):
    cs=[1]
    for k in range(1,13):
        a=-sum(cs[k-i]*tr[i-1] for i in range(1,k+1))
        assert not a%k
        cs.append(a//k)
    poly=sp.Poly.from_list(cs+cs[-2::-1],gens=x); lab=[]
    for n,h in cyc:
        k=0
        while poly.degree()>=h.degree() and poly.rem(h).is_zero:
            poly=poly.exquo(h); k+=1
        if k: lab.append((n,k))
    assert poly==sp.Poly(1,x)
    return tuple(lab)
labels={tr:label(tr) for tr,f in stored}
for tr,f in sorted(stored,key=lambda k:(k not in frames,labels[k[0]],k[1])):
    lab=".".join(str(n)+(f"^{e}" if e>1 else "") for n,e in labels[tr])
    print("F" if (tr,f) in frames else "N",lab,*f,frames.get((tr,f),"-"))
```
