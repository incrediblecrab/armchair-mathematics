```python
from functools import lru_cache
from fractions import Fraction
from math import gcd, lcm, prod
from time import monotonic

# Seek an exact formal upper bound, not just another modular sample.
# Split further by (35), which preserves the ordered residues. In weight
# (16-h,h), quotient by y*d/dx of the preceding weight to isolate GL2 type h.
rho = (0,0,1,2,1)

@lru_cache(None)
def mons(a,b,j=0):
    if a<0 or b<0: return ()
    if j==5: return ((),) if a==b==0 else ()
    return tuple(((x,y),)+T for x in range(a+1)
                 for y in range((rho[j]-x)%3,b+1,3)
                 for T in mons(a-x,b-y,j+1))

def canon(B,s):
    B=list(B)
    z=1
    for i,j,e in ((0,1,-1),(2,4,s)):
        if B[i]==B[j] and e<0: return (),0
        if (sum(B[i]),B[i])>(sum(B[j]),B[j]):
            B[i],B[j]=B[j],B[i]
            z*=e
    return tuple(B),z

@lru_cache(None)
def basis(k,h,s):
    if h<0: return ()
    A=set()
    for b in range(k+1):
        d=(k-b,b)
        for B in mons(16-h-d[0],h-d[1]):
            T,z=canon(B,s)
            if z: A.add((d,T))
    return tuple(sorted(A,key=lambda v:(tuple(map(sum,v[1])),v)))

def add(v,b,f):
    if not f: return
    for i,x in b.items():
        a=v.get(i,0)+f*x
        if a: v[i]=a
        else: v.pop(i,None)

def inc(v,i,a):
    a+=v.get(i,0)
    if a: v[i]=a
    else: v.pop(i,None)

def primitive(v):
    g=0
    for z in v.values():
        g=gcd(g,z)
        if g==1: return v
    return {i:z//g for i,z in v.items()} if g>1 else v

def insert(E,v):
    v=primitive(v.copy())
    while v:
        i=min(v)
        if i not in E:
            E[i]=v
            return
        b=E[i]
        a,z=v[i],b[i]
        g=gcd(a,z)
        if z//g!=1: v={j:(z//g)*x for j,x in v.items()}
        add(v,b,-(a//g))
        v=primitive(v)

def change(B,j,x,y):
    return B[:j]+((B[j][0]+x,B[j][1]+y),)+B[j+1:]

def lower_echelon(k,h,s):
    A=basis(k,h,s)
    ix={a:i for i,a in enumerate(A)}
    E={}
    for d,B in basis(k,h-1,s):
        v={}
        if d[0]: inc(v,ix[((d[0]-1,d[1]+1),B)],d[0])
        for j,(x,y) in enumerate(B):
            if x:
                T,z=canon(change(B,j,-1,1),s)
                if z: inc(v,ix[(d,T)],z*x)
        insert(E,v)
    return A,E

def complement(k,h,s):
    A,E=lower_echelon(k,h,s)
    return [v for i,v in enumerate(A) if i not in E]

def projection(n,E):
    # Images of unit vectors in the quotient; clear denominators per quotient
    # coordinate, so this is ONE linear projection on every input.
    free=[i for i in range(n) if i not in E]
    pos={i:j for j,i in enumerate(free)}
    D=[None]*n
    den=[1]*len(free)
    for i in reversed(range(n)):
        if i in pos:
            D[i]={pos[i]:Fraction(1)}
        else:
            b=E[i]
            v={}
            for j,z in b.items():
                if j!=i: add(v,D[j],-z)
            D[i]={j:x/b[i] for j,x in v.items()}
        for j,x in D[i].items(): den[j]=lcm(den[j],x.denominator)
    return [{j:int(x*den[j]) for j,x in v.items()} for v in D],len(free)

def apply(D,v):
    w={}
    for j,z in v.items(): add(w,D[j],z)
    return w

def marked(slot,s,ix,D):
    d,B=slot
    out={}
    for j,(x,y) in enumerate(B):
        T,z=canon(change(B,j,*d),s)
        if z: add(out.setdefault(3+x+y,{}),D[ix[((0,0),T)]],z)
    return {t:v for t,v in out.items() if v}

def eval6(M,q):
    # After diagonal scaling the order-six column is sum_t M[t]/(1+t*q).
    # All cleared factors are positive at the evaluation points.
    f=prod(1+t*q for t in M)
    v={}
    for t,b in M.items(): add(v,b,f//(1+t*q))
    return v

def block(h,s):
    A,E=lower_echelon(0,h,s)
    ix={a:i for i,a in enumerate(A)}
    D,N=projection(len(A),E)
    E3={}
    for a in complement(3,h,s):
        insert(E3,eval6(marked(a,s,ix,D),0))
    D3,H=projection(N,E3)
    D=[apply(D3,v) for v in D]
    six=[marked(a,s,ix,D) for a in complement(6,h,s)]
    six=[v for v in six if v]
    E0={}
    for M in six: insert(E0,eval6(M,0))
    for k in (9,12):
        for a in complement(k,h,s): insert(E0,eval6(marked(a,s,ix,D),0))
    r=len(E0)
    # At formal q, orders 9 and 12 are commutators of lower orders.
    # Clearing each surviving order-six column gives degree <= len(M)-1.
    # Thus B+1 rational evaluations suffice for EVERY (r+1)-minor, jointly.
    count=0
    ranks=set()
    if min(len(six),H)>r:
        B=sum(sorted((len(M)-1 for M in six),reverse=True)[:r+1])
        count=B+1
        for q in range(1,count+1):
            Eq={}
            for M in six: insert(Eq,eval6(M,q))
            ranks.add(len(Eq))
            if len(Eq)>r:
                print("RANK INCREASE",h,s,q,r,len(Eq),flush=True)
                raise ArithmeticError("extract a minor in this block")
    return N,len(E3),H,r,H-r,len(six),count,sorted(ranks)

start=monotonic()
tot={1:[0,0,0],-1:[0,0,0]}
print("h (35) : GL2 multiplicity, rank3, residual target, residual classical rank,"
      " harmonics, nonzero order6 columns, exact evaluations, observed ranks",flush=True)
for h in range(9):
    for s in (1,-1):
        v=block(h,s)
        print(h,s,":",v,"elapsed",round(monotonic()-start,1),flush=True)
        a=tot[(-1)**h]
        a[0]+=v[0]; a[1]+=v[1]+v[3]; a[2]+=v[4]
print("row-swap sectors (target, certified common rank, harmonic dimension)",tot)
assert tot=={1:[731,680,51],-1:[732,681,51]}
```
