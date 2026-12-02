```python
from itertools import combinations
from functools import lru_cache
from fractions import Fraction as F
from collections import defaultdict, Counter
from math import gcd, isqrt
from pysat.solvers import Solver
from pysat.card import CardEnc

@lru_cache(None)
def primes(n):
    n=abs(n); p=2; out=[]
    while p*p<=n:
        if n%p==0:
            out.append(p)
            while n%p==0: n//=p
        p=3 if p==2 else p+2
    return tuple(out+([n] if n>1 else []))

@lru_cache(None)
def residues(p,m):
    return {i*i%m for i in range(m)}, {i*i%m for i in range(0,m,p)}

def local(d,a,b,p,m):
    S,T=residues(p,m)
    d,a,b=d%m,a%m,b%m
    return (any(((d*z+a)*z+b)%m in S for z in S)
            or any(((b*z+a)*z+d)%m in S for z in T))

@lru_cache(None)
def im(a,b):
    D=[1]
    for p in primes(b): D += [p*s for s in D]
    ps=sorted({2,*primes(b),*primes(a*a-4*b)})
    mods=[(p,{2:256,3:81,5:125}.get(p,p*p)) for p in ps]
    return sum(1 for s in D for d in (s,-s)
               if not(d<0 and b//d<0 and a<=0)
               and all(local(d,a,b//d,p,m) for p,m in mods))

def add(e,P,Q):
    if P is None: return Q
    if Q is None: return P
    x,y=P; z,w=Q
    if x==z:
        if y==-w: return None
        m=F(sum((x-e[i])*(x-e[i-1]) for i in range(3)),2*y)
    else: m=F(w-y,z-x)
    h=m*m+sum(e)-x-z
    return h,m*(x-h)-y

def qsq(x):
    return x>=0 and isqrt(x.numerator)**2==x.numerator and isqrt(x.denominator)**2==x.denominator

def cert(H):
    u,v,w=H
    if (u+v+w)%2: return
    e=(-v*w,-u*w,-u*v); b=u*v*w; m=(u+v+w)//2
    x=m*m+sum(e); y=-m*x-b
    if x and y:
        n=sum((x-e[i])*(x-e[i-1]) for i in range(3))
        d=4*y*y; n=n*n+d*(sum(e)-2*x)
        if all(n!=d*z for z in (*e,x)): return
    witness=None
    for j in range(3):
        h=e[j]-e[j-1]; k=e[j]-e[j-2]; a=h+k; B=h*k
        n=im(a,B)
        if n>4: continue
        t=im(-2*a,a*a-4*B)
        assert n*t>=4
        if n*t<8:
            witness=(j,n,t)
            break
    if witness is None: return
    P=(0,b); C={None}; V=P
    while V not in C:
        C.add(V)
        assert len(C)<=8
        V=add(e,V,P)
    G={add(e,V,W) for V in C for W in (None,*((s,0) for s in e))}
    bound=0; used=[]
    for p in (5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97):
        if any((e[i]-e[i-1])%p==0 for i in range(3)): continue
        S=residues(p,p)[0]; n=1
        for z in range(p):
            k=(z-e[0])*(z-e[1])*(z-e[2])%p
            n+=1 if k==0 else 2 if k in S else 0
        new=gcd(bound,n)
        if new!=bound: used.append((p,n))
        bound=new
        if bound==len(G): break
    if bound!=len(G): return
    if any(all(qsq(1+h*F(V[0],b)) for h in H)
           for V in G if V and V[0]>0): return
    return (*witness,tuple(used))

# Keep only universally impossible positive-step quartets. No Q(12),
# Q(14), good-5 reduction, positive-slope window bound, or height cutoff.
W={H:z for H in combinations(range(1,70),3) if gcd(*H)==1 and (z:=cert(H))}
print("independently certified primitive forbidden shapes",len(W),
      "nonsymmetric",sum(u+v!=w for u,v,w in W),flush=True)

@lru_cache(None)
def norm(u,v,w):
    g=gcd(u,v,w)
    return u//g,v//g,w//g

cover=set(); unresolved=[]
for c in range(25):
    for r in (1,2):
        I=sorted(set(range(c,70,25)) |
                 set(range((c+r)%5,70,5)) | set(range((c-r)%5,70,5)))
        blocks=defaultdict(list)
        for a,b,d,f in combinations(I,4):
            h=norm(b-a,d-a,f-a)
            if h in W: blocks[h].append([-a-1,-b-1,-d-1,-f-1])
        enc=CardEnc.atleast([i+1 for i in I],14,top_id=70)
        old=cover.intersection(blocks)
        new=sorted(blocks.keys()-old,key=lambda h:(h[-1],h))
        ids={h:enc.nv+j+1 for j,h in enumerate(new)}
        with Solver(name="g3",bootstrap_with=enc.clauses) as so:
            for h,cs in blocks.items():
                guard=[] if h in old else [-ids[h]]
                for cl in cs: so.add_clause(guard+cl)
            if not so.solve(): continue
            if so.solve(assumptions=list(ids.values())):
                pos=set(so.get_model())
                unresolved.append((c,r,[i for i in I if i+1 in pos]))
                continue
            lo,hi=0,len(new)
            while hi-lo>1:
                k=(lo+hi)//2
                if so.solve(assumptions=[ids[h] for h in new[:k]]): lo=k
                else: hi=k
            selected=[ids[h] for h in new[:hi]]
            assert not so.solve(assumptions=selected)
            core=set(so.get_core())
            for h in reversed(new[:hi]):
                i=ids[h]
                if i in core and not so.solve(assumptions=sorted(core-{i})):
                    core=set(so.get_core())
            cover.update(h for h in new[:hi] if ids[h] in core)
print("cases excluded by pure quartet impossibility alone",50-len(unresolved),
      "unresolved",[(c,r) for c,r,_ in unresolved])
if unresolved: print("first unresolved support",unresolved[0])
print("cover size",len(cover))
print("shape (u,v,w); certificate (translated root j, isogeny image bounds, (prime,#E) pairs)")
for h in sorted(cover): print(h,W[h])
```
