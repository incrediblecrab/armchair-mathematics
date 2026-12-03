```python
from itertools import combinations, product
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
def image(a,b):
    D=[1]
    for p in primes(b): D += [p*s for s in D]
    mods=[(p,{2:256,3:81,5:125}.get(p,p*p))
          for p in sorted({2,*primes(b),*primes(a*a-4*b)})]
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

def sq(n): return n>=0 and isqrt(n)**2==n
def root(x):
    if sq(x.numerator) and sq(x.denominator):
        return F(isqrt(x.numerator),isqrt(x.denominator))

def slopes(H):
    u,v,w=H
    if (u+v+w)%2: return
    e=(-v*w,-u*w,-u*v); b=u*v*w
    m=(u+v+w)//2; x=m*m+sum(e); y=-m*x-b
    if x and y:
        n=sum((x-e[i])*(x-e[i-1]) for i in range(3))
        d=4*y*y; n=n*n+d*(sum(e)-2*x)
        if all(n!=d*z for z in (*e,x)): return
    for j in range(3):
        h=e[j]-e[j-1]; k=e[j]-e[j-2]; a=h+k; B=h*k
        n=image(a,B)
        if n>4: continue
        t=image(-2*a,a*a-4*B)
        assert n*t>=4
        if n*t<8: break
    else: return
    P=(0,b); C={None}; V=P
    while V not in C:
        C.add(V)
        assert len(C)<=8
        V=add(e,V,P)
    G2={None,*((s,0) for s in e)}
    G={add(e,V,W) for V in C for W in G2}
    if len(G)==8:
        extra=set()
        for V in G-G2:
            x,y=V; rs=[root(x-s) for s in e]
            if None in rs: continue
            for signs in product((-1,1),repeat=3):
                a,c,d=[s*r for s,r in zip(signs,rs)]
                if a*c*d!=-y: continue
                h=a*c+c*d+d*a
                W=(x+h,-y-(a+c+d)*h)
                assert add(e,W,W)==V
                extra.update(add(e,W,D) for D in G)
                break
        G.update(extra)
    bound=0
    for p in (5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97):
        if any((e[i]-e[i-1])%p==0 for i in range(3)): continue
        S=residues(p,p)[0]; n=1
        for z in range(p):
            k=(z-e[0])*(z-e[1])*(z-e[2])%p
            n+=1 if k==0 else 2 if k in S else 0
        bound=gcd(bound,n)
        if bound==len(G): break
    if bound!=len(G): return
    return sorted({F(V[0],b) for V in G if V and V[0]>0
                   and all(root(1+h*F(V[0],b)) is not None for h in H)})

pure=set(); finite=set()
for H in combinations(range(1,70),3):
    if gcd(*H)!=1: continue
    ts=slopes(H)
    if ts is None: continue
    if not ts:
        pure.add(H)
        continue
    for g in range(1,69//H[-1]+1):
        for t in ts:
            n,b=(t/g).as_integer_ratio()
            q=n*b; a=b*b
            for k in range(g*H[-1]-69,1):
                hit=[i for i in range(70) if sq(a+(k+i)*q)]
                if len(hit)>=14:
                    print("WIN",70,q,a+k*q,hit)
                    raise SystemExit
    finite.add(H)
print("pure primitive obstructions",len(pure),"additional finite-slope shapes",sorted(finite),flush=True)

@lru_cache(None)
def norm(u,v,w):
    g=gcd(u,v,w)
    return u//g,v//g,w//g

def problem(c,r,cap,exact=False):
    L=[list(range((c+s*r)%5,70,5)) for s in (-1,1)]
    I=sorted(L[0]+L[1]+list(range(c,70,25)))
    enc=(CardEnc.equals if exact else CardEnc.atleast)([i+1 for i in I],14,top_id=70)
    clauses=enc.clauses; top=enc.nv
    if cap:
        for lane in L:
            cs=CardEnc.atmost([i+1 for i in lane],6,top_id=top)
            top=cs.nv; clauses.extend(cs.clauses)
    blocks=defaultdict(list)
    for i,j,k,l in combinations(I,4):
        h=norm(j-i,k-i,l-i)
        if h in pure or h in finite:
            blocks[h].append([-i-1,-j-1,-k-1,-l-1])
    return I,L,clauses,top,blocks

def solve(c,r,allowed,cap):
    I,L,clauses,top,blocks=problem(c,r,cap)
    with Solver(name='g3',bootstrap_with=clauses) as so:
        for h in allowed & blocks.keys():
            for cl in blocks[h]: so.add_clause(cl)
        return so.solve()

cases=[(c,r) for c in range(25) for r in (1,2)]
sym={h for h in pure if h[0]+h[1]==h[2]}
for name,W in [('symmetric',sym),('all pure',pure),('pure plus finite',pure|finite)]:
    opens=[z for z in cases if solve(*z,W,True)]
    print(name,"plus six-hit lane cap only: unresolved",len(opens),opens,flush=True)
    if not opens: break

# Explicit supports left without the short-progression theorem.
res=[]
for c,r in cases:
    I,L,clauses,top,blocks=problem(c,r,False,True)
    with Solver(name='g3',bootstrap_with=clauses) as so:
        for cs in blocks.values():
            for cl in cs: so.add_clause(cl)
        while so.solve():
            model=set(so.get_model()); hit=[i for i in I if i+1 in model]
            assert len(hit)==14
            res.append((c,r,hit,tuple(sum(i in lane for i in hit) for lane in L)))
            so.add_clause([-i-1 for i in hit])
print("exact residual 14-supports without Q(14) or Q(12):",len(res))
for x in res[:18]: print(x)
if opens: raise SystemExit

# Extract a reproducible short shape list for the unconditional upper bound.
cover=set()
for c,r in cases:
    I,L,clauses,top,blocks=problem(c,r,True)
    new=sorted((W & blocks.keys())-cover,key=lambda h:(h[-1],h))
    ids={h:top+j+1 for j,h in enumerate(new)}
    with Solver(name="g3",bootstrap_with=clauses) as so:
        for h in W & blocks.keys():
            guard=[-ids[h]] if h in ids else []
            for cl in blocks[h]: so.add_clause(guard+cl)
        if not so.solve(): continue
        assert not so.solve(assumptions=list(ids.values()))
        lo,hi=0,len(new)
        while hi-lo>1:
            k=(lo+hi)//2
            if so.solve(assumptions=[ids[h] for h in new[:k]]): lo=k
            else: hi=k
        assert not so.solve(assumptions=[ids[h] for h in new[:hi]])
        core=set(so.get_core())
        for h in reversed(new[:hi]):
            i=ids[h]
            if i in core and not so.solve(assumptions=sorted(core-{i})):
                core=set(so.get_core())
        cover.update(h for h in new[:hi] if ids[h] in core)
assert not any(solve(c,r,cover,True) for c,r in cases)
print("verified cover",len(cover),"symmetric pairs",sorted(h[:2] for h in cover&sym),
      "other triples",sorted(cover-sym))
```
