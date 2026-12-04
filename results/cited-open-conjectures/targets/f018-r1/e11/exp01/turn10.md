```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import comb, prod
from random import Random
import sympy as sp

O=(0,)*5
def add(x,y): return tuple(a+b for a,b in zip(x,y))
def sub(x,y): return tuple(a-b for a,b in zip(x,y))
def unit(j,d): return tuple(int(k==j) for k in range(d))
S=(O,(-1,0,0,0,0),(-1,0,1,0,0),(0,0,0,0,-1))
U=(O,(0,0,0,1,0),(0,1,0,1,0))
slots=(((2,),(0,1,2)),((0,1,2),(0,)),((0,1,2),(0,1,2)),((0,1,2,3),(0,)))
states=[tuple(add(S[j],U[k]) for j,k in product(ss,uu)) for ss,uu in slots]
def edge(i,j): return sub(unit(i,7),unit(j,7))
basis=(edge(0,4),edge(0,1),edge(5,6),edge(2,1),edge(4,5),edge(0,3))
assert abs(sp.Matrix(basis)[:,:6].det())==1
def phi(x): return tuple(sum(a*b for a,b in zip(x,col)) for col in zip(*basis))
possible=set()
for ss,uu in slots:
    for j,k in product(ss,uu):
        col=(1,*add(S[j],U[k]))
        assert phi(col)==edge(j,4+k)
        possible.add(col)
    for j,k in product(ss,ss):
        assert phi((0,*sub(S[j],S[k])))==edge(j,k)
        if j<k: possible.add((0,*sub(S[j],S[k])))
    for j,k in product(uu,uu):
        assert phi((0,*sub(U[j],U[k])))==edge(4+k,4+j)
        if j<k: possible.add((0,*sub(U[j],U[k])))
possible.update(unit(j,6) for j in range(1,6))
target=phi((0,0,0,1,1,1))
print("graphic coordinates unimodular; row step",target,flush=True)

rng=Random(316094)
candidates=sorted(possible)
b=(0,0,0,2,2,2)
checks=Counter()
for rep in range(120):
    W=[rng.choice(candidates) for _ in range(rng.randrange(1,6))]
    W=W+W+([unit(3,6),unit(4,6),unit(5,6)]*2 if rep%2 else [])
    ways={(0,)*6:1}
    for v in W:
        new=Counter()
        for x,count in ways.items():
            new[add(x,v)]+=count
            new[sub(x,v)]+=count
        ways=new
    assert ways.get((0,)*6,0)>=ways.get(b,0)
    checks["positive endpoint fibers"]+=bool(ways.get(b,0))
print("orientation checks",dict(checks),flush=True)

@cache
def C(n,k): return comb(n,k) if 0<=k<=n else 0
@cache
def flaglayers(pools):
    layers=[{O:1}]
    for sz,opts in zip(pools,states):
        for _ in range(sz):
            out=[Counter(layer) for layer in layers]+[Counter()]
            for k,layer in enumerate(layers):
                for x,count in layer.items():
                    for y in opts: out[k+1][add(x,y)]+=count
            layers=out
    return layers
def profile(P,i,load):
    A,m,n,B,c,F=P
    a,b,g,d,f=load
    K=g+d-n
    top=(n,A,m+n-g,A+B+F-a,B+c+g-K)
    bottom=(g,a-K,i-g,b-(m+n-i)-c,f-(m+n-i))
    return K,top,bottom
def graphic(P,i,load):
    A,m,n,B,c,F=P
    k,top,bot=profile(P,i,load)
    assert min(top)>=0
    return sum(count*prod(C(N,y+j) for N,y,j in zip(top,bot,x))
               for x,count in flaglayers((m,B,c,F))[k].items())

w,u,v,s,t,e=(unit(j,6) for j in range(6))
z=(0,)*6
J=(s,add(s,e),t)
factors=((z,u,v),(w,add(e,v),add(e,s),add(add(u,e),s)),
         (*(add(w,x) for x in J),add(add(e,t),v)),
         (z,e,v,add(e,v),*(add(x,u) for x in J)),
         (v,add(e,v),*J,*(add(x,u) for x in J)),(z,v,add(u,s),add(u,t)))
for P in ((1,3,4,1,2,1),(2,2,2,2,2,2),(1,1,1,1,1,6),(0,2,1,0,4,3)):
    raw={z:1}
    for power,base in zip(P,factors):
        for _ in range(power):
            out=Counter()
            for x,count in raw.items():
                for y in base: out[add(x,y)]+=count
            raw=out
    signs=Counter()
    first={}
    groups=defaultdict(list)
    for (l,*load),L in raw.items():
        R=raw.get((l+2,*load),0)
        if not R: continue
        i=l+1
        M=raw.get((i,*load),0)
        if M*M<L*R:
            shifts=((-1,-1,0,0,0,0),(-1,0,0,-1,0,-1),(0,0,-1,-1,-1,-2),
                    (0,-1,0,0,-1,-1),(0,0,-1,0,-1,-1),(-1,-1,1,0,0,0))
            I,U0,V,G,T,E=(y+sum(p*h[j] for p,h in zip(P,shifts))
                          for j,y in enumerate((i,*load)))
            print("FULL REVERSAL",P,(U0,I+V,-U0-V+T,G,E-G-T,T),(L,M,R),flush=True)
            raise SystemExit
        K,top,bot=profile(P,i,load)
        sig=tuple(j for j in (2,3,4) if top[j]<0)
        signs[sig]+=1
        first.setdefault(sig,(i,load,top,(L,M,R)))
        if not sig: groups[K].append((i,tuple(load),(L,M,R)))
    checks=Counter()
    for K,cases in sorted(groups.items()):
        for i,load,tr in rng.sample(cases,min(len(cases),80)):
            assert tuple(graphic(P,i+o,load) for o in (-1,0,1))==tr
            checks[K]+=1
    print("P",P,"positive triples by negative pool indices",dict(signs),
          "graph cross-checks by defect",dict(checks),
          "first negative-top cases",{k:v for k,v in first.items() if k},flush=True)
```
