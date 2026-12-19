```python
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction
from itertools import combinations
from math import comb

# Exhaust all octagon seed / compatible-pair geometries for this hypothesis.
N=8
n=N-3
degree_limit=12
E=tuple(1<<(10*i) for i in range(n))
offset=512*sum(E)

def edge(a,b):
    return min(a,b),max(a,b)

def cross(A,B):
    a,b=A; c,d=B
    return a<c<b<d or c<a<d<b

def unpack(x):
    return tuple((((x+offset)>>(10*i))&1023)-512 for i in range(n))

def pack(v):
    return sum(x*u for x,u in zip(v,E))

@lru_cache(None)
def triang(a,b):
    if b-a<=2: return ((),)
    out=[]
    for i in range(a+1,b):
        add=([(a,i)] if i>a+1 else [])+([(i,b)] if b>i+1 else [])
        for L in triang(a,i):
            for R in triang(i,b):
                out.append(tuple(sorted(tuple(add)+L+R)))
    return tuple(out)

diags=[(i,j) for i,j in combinations(range(N),2) if 1<j-i<N-1]
sym=[{(i,j):edge((s*i+k)%N,(s*j+k)%N) for i,j in diags}
     for s in (-1,1) for k in range(N)]
def act(S,g):
    return tuple(sorted(g[x] for x in S))
def canonical(T):
    return min(act(T,g) for g in sym)
seeds=Counter(map(canonical,triang(0,N-1)))
assert sum(seeds.values())==132 and len(seeds)==12

def mul(F,G):
    H={}
    for x,c in F.items():
        for y,b in G.items():
            z=x+y; H[z]=H.get(z,0)+c*b
    return H

def ptolemy(T,reverse=False):
    ix=dict(zip(T,E))
    @lru_cache(None)
    def f(A):
        a,b=A
        if b-a in (1,N-1): return {0:1}
        if A in ix: return {ix[A]:1}
        i,j=next(D for D in (T[::-1] if reverse else T) if cross(A,D))
        H=mul(f(edge(a,i)),f(edge(b,j)))
        for x,c in mul(f(edge(a,j)),f(edge(b,i))).items(): H[x]=H.get(x,0)+c
        return {x-ix[i,j]:c for x,c in H.items()}
    return f

def row(F,x,j):
    v=list(unpack(x)); w=E[j]
    lo=min(unpack(y)[j] for y in F); hi=max(unpack(y)[j] for y in F)
    key=x-v[j]*w
    vals=[F.get(key+q*w,0) for q in range(lo,hi+1)]
    while not vals[0]: vals.pop(0); lo+=1
    while not vals[-1]: vals.pop()
    return lo,vals

# Independent Ptolemy reconstruction of the earlier strongest multifiber triple.
T=((0,2),(0,6),(2,5),(2,6),(3,5)); U=(1,4); V=(4,7)
f=ptolemy(T,reverse=True)
D,H=4,13
F={0:1}
for W,power in [(U,D),(V,H)]:
    for _ in range(power): F=mul(F,f(W))
target=(-4,-9,-2,-4,-17)
start,values=row(F,pack(target),2)
l,c,r=values[-2-start-1:-2-start+2]
assert (l,c,r)==(43758000,54116712,54943694)
print("A5 independently reconstructed: seed,powers,center",T,(U,D,V,H),target,
      "full x3 row start/values",start,values,
      "C^2-LR",c*c-l*r,"LR/C^2",str(Fraction(l*r,c*c)),flush=True)

# Check a closed formula for ALL x3 rows in that product's lowest x5 layer.
# With variables (a,b,z,w,y), the y-free numerator factors are
# (1+z)(a+b*z+w*z) for U, (1+z)(a+b*z+w) for V.
# B copies contribute b, K contribute w, and all the rest contribute a.
m=D+H; face={}
for K in range(m+1):
    for B in range(m-K+1):
        a=m-B-K
        for i in range(max(0,K-H),min(D,K)+1):
            t=comb(m-K,B)*comb(D,i)*comb(H,K-i)
            for s in range(m+1):
                key=pack((a-D,B-H,B+i+s-m,K-m,-m))
                face[key]=face.get(key,0)+t*comb(m,s)
assert face=={key:v for key,v in F.items() if unpack(key)[-1]==-m}
print("Lowest x5 face: formula agrees with Ptolemy for",comb(m+2,2),
      "x3 rows and",len(face),"nonzero coefficients",flush=True)
del F,face

stats=defaultdict(Counter)
maxima={}
orbitshapes=Counter()
instances=0
pairorbits=0

def scan(F,de,T,A,B,d,e):
    # The alternating vertex grading makes each nonzero-degree direction singleton.
    # In other directions, distinct contiguous components have distinct starts.
    count=stats[d+e]; count['products']+=1
    count['rows']+=len(F)*sum(x!=0 for x in de)
    nr,dr,witness=maxima.get(d+e,(0,1,None))
    tr=eq=0
    for j,u in enumerate(E):
        if de[j]: continue
        starts=set()
        for x,c in F.items():
            l=F.get(x-u)
            if l is None:
                key=x-((((x+offset)>>(10*j))&1023)*u)
                if key in starts:
                    print("GAP",T,A,B,d,e,j+1,unpack(x),row(F,x,j),flush=True)
                    raise SystemExit
                starts.add(key)
            else:
                r=F.get(x+u)
                if r is not None:
                    tr+=1; num=l*r; den=c*c
                    if num>den:
                        print("LC",T,A,B,d,e,j+1,unpack(x),(l,c,r),row(F,x,j),flush=True)
                        raise SystemExit
                    eq+=num==den
                    if num*dr>nr*den:
                        nr,dr,witness=num,den,(T,A,B,d,e,j+1,unpack(x),(l,c,r))
        count['rows']+=len(starts)
    count['triples']+=tr; count['equalities']+=eq
    maxima[d+e]=nr,dr,witness

for T,seed_size in sorted(seeds.items()):
    stab=[g for g in sym if act(T,g)==T]
    arcs={A:{D for D in T if cross(A,D)} for A in diags if A not in T}
    reps=set(); raw=0
    for (A,I),(B,J) in combinations(arcs.items(),2):
        if cross(A,B) or len(I&J)<2 or not I-J or not J-I: continue
        raw+=1
        reps.add(min(act((A,B),g) for g in stab))
    instances+=seed_size*raw; pairorbits+=len(reps)
    f=ptolemy(T)
    de=tuple(((-1)**i+(-1)**j)//2 for i,j in T)
    for A,B in sorted(reps):
        orbitshapes[len(arcs[A]&arcs[B])]+=1
        U,V=f(A),f(B)
        for W,arc in ((U,A),(V,B)):
            assert all(sum(x*y for x,y in zip(unpack(z),de))==
                       ((-1)**arc[0]+(-1)**arc[1])//2 for z in W)
            assert all(max(map(abs,unpack(z)))*degree_limit<511 for z in W)
        layer={1:mul(U,V)}
        for deg in range(2,degree_limit+1):
            for d,F in layer.items(): scan(F,de,T,A,B,d,deg-d)
            if deg==degree_limit: break
            nxt={}
            for d in range(1,deg+1):
                if d==1 or (d!=deg and len(V)<len(U)):
                    nxt[d]=mul(layer[d],V)
                else:
                    nxt[d]=mul(layer[d-1],U)
            layer=nxt
    print("seed orbit size / eligible pairs / pair reps",seed_size,raw,len(reps),flush=True)

print("A5 all-seed eligible labelled seed/pair instances",instances,
      "dihedral pair orbits",pairorbits,"by number of shared diagonals",dict(orbitshapes),
      "labelled seed/monomial instances through degree",degree_limit,instances*comb(degree_limit,2))
for deg in sorted(stats):
    a,b,w=maxima[deg]
    print("degree",deg,dict(stats[deg]),"max LR/C^2",str(Fraction(a,b)))
print("Overall counts",dict(sum(stats.values(),Counter())))
deg=max(maxima,key=lambda d:Fraction(*maxima[d][:2]))
a,b,w=maxima[deg]
print("Largest quotient and certificate",str(Fraction(a,b)),w,flush=True)
```
