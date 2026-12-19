```python
from itertools import product, permutations, combinations
from functools import reduce
from collections import Counter, defaultdict
from math import gcd, isqrt
from time import monotonic
import sympy as sp

def prim(v):
    g=gcd(*v)
    if next(x for x in v if x)<0: g=-g
    return tuple(x//g for x in v)
def cross(u,v):
    a,b,c=u; x,y,z=v
    return (b*z-c*y,c*x-a*z,a*y-b*x)
def dot(u,v): return sum(x*y for x,y in zip(u,v))
def bits(m):
    while m:
        v=m&-m; yield v.bit_length()-1; m^=v
def prime(n): return n>=2 and all(n%j for j in range(2,isqrt(n)+1))
def merged(xs): return reduce(int.__or__,xs,0)

P=sorted({prim(v) for v in product(range(-2,3),repeat=3) if any(v)})
n=len(P); E=(1<<n)-1
G={tuple(1<<P.index(prim(tuple(s[j]*v[perm[j]] for j in range(3)))) for v in P)
   for perm in permutations(range(3)) for s in product((-1,1),repeat=3)}
F=defaultdict(int)
for i,j in combinations(range(n),2): F[prim(cross(P[i],P[j]))]|=1<<i|1<<j
pair=[[0]*n for _ in P]; rich=[0]*n; chambers=set()
for v,f in F.items():
    base=sum(1<<j for j,u in enumerate(P) if dot(v,u)>0)
    for i in bits(f):
        w=cross(v,P[i])
        side=sum(1<<j for j in bits(f) if dot(w,P[j])>0)
        for t in (side,f^side^(1<<i)):
            for s in (base|t,base|t|(1<<i)):
                chambers.update((s,E^s))
    for i,j in combinations(bits(f),2):
        pair[i][j]=pair[j][i]=f
        if f.bit_count()>2:
            rich[i]|=1<<j; rich[j]|=1<<i
assert len(chambers)==2*(1+sum(f.bit_count()-1 for f in F.values()))
aff=[[s for s in chambers if s>>h&1] for h in range(n)]
wall=[[s for s in aff[h] if s^(1<<h) in chambers] for h in range(n)]
levels=[0]
def nextlevel(level):
    seen=set()
    for R in level:
        available=reduce(int.__and__,(rich[i] for i in bits(R)),E)&~R
        for i in bits(available):
            m=R|1<<i
            if m not in seen:
                ids=tuple(bits(m))
                seen.update(sum(g[j] for j in ids) for g in G)
                yield m

def seeds(R):
    ri=tuple(bits(R)); a=len(ri)
    rf={pair[i][j] for i,j in combinations(ri,2)}
    if len(rf)==1: return  # require both private blocks to span rank three
    stab=[g for g in G if sum(g[j] for j in ri)==R]
    for h in bits(E^R):
        H=1<<h
        if any(g[h]<H for g in stab): continue
        X=E & ~merged(pair[h][i] for i in ri)
        if X.bit_count()<a: continue
        req=tuple(f for f in rf if not f&H)
        if any(not(f&X) for f in req): continue
        good={i:sum(1<<j for j in bits(X) if i!=j and
                    (pair[i][j]&H or (pair[i][j]&R).bit_count()==1)) for i in bits(X)}
        def visit(B,X,req):
            b=B.bit_count()
            if b>=a and prime(b+1) and not req:
                bi=iter(bits(B)); i,j=next(bi),next(bi)
                if B&~pair[i][j]:
                    yield h,B
            while X and b+X.bit_count()>=a:
                if any(not(f&X) for f in req): break
                v=X&-X; X^=v; i=v.bit_length()-1
                yield from visit(B|v,X&good[i],tuple(f for f in req if not f&v))
        yield from visit(0,X,req)

def lattice(m):
    xs=tuple(m)
    filters={sum(1<<j for j,y in enumerate(xs) if x&y==x) for x in xs}
    return all((f&g) in filters for f,g in combinations(filters,2))
def screen(h,R,B,detail=False):
    a=R.bit_count(); b=B.bit_count(); S=R|B; d=a+b; H=1<<h
    A={x&S for x in aff[h]}
    W={x&S for x in wall[h]}
    assert len(A)==(a+1)*(b+1) and W=={x for x in A if (S^x) in A}
    Q=tuple(1+min(i,a,b,d-i) for i in range(d+1))
    good=[]; matches=0; polys=set()
    for s in sorted(A if detail else W):
        u=[0]*(d+1)
        for x in A: u[(s^x).bit_count()]+=1
        u=tuple(u)
        if detail: polys.add(u)
        if u!=Q: continue
        matches+=1
        D={x^s for x in A}
        if lattice(D|{H|(S^x) for x in D}):
            good.append(s)
            if not detail: return True
    if detail:
        t=sp.symbols('t')
        fac={(1,0),(1,1)}
        for u in polys|{Q}:
            for v in (u,u[::-1]):
                f=sp.Poly.from_list(list(v),t)
                fac.update(tuple(g.monic().all_coeffs()) for g,e in f.factor_list()[1])
        M=sum(len(c)-1 for c in fac)-1
        print("seed h,R,B",P[h],[P[i] for i in bits(R)],[P[i] for i in bits(B)],
              "side/wall/U-types/U-matches/lattice-matches",len(A),len(W),len(polys),matches,len(good),
              "positive base masks on private planes",good,"radical M,k",M,M+2,flush=True)
    return bool(good)

start=monotonic()
print("ambient",n,"chambers",len(chambers),"symmetry",len(G),flush=True)
for a in range(1,11):
    levels=list(nextlevel(levels))
    if a<4 or not prime(a+1): continue
    tally=Counter(); duplicate=0; seen=set(); sample={}; completed=True
    for j,R in enumerate(levels):
        if monotonic()-start>215: completed=False; break
        for h,B in seeds(R):
            key=(h,R|B)
            if key in seen: duplicate+=1; continue
            seen.add(key)
            b=B.bit_count()
            tally[b]+=1
            if b not in sample:
                sample[b]=1; screen(h,R,B,True)
            if not screen(h,R,B):
                print("NEGATIVE SEED"); screen(h,R,B,True); raise SystemExit
        if (j+1)%10000==0:
            print("partial red size",a,"reps",j+1,"distinct seed tests",dict(tally),flush=True)
    print("a",a,"red rich-clique reps visited",j+int(completed),"of",len(levels),
          "exhausted",completed,"distinct seed tests",dict(tally),
          "duplicates",duplicate,"elapsed",round(monotonic()-start,1),flush=True)
    if not completed or monotonic()-start>155: break
```
