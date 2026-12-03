```python
from tempfile import NamedTemporaryFile
from pathlib import Path
import runpy

src = r'''
from itertools import combinations
from functools import lru_cache
from collections import Counter
from fractions import Fraction
import random

def cross(A,B):
    a,b=A; c,d=B
    return a<c<b<d or c<a<d<b

def diagonals(N):
    return [(a,b) for a,b in combinations(range(N),2) if 1<b-a<N-1]

def path(T,A):
    a,b=A; N=len(T)+3
    def dist(i):
        u,v=T[i]
        if not a<u<b: u,v=v,u
        return (u-a)%N+(a-v)%N
    return tuple(sorted((i for i,D in enumerate(T) if cross(A,D)),key=dist))

def geometry(T):
    n=len(T); N=n+3; idx={a:i for i,a in enumerate(T)}
    B=[[0]*n for _ in T]; forks=[]
    for a,b,c in combinations(range(N),3):
        sides=((a,b),(b,c),(a,c))
        if not all(s in idx or s[1]-s[0] in (1,N-1) for s in sides): continue
        if all(s in idx for s in sides): forks.append(sum(1<<idx[s] for s in sides))
        for s,t in zip(sides,sides[1:]+sides[:1]):
            if s in idx and t in idx:
                i,j=idx[s],idx[t]; B[i][j]=1; B[j][i]=-1
    return B,forks

@lru_cache(None)
def bank(n):
    rng=random.Random(698511+n); N=n+3; allD=diagonals(N)
    best={}; seen=set()
    for iteration in range(220):
        verts=list(range(N)); seed=[]
        while len(verts)>3:
            k=(rng.choice((0,len(verts)-1)) if iteration%3==0 else rng.randrange(len(verts)))
            seed.append(tuple(sorted((verts[k-1],verts[(k+1)%len(verts)]))))
            verts.pop(k)
        T=tuple(sorted(seed))
        if T in seen: continue
        seen.add(T)
        B,forks=geometry(T)
        if len(forks)>2: continue
        ker=sum(1<<i for i,(a,b) in enumerate(T) if n%2 and (a-b)%2==0)
        arcs=[]
        for A in allD:
            P=path(T,A)
            if len(P)>=3: arcs.append((A,P,sum(1<<i for i in P)))
        for (A,P,I),(D,Q,J) in combinations(arcs,2):
            K=I&J; union=I|J; k=K.bit_count()
            if k<2 or I==K or J==K or ker&~union or cross(A,D): continue
            if any(F&union!=F for F in forks): continue
            cp=[i for i in P if (K>>i)&1]
            signs=[B[i][j] for i,j in zip(cp,cp[1:])]
            turns=sum(x!=y for x,y in zip(signs,signs[1:]))
            left,right=len(P)-k,len(Q)-k
            for style in (0,1):
                key=len(forks),style
                if style==0: score=(k,union.bit_count(),turns,min(left,right))
                else: score=(min(k,(n+1)//2),min(left,right),union.bit_count(),-abs(2*turns-len(signs)))
                if key not in best or score>best[key][0]:
                    best[key]=(score,(T,A,D))
    return list(dict.fromkeys(val[1] for key,val in sorted(best.items())))

SHIFT=10
def units(n): return [1<<(SHIFT*i) for i in range(n)]
def unpack(a,n):
    half=1<<(SHIFT-1); mask=2*half-1
    a+=half*sum(units(n))
    return tuple(((a>>(i*SHIFT))&mask)-half for i in range(n))
def mul(F,G):
    H={}
    for x,c in F.items():
        for y,d in G.items():
            z=x+y; H[z]=H.get(z,0)+c*d
    return H

def ptolemy(T):
    n=len(T); N=n+3; E=units(n); idx=dict(zip(T,E))
    @lru_cache(None)
    def f(A):
        a,b=A
        if b-a in (1,N-1): return {0:1}
        if A in idx: return {idx[A]:1}
        i,j=next(s for s in T if cross(A,s))
        g=lambda u,v:f(tuple(sorted((u,v))))
        H=mul(g(a,i),g(b,j)); G=mul(g(a,j),g(b,i))
        for k,v in G.items(): H[k]=H.get(k,0)+v
        return {k-idx[i,j]:v for k,v in H.items()}
    return f

def ideals(B,P,sign):
    E=units(len(B))
    col=[sum(B[i][j]*x for i,x in enumerate(E)) for j in P]
    states=[(0,0),(1,col[0])]
    for k,(i,j) in enumerate(zip(P,P[1:]),1):
        inc=sign*B[i][j]
        assert inc in (-1,1)
        states=[(t,x+t*col[k]) for s,x in states for t in (0,1) if inc*(t-s)>=0]
    return Counter(x for s,x in states)

def model(T,A,D):
    B,_=geometry(T); P,Q=path(T,A),path(T,D); f=ptolemy(T); U,V=f(A),f(D)
    for sign in (1,-1):
        G=[]
        for W,R in ((U,P),(V,Q)):
            H=ideals(B,R,sign); g=min(W)-min(H)
            if {k+g:v for k,v in H.items()}!=W: break
            G.append(g)
        if len(G)==2: return B,P,Q,sign,G,U,V
    raise AssertionError(('height orientation',T,A,D))

def scan(F,n):
    E=units(n); off=(1<<(SHIFT-1))*sum(E); mask=(1<<SHIFT)-1
    rows=triples=0; best=(0,1); witness=None
    for j,w in enumerate(E):
        starts=0; keys=set()
        for x,c in F.items():
            digit=((x+off)>>(j*SHIFT))&mask
            keys.add(x-digit*w)
            l=F.get(x-w,0)
            if not l: starts+=1; continue
            r=F.get(x+w,0)
            if not r: continue
            triples+=1; num=l*r; den=c*c
            if num*best[1]>den*best[0]: best=(num,den); witness=(j,unpack(x,n),(l,c,r))
            if num>den: return ('FAIL-LC',j,unpack(x,n),(l,c,r))
        if starts!=len(keys):
            groups={}
            for x in F:
                digit=((x+off)>>(j*SHIFT))&mask
                groups.setdefault(x-digit*w,[]).append(digit)
            for key,ds in groups.items():
                if max(ds)-min(ds)+1!=len(ds):
                    p=min(ds)
                    return ('FAIL-GAP',j,unpack(key+p*w,n),[F.get(key+t*w,0) for t in range(p,max(ds)+1)])
        rows+=len(keys)
    return rows,triples,Fraction(*best),witness
'''
with NamedTemporaryFile(mode="w",suffix=".py",prefix="overlap_heights_",dir=".",delete=False) as out:
    out.write(src)
    name=str(Path(out.name).resolve())
print("MODULE",name,flush=True)
m=runpy.run_path(name)
for n in range(5,12):
    cases=m["bank"](n)
    totals=[0,0,0]; maxrat=0; witness=None; shapes=[]
    for T,A,D in cases:
        B,P,Q,sg,G,U,V=m["model"](T,A,D)
        shapes.append((len(m["geometry"](T)[1]),len(set(P)&set(Q)),len(set(P)-set(Q)),len(set(Q)-set(P))))
        UV=m["mul"](U,V)
        powers=[(1,1,UV)]
        for a,b,W in [(2,1,U),(1,2,V)]:
            if len(UV)*len(W)<=600000: powers.append((a,b,m["mul"](UV,W)))
        for a,b,F in powers:
            result=m["scan"](F,n)
            if isinstance(result[0],str):
                print("HIT",n,T,A,D,a,b,result,flush=True); raise SystemExit
            s,t,r,w=result
            totals[0]+=1; totals[1]+=s; totals[2]+=t
            if r>maxrat: maxrat=r; witness=(T,A,D,a,b,w)
    print("A",n,"(forks,overlap,U-only,V-only)",shapes,
          "(products,all nonempty slices,positive triples)",totals,
          "max LR/C^2",str(maxrat),"witness",witness,flush=True)
```
