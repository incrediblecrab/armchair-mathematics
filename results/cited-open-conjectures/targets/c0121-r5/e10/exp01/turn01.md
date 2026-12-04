```python
from pathlib import Path
import tempfile, shutil
work = Path(tempfile.mkdtemp(prefix="nonagon_"))
src = r'''
from functools import cache
from itertools import combinations
from collections import Counter
import sympy as sp

N = 9
edge = lambda a,b: tuple(sorted((a,b)))
edges = set(edge(i,(i+1)%N) for i in range(N))
diags = tuple(e for e in combinations(range(N),2) if e not in edges)
def cross(e,f):
    a,b=e; c,d=f
    return a<c<b<d or c<a<d<b

@cache
def triang(a,b):
    if b-a<=1: return ((),)
    return tuple(tuple(sorted(L+R+tuple(e for e in ((a,k),(k,b)) if e not in edges)))
                 for k in range(a+1,b) for L in triang(a,k) for R in triang(k,b))
Ts = tuple(sorted(set(triang(0,8))))
assert len(Ts)==429 and all(len(T)==6 for T in Ts)
maps = [{e:edge((v+sign*e[0])%N,(v+sign*e[1])%N) for e in diags}
        for v in range(N) for sign in (1,-1)]
def images(T):
    return {tuple(sorted(m[e] for e in T)) for m in maps}
def ear_seed(T):
    return tuple(sorted(set(T)-{(0,7)}))+((0,7),)
reps=[]
seen=set()
for T in Ts:
    if T not in seen:
        orb=images(T)
        reps.append(ear_seed(min(U for U in orb if (0,7) in U)))
        seen.update(orb)
assert len(seen)==429

z=(0,)*6
unit=tuple(tuple(int(i==j) for i in range(6)) for j in range(6))
def mul(A,B):
    C=Counter()
    for a,v in A.items():
        for b,w in B.items():
            C[tuple(x+y for x,y in zip(a,b))]+=v*w
    return C
def chart(T):
    basis=dict(zip(T,unit))
    @cache
    def P(e):
        a,b=e
        if e in edges: return Counter({z:1})
        if e in basis: return Counter({basis[e]:1})
        c,d=next(t for t in (T[-1],)+T[:-1] if cross(e,t))
        A=mul(P(edge(a,c)),P(edge(b,d)))+mul(P(edge(a,d)),P(edge(b,c)))
        return Counter({tuple(x-y for x,y in zip(h,basis[c,d])):v for h,v in A.items()})
    for a,b,c,d in combinations(range(N),4):
        assert mul(P((a,c)),P((b,d)))==mul(P((a,b)),P((c,d)))+mul(P((a,d)),P((b,c)))
    for u in range(1,7):
        assert mul(P((0,7)),P((u,8)))==P((0,u))+P((u,7))
    return {e:P(e) for e in diags}
def height_chart(T):
    B=sp.zeros(6)
    for a,b,c in combinations(range(N),3):
        F=((a,b),(b,c),(a,c))
        if all(e in T or e in edges for e in F):
            for i,f in enumerate(F):
                g=F[(i+1)%3]
                if f in T and g in T:
                    j,k=T.index(f),T.index(g)
                    B[j,k]+=1; B[k,j]-=1
    assert abs(B.det())==1
    V=B.inv()
    vec=lambda h:tuple(map(int,V*sp.Matrix(h)))
    step=[vec(u) for u in unit]
    H={}; minima={}
    for e,A in chart(T).items():
        U={vec(h):w for h,w in A.items()}
        m=tuple(map(min,zip(*U)))
        H[e]={tuple(a-b for a,b in zip(u,m)):w for u,w in U.items()}
        minima[e]=m
        assert all(t in (0,1) for h in H[e] for t in h)
    return B,step,H,minima
def masks(T):
    E=[e for e in diags if e not in T]
    return E,[sum(1<<j for j,f in enumerate(E) if not cross(e,f) and j>=i)
              for i,e in enumerate(E)]
def counts(T,D=6):
    E,ok=masks(T)
    @cache
    def rec(mask,d):
        if not d: return 1
        s=1
        while mask:
            i=(mask&-mask).bit_length()-1
            s+=rec(mask&ok[i],d-1)
            mask^=1<<i
        return s
    return rec((1<<len(E))-1,D)
'''
(work/"nonagon.py").write_text(src)
import sys
sys.path.insert(0,str(work))
import nonagon as g
sizes=[]; stepmax=0; termmax=0
for T in g.reps:
    B,S,H,m=g.height_chart(T)
    sizes.append(g.counts(T))
    stepmax=max(stepmax,max(abs(v) for h in S for v in h))
    termmax=max(termmax,max(sum(A.values()) for A in H.values()))
print("work:",work,"compiler:",shutil.which("g++") or shutil.which("clang++"))
print("representatives:",len(sizes),"reduced baseline cases before seed-stabilizer quotient:",sum(sizes))
print("per seed:",sizes,"maximum absolute height step:",stepmax,"maximum chord at ones:",termmax)
print("All 126 Ptolemy identities and six ear identities verified for every representative.")
```
