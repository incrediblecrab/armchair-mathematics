```python
from itertools import combinations
from collections import Counter, defaultdict
from functools import lru_cache
from math import comb
from fractions import Fraction

def edge(i,j): return tuple(sorted((i%9,j%9)))
def cross(e,f):
    i,j=e; k,l=f
    return i<k<j<l or k<i<l<j
seed=((0,3),(3,6),(0,6),(0,2),(3,5),(6,8))
wing=[edge(3*i+1,3*i+3) for i in range(3)]
walk={edge(3*i+2-l,3*((i+1)%3)+2-r):(i,l,r)
      for i in range(3) for l in (0,1) for r in (0,1)}
D=sorted(set(walk)|set(wing))
C=[c for c in combinations(D,6) if all(not cross(e,f) for e,f in combinations(c,2))]
subs={s for n in range(3,7) for s in combinations(D,n)
      if all(not cross(e,f) for e,f in combinations(s,2))
      and {walk[e][0] for e in s if e in walk}==set(range(3))}
def kinds(s):
    out=[]
    for i in range(3):
        L={l for e in s if e in walk for g,l,r in [walk[e]] if g==i}
        R={r for e in s if e in walk for g,l,r in [walk[e]] if (g+1)%3==i}
        assert L and R and (L=={0} or R=={1})
        assert wing[i] not in s or (L,R)==({1},{1})
        out.append("F" if L=={1} and R=={1} else
                   "N" if L=={0} and R=={0} else
                   "R" if L=={0} else "L")
    return ''.join(out)

def rot(s,k): return tuple(sorted(edge(a+3*k,b+3*k) for a,b in s))
def canonical(s): return min(rot(s,k) for k in range(3))
def easy(s,j):
    k=kinds(s)
    if k[j] in "FN": return "constant opportunities"
    if all(k[i]!="L" for i in range(3) if i!=j): return "force only right zeros"
    return "remaining"
print("All-turn supports:", len(subs), "central directions:",Counter(easy(s,j) for s in subs for j in range(3)))
print("Wing-pattern orbits (F=all,N=none,R=only right,L=all right and partial left):",
      sorted(Counter(min(k[i:]+k[:i] for i in range(3)) for s in subs for k in [kinds(s)]).items()))
maximal=[s for s in subs if not any(tuple(sorted((*s,e))) in subs for e in set(D)-set(s))]
reps=sorted({canonical(s) for s in maximal})
print("Maximal noninitial supports up to rotation:",len(reps),
      [(tuple(''.join(map(str,e)) for e in s),kinds(s)) for s in reps])

# Independently count endpoint tables. Within a factor of multiplicity m,
# z,s,t = length-0, length-1, length-2 counts. Its labeled tables have
# multiplicity m!/(z!s!t!); left and right marks may be selected independently.
B=64
U=[B**i for i in range(6)]
def unpack(u): return tuple(u//d%B for d in U)
@lru_cache(None)
def tables(e,m):
    if e in wing: return {k*U[wing.index(e)]:comb(m,k) for k in range(m+1)}
    i,l,r=walk[e]; j=(i+1)%3; k=(i+2)%3
    T=defaultdict(int)
    for z in range(m+1):
        for t in range(m-z+1):
            s=m-t-z
            v=comb(m,z)*comb(m-z,t)
            b=z*U[i]+s*U[k]+t*U[j]+(s+t)*U[3+j]+t*U[3+i]
            for h in range(l*(s+z)+1):
                for f in range(r*z+1):
                    T[b+h*U[i]+f*U[j]]+=v*comb(l*(s+z),h)*comb(r*z,f)
    return dict(T)
def product(s,p):
    assert 2*sum(p)+2<B
    P={0:1}
    for T in sorted((tables(e,m) for e,m in zip(s,p)),key=len):
        Q=defaultdict(int)
        for v,c in T.items():
            for u,b in P.items(): Q[u+v]+=b*c
        P=dict(Q)
    return P
def den(s,p):
    return tuple(sum(m for e,m in zip(s,p) if cross(e,f)) for f in seed)
def check(s,p):
    P=product(s,p); d=den(s,p)
    totals=Counter(); best={}
    for j in range(6):
        label=easy(s,j) if j<3 else "outer"
        h=U[j]
        for u,L in P.items():
            R=P.get(u+2*h)
            if R is None: continue
            M=P.get(u+h,0); n,b=M*M,L*R
            totals[label]+=1
            if label not in best or n*best[label][1]<b*best[label][0]:
                center=tuple(v-w for v,w in zip(unpack(u+h),d))
                best[label]=(n,b,s,p,j,center,(L,M,R))
            if n<b:
                print("VIOLATION; ordered seed",seed,"support, powers, direction, Laurent center, triple",best[label][2:],flush=True)
                raise SystemExit
    return totals,best

total=Counter(); best={}; checked=0
for s in reps:
    if "L" not in kinds(s): continue
    for scheme in (0,1,2):
        p=tuple((2 if scheme==0 else (1+(i+scheme)%3 if scheme==1 else
                    (5 if e in walk and walk[e][1:] == (1,1) else 1+(i%2))))
                for i,e in enumerate(s))
        if sum(p)<9: p=(p[0]+9-sum(p),*p[1:])
        t,b=check(s,p); total.update(t); checked+=1
        for k,v in b.items():
            if k not in best or v[0]*best[k][1]<best[k][0]*v[1]: best[k]=v
print("Exact endpoint-table products:",checked,"positive-endpoint triples:",dict(total))
for k,v in sorted(best.items()):
    print(k,"min ratio",Fraction(v[0],v[1]),"support,powers,direction,center,(L,M,R)",v[2:])
```
