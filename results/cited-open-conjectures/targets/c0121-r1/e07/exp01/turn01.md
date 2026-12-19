```python
from collections import Counter
from functools import cache
from fractions import Fraction
from itertools import product
from time import monotonic

# Direct Ptolemy baseline. Keys encode signed Laurent exponent vectors;
# multiplying by a monomial is integer addition, without modular reduction.
T = ((0,3),(3,6),(6,9),(0,9),(0,6),(0,2),(3,5),(6,8),(9,11))
U = tuple(256**i for i in range(9))
bias = 128*sum(U)
def coord(k,j):
    return ((k+bias) >> (8*j) & 255)-128
def vec(k):
    return tuple(coord(k,i) for i in range(9))
def arc(a,b):
    return tuple(sorted((a%12,b%12)))
def cross(ab,cd):
    a,b=ab; c,d=cd
    return a<c<b<d or c<a<d<b
def mul(A,B):
    C={}
    for x,c in A.items():
        for y,d in B.items():
            z=x+y
            C[z]=C.get(z,0)+c*d
    return C
@cache
def P(ab):
    a,b=ab
    if b-a in (1,11): return {0:1}
    if ab in T: return {U[T.index(ab)]:1}
    cd=next(t for t in T if cross(ab,t))
    c,d=cd
    A=mul(P(arc(a,c)),P(arc(b,d)))
    B=mul(P(arc(a,d)),P(arc(b,c)))
    for k,v in B.items(): A[k]=A.get(k,0)+v
    return {k-U[T.index(cd)]:v for k,v in A.items()}

def target(diag,mask):
    return ((1,4),(4,7),(7,10),(1,10),((1,7),(4,10))[diag])+tuple(
        arc(3*i+2,3*i+4) if mask>>i&1 else arc(3*i+1,3*i+3)
        for i in range(4))
g=(0,0,0,0,1,1,-1,1,-1)
for diag,mask in product(range(2),range(16)):
    A=target(diag,mask)
    assert len(set(A))==9 and not any(cross(a,b) for a,b in product(A,A))
    for a in A:
        assert len({sum(x*y for x,y in zip(vec(k),g)) for k in P(a)})==1

def screen(diag,mask,routes):
    A=target(diag,mask)
    a,b,c=routes
    powers=(1,a,1,b,c,1,1,1,1)
    factors=sorted((P(t) for t,m in zip(A,powers) for _ in range(m)),key=len)
    lo=[sum(min(coord(k,j) for k in f) for f in factors) for j in range(9)]
    hi=[sum(max(coord(k,j) for k in f) for f in factors) for j in range(9)]
    assert min(lo)>-128 and max(hi)<128
    F={0:1}
    for f in factors: F=mul(F,f)
    assert sum(F.values())==__import__('math').prod(sum(f.values()) for f in factors)
    stats=Counter(terms=len(F))
    best=None
    for j in range(4):
        step=U[j]; seen=set()
        for start in F:
            if start-step in F: continue
            q0=coord(start,j); key=start-q0*step
            if key in seen:
                row=[F.get(key+q*step,0) for q in range(lo[j],hi[j]+1)]
                return stats,best,("hole",A,powers,j,vec(key),lo[j],row)
            seen.add(key)
            row=[]; k=start
            while k in F:
                row.append(F[k]); k+=step
            stats["rows"]+=1
            stats["nonsingleton"]+=len(row)>1
            stats["triples"]+=max(0,len(row)-2)
            stats["maxlen"]=max(stats["maxlen"],len(row))
            mode=row.index(max(row))
            if any(row[t]>row[t+1] for t in range(mode)) or any(
                    row[t]<row[t+1] for t in range(mode,len(row)-1)):
                return stats,best,("nonunimodal",A,powers,j,vec(key),q0,row)
            for t in range(1,len(row)-1):
                n=row[t]**2; d=row[t-1]*row[t+1]
                if n<d:
                    return stats,best,("midpoint deficit",A,powers,j,vec(key),q0,row)
                if best is None or n*best[1]<best[0]*d:
                    best=(n,d,(diag,mask,routes,j,vec(key),q0,tuple(row),q0+t))
    return stats,best,None

# The first power grid is a full-expansion reference for subsequent
# kernel-fiber sampling. Include an all-distinct power triple up front.
start=monotonic()
cases=[(0,0,(1,2,4)),(1,0,(4,2,1))]
cases += [(d,m,(1,2,1)) for m,d in product(range(16),range(2))]
tot=Counter(); best=None; done=[]
for d,m,r in cases:
    if monotonic()-start>210: break
    s,br,fail=screen(d,m,r)
    if fail:
        print("FAIL",fail,flush=True)
        break
    longest=max(tot["maxlen"],s["maxlen"])
    tot.update(s); tot["maxlen"]=longest
    if br and (best is None or br[0]*best[1]<best[0]*br[1]): best=br
    done.append((d,m,r))
    if len(done)<=2:
        print("full expansion",done[-1],dict(s),flush=True)
print("passed cases",len(done),"last",done[-1:] or None,"totals",dict(tot))
if best: print("minimum ratio",Fraction(best[0],best[1]),"witness",best[2])
```
