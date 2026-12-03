```python
from itertools import combinations_with_replacement, permutations
from collections import Counter, defaultdict
from functools import reduce, lru_cache
from fractions import Fraction
from math import gcd, lcm
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix, hstack

P=[(i,j) for i in range(9) for j in range(9-i)]
I=[p for p in P if min(*p,8-sum(p))>0]
V=((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
E={}; rh=[]
for p in P:
    ring=[(p[0]+x,p[1]+y) for x,y in V]
    for k,q in enumerate(ring[:3]):
        x,y=ring[k-1],ring[k+1]
        if all(t in P for t in (q,x,y)):
            E[p,q]=E[q,p]=len(rh)
            rh.append((p,q,x,y))
N=len(rh); ALL=(1<<N)-1
def edges(p): return [E.get((p,(p[0]+x,p[1]+y))) for x,y in V]
paths=[[(t,0) for t in range(9)],[(8-t,t) for t in range(9)],[(0,8-t) for t in range(9)]]
bd=[[sum(1<<j for j in edges(p) if j is not None) for p in path[1:-1]] for path in paths]
A=np.zeros((42,N),dtype=np.int64)
adj=defaultdict(list)
for i,p in enumerate(I):
    es=edges(p)
    for k,j in enumerate(es):
        A[2*i:2*i+2,j]=V[k]
        a,b,c=1<<j,1<<es[(k+1)%6],(1<<es[(k+3)%6])|(1<<es[(k+4)%6])
        adj[a].append((b,c)); adj[b].append((a,c))
def bits(s):
    while s:
        b=s&-s; s-=b
        yield b.bit_length()-1
def close(s):
    todo=s
    while todo:
        b=todo&-todo; todo-=b
        for a,c in adj[b]:
            if s&a:
                t=c&~s; s|=t; todo|=t
    return s
base=[[close(sum(e for j,e in enumerate(B) if not m>>j&1)) for m in range(128)] for B in bd]
def rows(points):
    J={p:j for j,p in enumerate(points)}
    Q=[{J[p]:v for p,v in zip(r,(1,1,-1,-1)) if p in J} for r in rh]
    return Q,[sum(1<<j for j in v) for v in Q]
T,TB=rows(P); D,DB=rows(I)
def rank2(s,B):
    piv={}
    for i in bits(s):
        x=B[i]
        while x:
            k=x.bit_length()
            if k not in piv:
                piv[k]=x; break
            x^=piv[k]
    return len(piv)
def rankq(s,Q):
    piv={}
    for i in bits(s):
        v=Q[i].copy()
        while v:
            k=min(v)
            if k not in piv:
                g=reduce(gcd,v.values())
                piv[k]={i:a//g for i,a in v.items()}
                break
            w=piv[k]; a,b=v[k],w[k]; g=gcd(a,b); a//=g; b//=g
            v={i:x for i in v.keys()|w.keys() if (x:=b*v.get(i,0)-a*w.get(i,0))}
    return len(piv)
def integerize(x):
    y=[Fraction(float(v)).limit_denominator(10**5) for v in x]
    g=lcm(*(q.denominator for q in y))
    return np.array([int(q*g) for q in y],dtype=object)
@lru_cache(1024)
def maximal(s):
    J=list(bits(ALL^s)); k=len(J)
    if not k: return s
    B=A[:,J]; C=csc_matrix(B)
    res=linprog(np.r_[np.zeros(k),-np.ones(k)],A_eq=hstack((C,C),format="csc"),
                b_eq=np.zeros(42),bounds=[(0,None)]*k+[(0,1)]*k,method="highs")
    assert res.success
    x=integerize(res.x[:k]+res.x[k:])
    r=integerize(-res.eqlin.marginals)@B
    assert min(x)>=0 and not (B@x).any() and min(r)>=0
    assert all((u>0)==(v==0) for u,v in zip(x,r))
    return s|sum(1<<j for j,u in zip(J,x) if u==0)

rev=[int(f'{m:07b}'[::-1],2) for m in range(128)]
cod=[]
for m in range(128):
    cuts=[0]+[j for j in range(1,8) if m>>(j-1)&1]+[8]
    cod.append(sum((b-a)*(b-a-1)//2 for a,b in zip(cuts,cuts[1:])))
def code(a,b,c): return a|(b<<7)|(c<<14)
def orbit(p):
    return {code(*q) for r in (p,tuple(rev[x] for x in p)) for q in permutations(r)}
order=defaultdict(list)
for p in combinations_with_replacement(range(128),3):
    if p>tuple(sorted(rev[m] for m in p)): continue
    cs=sum(cod[m] for m in p)
    if cs<18: order[sum(m.bit_count() for m in p)].append((cs,p))

# high[w] certifies one feasible rational boundary supported on a subset
# of the gaps w, with at least four independent fixed-boundary directions.
# It gives the same lower bound at any Horn-strict boundary allowing w:
# subtract a sufficiently small multiple of the witness boundary, then add
# back its fiber. LR symmetries preserve fiber dimension by Ehrhart degree.
high=bytearray(1<<21); stats=Counter(); bycod=defaultdict(Counter)
exceptions=[]; start=monotonic(); lp=0; last=start
for k,patterns in sorted(order.items()):
    for cs,p in patterns:
        a,b,c=p; w=code(*p)
        if any(high[w^(1<<j)] for j in bits(w)):
            reason=">=4 by inclusion"
        else:
            s=close(base[0][a]|base[1][b]|base[2][c])
            ri=rankq(s,D)
            rt2=rank2(s,TB)
            if ri>=19: reason="<=2 by equalities"
            elif rt2-ri>21-k: reason="deficient boundary projection"
            else:
                z=maximal(s); lp+=1
                ri=ri if z==s else rankq(z,D)
                if ri<=17: reason=">=4 by maximal support"
                elif ri>=19: reason="<=2 by maximal support"
                elif rankq(z,T)-ri>21-k: reason="deficient boundary projection"
                elif any(e&z==e for m,B in zip(p,bd) for j,e in enumerate(B) if m>>j&1):
                    reason="lost positive gap"
                else:
                    reason="dimension 3 and full projection"
                    exceptions.append((cs,p))
        stats[reason]+=1; bycod[cs][reason]+=1
        if reason.startswith(">=4"):
            for v in orbit(p): high[v]=1
    if monotonic()-last>12:
        print("through",k,"positive gaps:",sum(stats.values()),"classes,",lp,"support calls",flush=True)
        last=monotonic()
print("nominal codimension <18, all classes:",sum(stats.values()),"exact classifications",dict(stats))
print("by nominal codimension:",[(cs,dict(v)) for cs,v in sorted(bycod.items())])
print("additional full-projection dimension-three patterns:",len(exceptions),exceptions[:100])
print("LP faces checked with exact primal and dual certificates:",maximal.cache_info().misses,"seconds",round(monotonic()-start,1))
```
