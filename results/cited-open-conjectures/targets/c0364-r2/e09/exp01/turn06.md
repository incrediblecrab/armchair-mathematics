```python
from itertools import product
from collections import Counter, defaultdict
from functools import reduce
from fractions import Fraction
from math import gcd, lcm
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix, hstack

n=8
P=[(i,j) for i in range(9) for j in range(9-i)]
I=[p for p in P if min(*p,n-sum(p))>0]
V=((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
E={}; rh=[]
for p in P:
    ring=[(p[0]+x,p[1]+y) for x,y in V]
    for k,q in enumerate(ring[:3]):
        x,y=ring[k-1],ring[k+1]
        if all(t in P for t in (q,x,y)):
            E[p,q]=E[q,p]=len(rh)
            rh.append((p,q,x,y))
N=len(rh)
D=np.zeros((N,len(P)),dtype=np.int64)
A=np.zeros((2*len(I),N),dtype=np.int64)
eq=defaultdict(list)
for j,r in enumerate(rh):
    for p,s in zip(r,(1,1,-1,-1)): D[j,P.index(p)]+=s
def edges(p):
    return [E.get((p,(p[0]+u,p[1]+v))) for u,v in V]
for i,p in enumerate(I):
    L=edges(p)
    for k,j in enumerate(L):
        A[2*i:2*i+2,j]=V[k]
        a,b,c=1<<j,1<<L[(k+1)%6],(1<<L[(k+3)%6])|(1<<L[(k+4)%6])
        eq[a].append((b,c)); eq[b].append((a,c))
assert not (A@D).any()
def exactrank(rows):
    piv={}
    for r in rows:
        v={j:int(a) for j,a in enumerate(r) if a}
        while v:
            k=min(v)
            if k not in piv:
                g=reduce(gcd,v.values())
                piv[k]={j:a//g for j,a in v.items()}
                break
            w=piv[k]; a,b=v[k],w[k]
            g=gcd(a,b); a//=g; b//=g
            v={j:t for j in v.keys()|w.keys() if (t:=b*v.get(j,0)-a*w.get(j,0))}
    return len(piv)
assert exactrank(A)+exactrank(D)==N
R=D[:,[P.index(p) for p in I]].tolist()
paths=[[(t,0) for t in range(9)],[(8-t,t) for t in range(9)],[(0,8-t) for t in range(9)]]
bd=[[sum(1<<j for j in edges(p) if j is not None) for p in path[1:-1]] for path in paths]
def bits(s):
    while s:
        b=s&-s; s-=b
        yield b.bit_length()-1
def close(s):
    todo=s
    while todo:
        b=todo&-todo; todo-=b
        for a,c in eq[b]:
            if s&a:
                t=c&~s; todo|=t; s|=t
    return s
M=range(128); rev=[int(f'{m:07b}'[::-1],2) for m in M]
base=[[sum(e for j,e in enumerate(B) if not m>>j&1) for m in M] for B in bd]
cod=[]; top=[]; by=defaultdict(list)
for m in M:
    k=[0]+[j for j in range(1,8) if m>>(j-1)&1]+[8]
    L=[b-a for a,b in zip(k,k[1:])]
    cod.append(sum(v*(v-1)//2 for v in L)); top.append(max(L)); by[cod[-1]].append(m)
def canon(a,b,c):
    x,y,z=rev[a],rev[b],rev[c]
    return min((a,b,c),(b,c,a),(c,a,b),(z,y,x),(y,x,z),(x,z,y))
def forced(p):
    return close(base[0][p[0]]|base[1][p[1]]|base[2][p[2]])
def dim(s): return len(I)-exactrank(R[j] for j in bits(s))
def integral_multiple(x):
    L=[Fraction(float(v)).limit_denominator(10**5) for v in x]
    d=lcm(*(a.denominator for a in L))
    return np.array([int(a*d) for a in L],dtype=object)
def maximal_support(s):
    keep=list(bits(((1<<N)-1)^s)); k=len(keep)
    B=A[:,keep]; C=csc_matrix(B)
    # x=w+z, w>=0, 0<=z<=1. Homogeneity lets every possible
    # positive coordinate reach 1 simultaneously.
    res=linprog(np.r_[np.zeros(k),-np.ones(k)],A_eq=hstack((C,C),format="csc"),
                b_eq=np.zeros(len(A)),bounds=[(0,None)]*k+[(0,1)]*k,method='highs')
    assert res.success
    x=integral_multiple(res.x[:k]+res.x[k:])
    y=integral_multiple(-res.eqlin.marginals)
    r=y@B
    assert min(x)>=0 and not (B@x).any() and min(r)>=0
    assert all((u>0)==(v==0) for u,v in zip(x,r))
    return s|sum(1<<j for j,t in zip(keep,x) if t==0)
stats=Counter(); ex={}
for a,b in product(M,repeat=2):
    for c in by[18-cod[a]-cod[b]]:
        p=(a,b,c); q=canon(rev[a],rev[b],rev[c])
        if p!=canon(*p) or p>q or max(top[a]+top[b],top[a]+top[c],top[b]+top[c])>8: continue
        s=forced(p); d=dim(s)
        if d==3 or (p!=q and dim(forced(q))==3): continue
        z=maximal_support(s)
        lost=any(e&z==e for i,m in enumerate(p) for j,e in enumerate(bd[i]) if m>>j&1)
        key=(d,dim(z),lost)
        stats[key]+=1; ex.setdefault(key,(p,q,(z^s).bit_count()))
print("Ambiguous LR symmetry classes; (local kernel dim, exact generic fiber dim, lost positive gap):")
print(sorted(stats.items()),"total",sum(stats.values()))
print("Examples with number of additional forced zeros:",sorted(ex.items()))
print("Generic dimension applies at a Horn-strict boundary b: for a maximal-support boundary b0 of the same gap face, b-epsilon*b0 stays feasible for sufficiently small positive epsilon. Adding any hive for the difference to epsilon times a maximal-support hive realizes that support at b.")
```
