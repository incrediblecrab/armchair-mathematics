```python
from itertools import product, combinations_with_replacement
from functools import lru_cache
from math import comb
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

# In the six surviving pure-profile cases every column has negative
# degree <=7. Condition two columns to minus. The surviving rows have
# five pluses and either zero, one or two minuses. Pin ALL singleton
# minus sites H at once. If a pure row exists, its five pluses contain H.
# Bound the number of two-minus rows, retaining endpoint mark counts.
@lru_cache(None)
def C(n,k):
    return comb(int(n),int(k)) if 0 <= k <= n else 0

def upper(n,s,z):
    # n remaining coordinates, s singleton rows, z pure rows.
    if s>11 or (z and s>5): return -1
    G=(s,5-s if z else 0,n-(5 if z else s))
    # K(v) = number of singleton rows marking v plus. A site in H
    # additionally owns a singleton row with five outgoing plus marks.
    states=[(g,k) for g in range(3) if G[g] for k in range(s+1)
            if (k<s if g==0 else k<=5*s-C(s,2))]
    def positives(room):
        for a in range(min(5,room[0])+1):
            for b in range(min(5-a,room[1])+1):
                c=5-a-b
                if c<=room[2]: yield (a,b,c)
    sites=[]
    for g,k in states:
        if g:
            sites.append((g,k,(0,0,0)))
        else:
            for p in positives((s-1,G[1],G[2])):
                if k+p[0]>=s-1: sites.append((g,k,p))
    edges=[]
    for u,v in combinations_with_replacement(states,2):
        j=tuple(int(u[0]==g)+int(v[0]==g) for g in range(3))
        if any(a>b for a,b in zip(j,G)) or (z and j[2]==2): continue
        for p in positives(tuple(a-b for a,b in zip(G,j))):
            # Each singleton row either marks an endpoint or has its
            # singleton site in the five pluses of this edge.
            if u[1]+v[1]+p[0]>=s:
                edges.append((u,v,j,p))
    B=[]; b=[]; E=[]; e=[]
    def con(c,d,h,eq=False):
        X=E if eq else B; rhs=e if eq else b
        X.append([int(v) for v in c]+[int(v) for v in d]);rhs.append(h)
    zero=[0]*len(edges)
    for g in range(3):
        con([a==g for a,k,p in sites],zero,G[g],True)
        con([k*int(a==g)-p[g]*int(a==0) for a,k,p in sites],zero,0,True)
    for v in states:
        g,k=v
        mult=[int(u==v)+int(w==v) for u,w,j,p in edges]
        # At a singleton site h every incident double edge hy forces
        # y to be a plus of the row at h. No other literal can conflict.
        con([-(5 if g==0 else 7)*int((a,t)==v) for a,t,p in sites],mult,0)
        for h in range(3):
            degree=[m*(j[h]-int(h==g)) for m,(u,w,j,p) in zip(mult,edges)]
            if g==0:
                # A double H--H edge consumes a mutual arrow: each
                # singleton pair already uses at least one direction.
                cap=[(p[h]+k-(s-1) if h==0 else p[h])*int((a,t)==v)
                     for a,t,p in sites]
            elif h==0:
                # Distinct H-neighbors of v all mark v.
                cap=[k*int((a,t)==v) for a,t,p in sites]
            else: continue
            con([-x for x in cap],degree,0)
    # Conflict between two double rows: a plus in H can hit at most
    # five double edges. Outside H the original maximum degree is seven.
    for l in range(12,53):
        con([0]*len(sites),[l-5*p[0]-7*(p[1]+p[2]) for _,_,_,p in edges],C(l+1,2))
    con([0]*len(sites),[1]*len(edges),53)
    for layer in product(*(range(v+1) for v in G)):
        @lru_cache(None)
        def size(p,j):
            a=1
            for g in range(3): a*=C(G[g]-p[g]-j[g],layer[g]-j[g])
            return a
        L=size((0,0,0),(0,0,0))
        if z: L-=size((s,5-s,0),(0,0,0))
        col=[size(p,(1,0,0)) if a==0 else 0 for a,k,p in sites]
        row=[size(p,j) for _,_,j,p in edges]
        if any(col) or any(row): con(col,row,L)
    obj=[0]*len(sites)+[1]*len(edges)
    A=csr_matrix(np.array(B,dtype=np.int64)); F=csr_matrix(np.array(E,dtype=np.int64))
    res=linprog(-np.array(obj),A_ub=A,b_ub=b,A_eq=F,b_eq=e,bounds=(0,None),method="highs")
    if not res.success: return 53  # no exclusion without a certificate
    D=10**11
    y=[max(0,round(-D*v)) for v in res.ineqlin.marginals]
    w=[round(-D*v) for v in res.eqlin.marginals]
    # Check an integer weak-duality bound. Only use signed 64-bit dot
    # products if an absolute-sum bound proves they cannot overflow.
    cap=int(max(abs(A).sum(axis=0).A1))*max(y+[0])+int(max(abs(F).sum(axis=0).A1))*max(map(abs,w))
    if cap<2**62:
        dual=(A.T@np.array(y,dtype=np.int64)+F.T@np.array(w,dtype=np.int64)).tolist()
    else:
        dual=[sum(v*r[i] for v,r in zip(y,B) if v)+sum(v*r[i] for v,r in zip(w,E) if v)
              for i in range(len(obj))]
    gap=[D*c-v for c,v in zip(obj,dual)]
    value=sum(a*v for a,v in zip(b,y))+sum(a*v for a,v in zip(e,w))
    value+=n*max([0]+gap[:len(sites)])+53*max([0]+gap[len(sites):])
    return value//D

for n in [22,23,24,25]:
    for z in [0,1]:
        caps=[upper(n-2,s,z) for s in range(6 if z else 12)]
        print("original n",n,"pure",z,"upper on double rows by singleton count",caps,flush=True)
```
