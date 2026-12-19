```python
import itertools as it
import time
from collections import Counter
from fractions import Fraction
from math import lcm
import numpy as np
import networkx as nx
from scipy.optimize import linprog

# Seek one fractional certificate for an ENTIRE unit skeleton. Split a
# seven-color measure into an asymmetric part x and balanced complementary
# cuts of mass 7-sum(x). The latter exist on a planar core iff their edge
# intervals satisfy the signed cycle inequalities. For a cycle with an odd
# set of odd routes, let h_m count route disagreements of cut m. Its exact
# residual inequality is sum_m (h_m-1)x_m <= original route length - 7.
# A uniform lower bound for that length is max(9, sum of individual minima).
start=time.monotonic()
G=nx.icosahedral_graph()
E=sorted(tuple(sorted(e)) for e in G.edges())
ei={e:i for i,e in enumerate(E)}
auts=[[ei[tuple(sorted((f[u],f[v])))] for u,v in E]
      for f in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
def canonical(F):
    return min(tuple(sorted(a[e] for e in F)) for a in auts)
cy=[]
def walk(s,path):
    for w in G[path[-1]]:
        if w==s and len(path)>=3 and path[1]<path[-1]:
            cy.append(tuple(ei[tuple(sorted(e))] for e in zip(path,path[1:]+(s,))))
        elif w>s and w not in path:
            walk(s,path+(w,))
for v in G:
    walk(v,(v,))
cy.sort(key=len)
B=((np.arange(4096)[None,:]>>np.arange(12)[:,None])&1).astype(np.int16)
S=1-2*B
D=np.array([B[i]^B[j] for i,j in E])
bylen={}
for h in range(3,13):
    cc=np.array([a for a in cy if len(a)==h],dtype=np.int16)
    parity=np.array([[(z>>j)&1 for j in range(h)]
                     for z in range(1,1<<h) if z.bit_count()%2],dtype=np.int16)
    bylen[h]=(cc,parity)
# Only cycle orientations potentially close at x=empty are needed to
# detect a balanced obstruction: adjusted cost <=2 before rescaling.
def obstructions(F):
    fs=set(F)
    for c in cy:
        if len(c)>len(F)+2:break
        other=[e for e in c if e not in fs]
        if len(other)>2:continue
        for orient in it.product((0,1),repeat=len(other)):
            h=len(c)-len(other)+sum(orient)
            # Unfixed nonunits have minimum even/odd lengths 2/3.
            low=len(c)-len(other)+sum(2+a for a in orient)
            if h%2 and max(9,low)-h<6:
                return True
    return False

def universal(F,limit=20):
    fs=set(F)
    lo=np.array([8 if e in fs else 2 for e in range(30)],dtype=int)
    odd=np.array([1 if e in fs else 3 for e in range(30)],dtype=int)
    active=set()
    # Unit edges must be disjoint in every positive-mass mask.
    ids=np.flatnonzero(~np.any(np.array([B[E[e][0]]&B[E[e][1]] for e in F]),axis=0))
    sd=S[:,ids];dd=D[:,ids]
    ones=np.ones(len(ids),dtype=np.int16)
    rows=[ones,*dd,*(1-dd)]
    rhs=[7,*lo,*odd]
    # Precompute only the length/orientation patterns that could bind:
    # all columns satisfy h_m<=h, and the LP minimizes their total mass.
    def separate(total,dc,den,exact=False):
        ans=[]
        for h,(cc,ps) in bylen.items():
            ec=dc[cc]; oc=total-ec
            el=lo[cc];ol=odd[cc]
            # Derive a cycle-wide upper bound on the violation before
            # iterating its orientations; both bounds must be positive.
            poss=((np.maximum(ec-el*den,oc-ol*den).sum(axis=1)-total+7*den>0)
                  &(np.maximum(ec,oc).sum(axis=1)-total>2*den))
            subset=cc[poss]
            for batch in range(0,len(subset),80):
                cs=subset[batch:batch+80]
                el=lo[cs];ol=odd[cs];ec=dc[cs];oc=total-ec
                ml=el.sum(axis=1)[:,None]+(ol-el)@ps.T
                cost=ec.sum(axis=1)[:,None]+(oc-ec)@ps.T-total
                viol=cost-(np.maximum(ml,9)-7)*den
                tol=0 if exact else 1.e-7
                for j in np.flatnonzero(viol.max(axis=1)>tol):
                    a=int(np.argmax(viol[j]))
                    ans.append((float(viol[j,a]),tuple(map(int,cs[j])),
                                tuple(map(int,ps[a])),max(9,int(ml[j,a]))-7))
        ans.sort(reverse=True)
        return ans
    for z in range(limit):
        lp=linprog(ones,A_ub=np.array(rows),b_ub=rhs,A_eq=sd,b_eq=np.ones(12),
                   bounds=(0,None),method="highs-ds")
        if not lp.success:
            return ("uniform relaxation infeasible",z,len(active))
        mass=lp.x
        non=np.flatnonzero(mass>1e-10)
        total=mass[non].sum()
        dc=(dd[:,non]*mass[non]).sum(axis=1)
        add=separate(total,dc,1)
        if not add:
            x=[Fraction(float(mass[j])).limit_denominator(10**6) for j in non]
            den=lcm(*(q.denominator for q in x))
            if den*100>=2**60:return ("denominator too large",z,den)
            v=np.array([int(q*den) for q in x],dtype=np.int64)
            assert min(v)>=0 and all(sd[:,non]@v==den)
            dc=dd[:,non]@v
            assert np.all(dc<=lo*den) and np.all(v.sum()-dc<=odd*den) and v.sum()<=7*den
            assert not separate(v.sum(),dc,den,True)
            return ("exact universal certificate",Fraction(int(v.sum()),den),len(x),z)
        for violation,c,ps,b in add[:70]:
            if (c,ps) in active:continue
            active.add((c,ps))
            row=-ones.copy()
            for e,p in zip(c,ps):
                row+=(1-dd[e]) if p else dd[e]
            rows.append(row);rhs.append(b)
    return ("iteration limit",limit,len(active))
for t in (3,4,5):
    reps=sorted({canonical(f) for f in it.combinations(range(30),t)}) if t<5 else []
    if t==5:
        rng=np.random.default_rng(152)
        reps=sorted({canonical(tuple(rng.choice(30,5,replace=False))) for _ in range(1000)})
    todo=[f for f in reps if obstructions(f) and not any(set(c)<=set(f) for c in cy[:20])]
    print("unit count",t,"skeletons considered",len(reps),
          "possible balanced obstructions, excluding unit triangles",len(todo),flush=True)
    stats=Counter()
    for f in todo:
        if time.monotonic()-start>228:break
        result=universal(f)
        stats[result[0]]+=1
        if stats[result[0]]<=3:
            print("F",f,result,"elapsed",round(time.monotonic()-start,1),flush=True)
    print("tested",dict(stats),flush=True)
    if time.monotonic()-start>228:break
```
