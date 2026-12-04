```python
import itertools as it
import time
from collections import Counter
from fractions import Fraction
from math import lcm
import numpy as np
import networkx as nx
from scipy.optimize import linprog
from pysat.solvers import Solver

# With <=4 units, failure of the idle-color + complementary-cuts
# certificate forces a short, completely specified signed circuit.
# Condition on that circuit BEFORE asking for a common asymmetric measure.
start=time.monotonic()
G=nx.icosahedral_graph()
E=sorted(tuple(sorted(e)) for e in G.edges())
ix={e:i for i,e in enumerate(E)}
aut=np.array([[ix[tuple(sorted((f[u],f[v])))] for u,v in E]
              for f in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()])
cycles=[]
def dfs(s,path):
    for w in G[path[-1]]:
        if w==s and len(path)>=3 and path[1]<path[-1]:
            cycles.append(tuple(ix[tuple(sorted(e))] for e in zip(path,path[1:]+(s,))))
        elif w>s and w not in path:
            dfs(s,path+(w,))
for v in G: dfs(v,(v,))
cycles.sort(key=len)
B=((np.arange(4096)[None,:]>>np.arange(12)[:,None])&1).astype(np.int16)
S=1-2*B
D=np.array([B[i]^B[j] for i,j in E])
bylen={}
for h in range(3,13):
    cc=np.array([c for c in cycles if len(c)==h],dtype=np.int16)
    ps=np.array([[(z>>j)&1 for j in range(h)]
                 for z in range(1,1<<h) if z.bit_count()%2],dtype=np.int16)
    bylen[h]=(cc,ps)

def pat(n,b,l=()):
    if not n:
        if sum(l)%2: yield tuple((9-z)//2 if z%2 else z//2 for z in l)
        return
    for z in range(1,b-n+2): yield from pat(n-1,b-z,l+(z,))
def lit(e,p): return 4*e+p
base=[]
for e in range(30):
    ls=[lit(e,p) for p in (1,2,3,4)]
    base.append(ls)
    base.extend([-a,-b] for a,b in it.combinations(ls,2))
pats={h:list(pat(h,7)) for h in range(3,8)}
for c in cycles:
    if len(c)>7: break
    base.extend([-lit(e,p) for e,p in zip(c,s)] for s in pats[len(c)])

def core_reps(t):
    seen=set()
    for f in it.combinations(range(30),t):
        if f in seen: continue
        seen.update(tuple(sorted(a)) for a in aut[:,f].tolist())
        if any(set(c)<=set(f) for c in cycles if len(c)==3): continue
        yield f
def defects(f):
    ans=set()
    for c in cycles:
        if len(c)>len(f)+2: break
        ids=[e for e in c if e not in f]
        if len(ids)>2: continue
        for v in it.product(range(1,4),repeat=len(ids)):
            p=dict(zip(ids,v))
            for signs in it.product((0,1),repeat=len(ids)):
                odds=len(c)-len(ids)+sum(signs)
                if odds%2==0: continue
                cost=sum(8-2*p[e] if s else 2*p[e] for e,s in zip(ids,signs))
                if cost<6 and cost+odds>=9:
                    ans.add(tuple(sorted(p.items())))
    return sorted(ans)

def uniform(dom,F):
    lo=np.array([2*min(s) for s in dom],dtype=np.int64)
    od=np.array([9-2*max(s) for s in dom],dtype=np.int64)
    ids=np.flatnonzero(~np.any([B[E[e][0]]&B[E[e][1]] for e in F],axis=0))
    sd=S[:,ids];dd=D[:,ids]
    ones=np.ones(len(ids),dtype=np.int16)
    rows=[ones,*dd,*(1-dd)];rhs=[7,*lo,*od]
    keys=set()
    def sep(T,dc,den,exact):
        violations=[]
        for h,(cc,ps) in bylen.items():
            ec=dc[cc];oc=T-ec;el=lo[cc];ol=od[cc]
            tol=0 if exact else 1.e-7
            pos=((np.maximum(ec-el*den,oc-ol*den).sum(axis=1)-T+7*den>tol)
                &(np.maximum(ec,oc).sum(axis=1)-T-2*den>tol))
            small=cc[pos]
            for j in range(0,len(small),48):
                cs=small[j:j+48]
                el=lo[cs];ol=od[cs];ec=dc[cs];oc=T-ec
                ml=el.sum(axis=1)[:,None]+(ol-el)@ps.T
                cost=ec.sum(axis=1)[:,None]+(oc-ec)@ps.T-T
                viol=cost-(np.maximum(ml,9)-7)*den
                for u in np.flatnonzero(viol.max(axis=1)>tol):
                    v=int(np.argmax(viol[u]))
                    violations.append((float(viol[u,v]),tuple(cs[u]),tuple(ps[v]),
                                       max(9,int(ml[u,v]))-7))
        return sorted(violations,reverse=True)
    for itn in range(18):
        r=linprog(ones,A_eq=sd,b_eq=np.ones(12),A_ub=np.asarray(rows),b_ub=rhs,
                  bounds=(0,None),method="highs-ds")
        if not r.success:
            return False,None
        nz=np.flatnonzero(r.x>1.e-10)
        x=r.x[nz]
        add=sep(x.sum(),(dd[:,nz]*x).sum(axis=1),1,False)
        if not add:
            xs=[Fraction(float(z)).limit_denominator(100000) for z in x]
            den=lcm(*(q.denominator for q in xs))
            if den>10**12:return False,None
            v=np.array([int(q*den) for q in xs],dtype=np.int64)
            T=v.sum();dc=dd[:,nz]@v
            if (min(v)>=0 and all(sd[:,nz]@v==den) and T<=7*den
                and all(dc<=lo*den) and all(T-dc<=od*den) and not sep(T,dc,den,True)):
                return True,(den,[(int(i),int(a)) for i,a in zip(ids[nz],v)])
            return False,None
        for _,c,s,b in add[:80]:
            if (c,s) in keys:continue
            keys.add((c,s))
            row=-ones.copy()
            for e,h in zip(c,s):row+=(1-dd[e]) if h else dd[e]
            rows.append(row);rhs.append(b)
    return False,None

for t in (3,4):
    stats=Counter()
    descriptors=Counter()
    examples=[]
    for f in core_reps(t):
        if time.monotonic()-start>215:break
        stab=[a for a in aut if tuple(sorted(a[list(f)]))==f]
        defects0=defects(f)
        if not defects0:
            stats["no balanced defect"]+=1
            continue
        pats0={min(tuple(sorted((int(a[e]),p) for e,p in z)) for a in stab)
               for z in defects0}
        stats["skeletons with possible defect"]+=1
        passed=True
        with Solver(name="g4",bootstrap_with=base) as s:
            for e in range(30):s.add_clause([lit(e,4) if e in f else -lit(e,4)])
            for z in sorted(pats0):
                ass=[lit(e,p) for e,p in z]
                if not s.solve(assumptions=ass):
                    stats["ineligible pattern"]+=1
                    continue
                dom=[tuple(p for p in range(1,5) if s.solve(assumptions=ass+[lit(e,p)]))
                     for e in range(30)]
                yes,cert=uniform(dom,f)
                descriptors[(len(z),tuple(sorted(p for _,p in z)),yes)]+=1
                stats["certified conditioned pattern" if yes else "unresolved conditioned pattern"]+=1
                if not yes:passed=False
                if len(examples)<3:
                    examples.append((f,z,yes,cert))
        if passed:stats["all defect patterns certified"]+=1
    print("units",t,"exact positive results only",dict(stats),
          "pattern classes",dict(descriptors),"examples",examples,
          "seconds",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>215:break
```
