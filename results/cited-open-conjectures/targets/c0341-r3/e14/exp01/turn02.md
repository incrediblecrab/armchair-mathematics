```python
from pathlib import Path
import sys
work=Path("/tmp/ico_strength_rgq87rfi")
sys.path.insert(0,str(work))
from ico import *
src=r'''
from ico import *
from pysat.solvers import Solver
import random

def induced():
    C=set()
    def dfs(P):
        for w in G[P[-1]]:
            if w<=P[0] or w in P: continue
            if any(G.has_edge(w,u) for u in P[1:-1]): continue
            Q=P+[w]
            if len(Q)>=3 and G.has_edge(w,P[0]):
                C.add(tuple(sorted(idx[tuple(sorted((u,v)))] for u,v in zip(Q,Q[1:]+Q[:1]))))
            elif len(Q)<7: dfs(Q)
    for v in G: dfs([v])
    return sorted(C,key=len)
C=induced()
def oddcost(vals):
    a,b=0,100
    for t in vals:
        x,y=2*t,9-2*t
        a,b=min(a+x,b+y),min(a+y,b+x)
    return b
def formula(base):
    # Nonforced nonunits have domain {2,3}; any three cost at least 9.
    cl=set()
    for I in C:
        V=[i for i in I if base[i]==2]
        if len(V)>2: continue
        f=[base[i] for i in I if base[i]!=2]
        for vals in it.product((2,3),repeat=len(V)):
            if oddcost(f+list(vals))<9:
                cl.add(tuple(i+1 if v==2 else -i-1 for i,v in zip(V,vals)))
    return list(cl)
def testprom(p):
    T=[i for i,x in enumerate(p) if x==3]
    valid=[]
    for n in range(1,len(T)+1):
        for J in it.combinations(T,n):
            a=list(p)
            for j in J: a[j]=4
            if og(a)==9: valid.append(J)
    return valid
def samples(s,limit=24):
    base=no3(s)
    if og(base)==9: yield base; return
    X=[i for i,v in enumerate(base) if v==2]
    with Solver(name='g4',bootstrap_with=formula(base)) as sol:
        for j in range(limit):
            sol.set_phases([-i-1 for i in X])
            if not sol.solve(): return
            pos=set(sol.get_model())
            p=tuple(3 if v==2 and i+1 in pos else v for i,v in enumerate(base))
            # Find an inclusion-minimal set of 3s, even under joint demotions.
            A={i for i in X if p[i]==3}
            for i in sorted(A):
                if i not in A: continue
                if sol.solve(assumptions=[-j-1 for j in (set(X)-A)|{i}]):
                    pos=set(sol.get_model())
                    A={j for j in A if j+1 in pos}
            p=tuple(3 if i in A else v for i,v in enumerate(base))
            assert og(p)==9
            yield p
            sol.add_clause([-i-1 for i in A])
def pmaskcount(s):
    occ=4095
    for u,v in edges(s): occ&=~((1<<u)|(1<<v))
    return len(masks(s))
'''
(work/"search.py").write_text(src)
from search import *
print("induced cycles length<=7",Counter(map(len,C)))
sizes={729:5,810:57,864:196,900:337,936:330,960:716,1000:136,1008:306,1024:174,1040:313,1120:13}
print("subsets of whole mask strata totaling 958:",
      [z for n in range(12) for z in it.combinations(sizes,n) if sum(sizes[t] for t in z)==958])
for d in (5,6):
    L=list(map(int,(work/f"reps{d}").read_text().split()))
    cnt=Counter(); by=Counter(); examples={}; rows=[]
    for s in L:
        best=None
        for p in samples(s):
            v=testprom(p)
            score=(len(v),p.count(3))
            if best is None or score<best[0]: best=(score,p)
            if not v: break
        if best is None:
            cnt["restricted-domain UNSAT"]+=1
            continue
        (n,t),p=best
        cnt[(t,n==0)]+=1
        by[pmaskcount(s),n==0]+=1
        txt=''.join(map(str,p))
        rows.append(f"{s} {txt} {n}")
        examples.setdefault((t,n==0),(s,txt,n))
    (work/f"search{d}").write_text('\n'.join(rows))
    print(d,"(# threes, no eligible nonempty promotion)",cnt,
          "breakdown by mask count",sorted(by.items()),"examples",examples,flush=True)
```
