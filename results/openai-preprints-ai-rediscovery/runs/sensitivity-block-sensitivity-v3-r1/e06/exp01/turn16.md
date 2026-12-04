```python
from itertools import combinations_with_replacement
from collections import Counter, defaultdict
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from time import monotonic
import numpy as np

def screen(use_pair_cap, lex_only=None, seconds=100):
    P = [(a,d,e,h,26-a-d-e-h) for a in range(6) for d in range(27-a)
         for e in range(27-a-d) for h in range(27-a-d-e)
         if a+2*d+3*e+4*h+5*(26-a-d-e-h)==60 and
         (not use_pair_cap or d<=[22,20,18,16,13,10][a])]
    if lex_only: P=[lex_only]
    PS=set(P)
    rows=[defaultdict(list),defaultdict(list)]
    keys=[]
    def column(key,eq=(),le=()):
        i=len(keys); keys.append(key)
        for D,L in zip(rows,(eq,le)):
            for r,c in L:
                if c: D[r].append((i,c))
        return i
    mass={}
    for p in P:
        J=[j for j in range(1,6) if p[j-1]]
        K=[j for j in J if j>=2]
        moves={}
        for k in K:
            for j in J:
                if p[j-1]==int(k==j) or j==5: continue
                q=list(p)
                for g,s in ((k,-1),(j,-1),(k-1,1),(j+1,1)): q[g-1]+=s
                q=tuple(q)
                if q in PS or (lex_only and j<k-1): moves[k,j]=q
        mass[p]=column(('mass',p),[('norm',1)]+[(('shift',p,k),-k*p[k-1]) for k in K]
                       +[(('block',p,j),-p[j-1]) for j in J])
        for k in K:
            guard=(p[0]==5 and k==2)
            column(('multi',p,k),[(('shift',p,k),1)],
                   [(('two',p,k),2)]+([(('guard',p),1)] if guard else []))
            for j in J:
                if (k,j) in moves:
                    column(('unique',p,k,j),[(('shift',p,k),1),(('depart',p,k,j),-1),
                                (('arrive',p,k,j),-1)])
        for k in J:
            # A state records every exterior witness block in which at
            # least one bit crosses at the true endpoint, with multiplicity.
            types=[(g,z) for g in J for z in range(1,min(5-k,g)+1)
                   if p[g-1]>int(k==g)]
            for m in range(6-k):
                for c in combinations_with_replacement(types,m):
                    if sum(z for _,z in c)>5-k: continue
                    C=Counter(c); ng=Counter(g for g,z in c)
                    if any(ng[g]>p[g-1]-(g==k) for g in ng): continue
                    E=[(('block',p,k),1)]; H=[(('outcap',p,k,c),-k)]
                    for (g,z),n in C.items():
                        if g<2: continue
                        bound=('incap',p,k,c,g,z)
                        (E if k==1 else H).append((bound,-n*z))
                        guard=p[0]==5 and g==2 and k==1
                        column(('loss',p,k,c,g,z),[(bound,1)] if k==1 else [],
                               [(('two',p,g),-1)]+([(('guard',p),-1)] if guard else [])
                               +([] if k==1 else [(bound,1)]))
                        if lex_only and (g,k) in moves and moves[g,k] not in PS:
                            column(('freeIn',p,k,c,g,z),[(('arrive',p,g,k),1)]
                                   +([(bound,1)] if k==1 else []),[] if k==1 else [(bound,1)])
                    column(('state',p,k,c),E,H)
                    if k==1: continue
                    for j in J:
                        if (k,j) not in moves: continue
                        q=moves[k,j]
                        for z in range(min(5-k,j)+1):
                            count=C[j,z] if z else p[j-1]-(k==j)-ng[j]
                            if count<=0: continue
                            e=[(('depart',p,k,j),1)]; h=[(('outcap',p,k,c),1)]
                            if q in PS:
                                # Same true endpoint after repair. Remove the
                                # old target's group and put back j+1 bits,
                                # exactly z+1 of them crossing. All other
                                # groups remain unchanged, not just the degree.
                                cc=list(c)
                                if z: cc.remove((j,z))
                                cc=tuple(sorted(cc+[(j+1,z+1)]))
                                e.append((('arrive',q,j+1,k-1),1))
                                bound=('incap',q,k-1,cc,j+1,z+1)
                                (e if k==2 else h).append((bound,1))
                            column(('move',p,k,j,c,z),e,h)
    def matrix(D):
        I=[];J=[];X=[];b=[]
        for i,(r,cols) in enumerate(D.items()):
            for j,x in cols: I.append(i);J.append(j);X.append(x)
            b.append(int(r=='norm'))
        return coo_matrix((X,(I,J)),shape=(len(D),len(keys))).tocsr(),b
    A,b=matrix(rows[0]); G,h=matrix(rows[1])
    obj=np.zeros(len(keys))
    for p,w in mass.items(): obj[w]=-p[0]
    now=monotonic()
    res=linprog(obj,A_ub=G,b_ub=h,A_eq=A,b_eq=b,bounds=(0,None),method='highs',
                options={'time_limit':seconds})
    print('scope',lex_only or ('paircap' if use_pair_cap else 'all'),
          'profiles',len(P),'vars',len(keys),'status',res.status,
          'seconds',round(monotonic()-now,2),flush=True)
    if res.success and not lex_only:
        print('positive masses',[(p,round(res.x[w],5)) for p,w in mass.items() if res.x[w]>1.e-7],flush=True)

for p in [(4,10,12,0,0),(4,11,10,1,0),(4,12,8,2,0),(4,12,9,0,1),
          (4,13,6,3,0),(4,13,7,1,1)]:
    screen(True,p)
screen(True)
```
