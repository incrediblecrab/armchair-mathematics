```python
from itertools import combinations_with_replacement
from collections import Counter
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, hstack, csr_matrix

# No symmetry assumption on the function. Sample embeddings of marked
# faces into k disjoint minimal pairs. Condition the sensitivity cap at
# EACH corner of a square on its entire four-color pattern. A marked
# external direction extends the square to a cube with an 8-color pattern.
# This also records the probability that a whole shifted pair is dead.
def cube_test(k, S, R, sec):
    types = [(a,r) for a in range(3) for r in range(3-a) if a+r]
    faces = []
    for l in range(min(k,S)+1):
        for t in combinations_with_replacement(types,l):
            if sum(r for a,r in t)<=3 and sum(a+r for a,r in t)<=R:
                faces.append(((0,0),)*(k-l)+t)
    table = {}
    n = 0
    for F in faces:
        axes = [(j,h) for j,(a,r) in enumerate(F) for h in range(r)]
        dim = len(axes)
        pin = {}
        for c in range(1<<dim):
            v = [a for a,r in F]
            for t,(j,h) in enumerate(axes):
                v[j] += (c>>t)&1
            if sum(a!=0 for a in v)<=1:
                pin[c] = int(sum(v)==2)
        pats = {}
        for z in range(1<<(1<<dim)):
            if any(((z>>c)&1)!=y for c,y in pin.items()): continue
            if dim==3 and any(not ((z>>c)&1) and
                    all((z>>(c^(1<<t)))&1 for t in range(dim))
                    for c in range(8)): continue
            pats[z]=n
            n+=1
        table[F] = (axes,pats)
    rows,cols,data,b = [],[],[],[]
    def le(terms,rhs):
        j=len(b)
        for t,h in terms:
            if h:
                rows.append(j); cols.append(t); data.append(h)
        b.append(rhs)
    def eq(terms,rhs):
        le(terms,rhs); le([(j,-h) for j,h in terms],-rhs)
    for F,(axes,pats) in table.items():
        eq([(j,1) for j in pats.values()],1)
        dim=len(axes)
        if dim==3: continue
        nc=1<<dim
        cap = {}
        for z,j in pats.items():
            for c in range(nc):
                y=(z>>c)&1
                used=sum(((z>>(c^(1<<t)))&1)!=y for t in range(dim))
                cap[z,c]=[(j,used-(6 if y else 2))]
        seen=set()
        for i,(a,r) in enumerate(F):
            if not r:
                if a in seen: continue
                seen.add(a)
            for x,num in ((0,2-a-r),(1,a)):
                if not num: continue
                mult=num if r else num*F.count((a,0))
                tmp=list(F); tmp[i]=(a-x,r+1)
                perm=sorted(range(k),key=lambda j:tmp[j])
                G=tuple(tmp[j] for j in perm)
                if G not in table: continue
                axesG,pg=table[G]
                newpos=axesG.index((perm.index(i),r))
                pos=[axesG.index((perm.index(j),h)) for j,h in axes]
                corners=[(x<<newpos)+sum(((c>>t)&1)<<u for t,u in enumerate(pos))
                         for c in range(nc)]
                marginal={z:[] for z in pats}
                for u,j in pg.items():
                    z=sum(((u>>d)&1)<<c for c,d in enumerate(corners))
                    assert z in pats
                    marginal[z].append((j,1))
                    for c,d in enumerate(corners):
                        if ((u>>d)^(u>>(d^(1<<newpos))))&1:
                            cap[z,c].append((j,mult))
                for z,terms in marginal.items():
                    eq(terms+[(pats[z],-1)],0)
        for terms in cap.values(): le(terms,0)

    M=coo_matrix((data,(rows,cols)),shape=(len(b),n),dtype=np.int64).tocsr()
    # Relaxation slack detects infeasibility. Every exclusion and every
    # positive integer bound printed below is independently rounded and
    # checked by minimizing the dual linear form over [0,1]^n in integers.
    def audited(obj,offset,slack=False):
        A=hstack([M,csr_matrix(-np.ones((len(b),1)))],format='csr') if slack else M
        o=np.append(obj,1) if slack else obj
        bd=[(0,1)]*n+([(0,None)] if slack else [])
        res=linprog(o,A_ub=A,b_ub=b,bounds=bd,method='highs',
                    options={'time_limit':sec})
        if res.status!=0: return None
        den=10**8
        lam=[max(0,round(-x*den)) for x in res.ineqlin.marginals]
        # For infeasibility, test the original inequalities, not their
        # slack-augmented versions; no bound on sum(lam) is needed.
        wt=[int(x)*den for x in obj]
        low=offset*den
        for j,h in enumerate(lam):
            if h:
                low-=h*b[j]
                for t in range(M.indptr[j],M.indptr[j+1]):
                    wt[M.indices[t]]+=h*int(M.data[t])
        low+=sum(min(0,x) for x in wt)
        return -((-low)//den)
    zero=np.zeros(n,dtype=np.int64)
    sep=audited(zero,0,True)
    if sep is None or sep>0:
        return (n,len(b),'unknown' if sep is None else 'exact UNSAT')
    scale=2*k*(k-1)
    F=tuple(sorted(((0,0),)*(k-2)+((1,0),(2,0))))
    hit=zero.copy(); hit[table[F][1][1]]=-scale
    # At a true full-pair endpoint there are at most four exterior
    # sensitive coordinates. A dead shifted pair spends one such hit.
    D=tuple(sorted(((0,0),)*(k-2)+((1,0),(0,2))))
    dead=zero.copy(); dead[table[D][1][0]]=-scale
    return (n,len(b),'lower bound on pair-pair hits',audited(hit,scale),
            'upper bound on pair-pair dead incidences',
            (lambda u:None if u is None else -u)(audited(dead,0)))

start=monotonic()
excluded=set()
for S,R,sec in [(3,4,5),(4,5,8),(4,6,12),(5,7,18)]:
    for k in (13,12,11,10,9):
        if k in excluded or monotonic()-start>228: continue
        ans=cube_test(k,S,R,sec)
        print('pairs',k,'support/radius',S,R,ans,flush=True)
        if 'exact UNSAT' in ans: excluded.add(k)
```
