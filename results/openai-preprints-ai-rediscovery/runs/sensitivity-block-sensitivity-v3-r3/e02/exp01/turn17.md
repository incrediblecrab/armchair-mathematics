```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations_with_replacement
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# Track the Pareto frontier by number of singletons instead of choosing one
# linear utility. If no (H+1)-pack has >= p+1 singleton blocks, consider
# an n-pack with p singletons, n>H. A pair direction having NO singleton
# blocker must have at least n-H+1 blockers: shorten the pair, repair one
# blocker using the freed coordinate, drop the others. The new pack has
# p+1 singleton blocks. This also applies if some repaired blocks are not
# inclusion-minimal. For p=s such a direction is impossible outright.
#
# Optimize total size then lexicographic small-block counts AMONG n-packs
# with at least p singletons. When n>H these have exactly p singletons.
# No-blocker moves and unique-blocker moves into blocks >= donor size
# remain forbidden. Consecutive-size exchanges are reversible.
start=monotonic()

@lru_cache(None)
def hists(k,c):
    if not k: return [()]
    return [(v,)+h for v in range(c+1) for h in hists(k-1,c-v)]

def lp(s,p,n,H):
    eq,ub={},{}
    rhs={}
    bounds=[]
    def var(upper):
        bounds.append(upper)
        return len(bounds)-1
    def add(rows,key,j,t):
        if t: rows.setdefault(key,Counter())[j]+=t

    for a in range(1,s+1):
        for h in hists(s,s-a):
            if h[0]>p-(a==1): continue
            for r in range((a if a>=2 else 0)+1):
                for z in range((h[a] if a<s else 0)+1):
                    j=var(p if a==1 else n-p)
                    add(eq,'size',j,1)
                    if a==1: add(eq,'p',j,1)
                    if a>=2:
                        add(eq,('coord',a),j,-a)
                        add(eq,('unique',a),j,-r)
                    if a<s: add(eq,('rev',a+1),j,-z)
                    for k in range(2,s+1): add(ub,('used',k,a),j,-h[k-1])
                    for k,m,forward in ((a,r,True),(a+1,z,False)):
                        if not m: continue
                        group=(k,sum(h)-int(not forward),
                               tuple(h[b-1] for b in range(1,s+1) if b not in (k,k-1)))
                        add(eq,('flow',group),j,m if forward else -m)
                        u=h[k-1]
                        for v in range(1,s+1):
                            if forward:
                                if u+1>=v: add(ub,('lower',group,v),j,m)
                                if u+k>=v: add(ub,('upper',group,v),j,-m)
                            elif u>=v:
                                add(ub,('lower',group,v),j,-m)
                                add(ub,('upper',group,v),j,m)

    for a in range(2,s+1):
        # Minimal submultisets keeping the unique-consecutive mark exact:
        # singleton {b<a}; non-unique K with >=2 members; if a=2 and
        # 1 absent require >=gap. Handle large gaps using a count-only
        # variable and fractional type usages rather than enumerating K.
        need=n-H+1
        def addK(K):
            mark=(K==(a-1,))
            j=var(a*n)
            add(eq,('coord',a),j,1)
            if mark:
                add(eq,('unique',a),j,1)
                add(eq,('rev',a),j,1)
            for b,c in Counter(K).items(): add(ub,('used',a,b),j,c)
        for b in range(1,a):
            if b!=1 or p: addK((b,))
        for b,c in combinations_with_replacement(range(1,s),2):
            if (b==1)+(c==1)>p: continue
            if a==2 and b!=1: continue
            addK((b,c))
        if a==2 and p<s:
            j=var(a*n)
            add(eq,('coord',a),j,1)
            add(ub,'gap',j,max(2,need))
            for b in range(2,s):
                l=var(s*n)
                add(ub,'gap',l,-1)
                add(ub,('used',a,b),l,1)

    rhs['size']=n
    rhs['p']=p
    # Elastic equalities/inequalities; test integer duals on the semantic
    # box at slack zero. No finite-dimensional restriction is needed: there
    # are exactly n blocks in each pack counted by the distribution.
    allrows=[]; b=[]
    for key,row in eq.items():
        allrows.extend([list(row.items()),[(j,-t) for j,t in row.items()]])
        b.extend([rhs.get(key,0),-rhs.get(key,0)])
    for key,row in ub.items():
        allrows.append(list(row.items())); b.append(0)
    rr,cc,vv=[],[],[]
    nv=len(bounds)
    for k,row in enumerate(allrows):
        for j,t in row:
            if t: rr.append(k); cc.append(j); vv.append(t)
        rr.append(k); cc.append(nv); vv.append(-1)
    A=coo_matrix((vv,(rr,cc)),shape=(len(b),nv+1)).tocsr()
    res=linprog([0]*nv+[1],A_ub=A,b_ub=b,bounds=[(0,v) for v in bounds]+[(0,None)],
                method='highs',options={'time_limit':5})
    if not res.success: return '?'
    if res.fun<=1e-8:
        sizes=Counter()
        for j,t in eq.get(('coord',2),{}).items(): pass
        for a in range(2,s+1):
            sizes[a]=round(sum(res.x[j] for j,t in eq[('coord',a)].items() if t==-a),3)
        return ('open',dict(sizes))
    for scale in (10,1000,10**6,10**9,10**12):
        y=[max(0,int(round(-v*scale))) for v in res.ineqlin.marginals]
        col=[0]*nv
        rhs0=0
        for w,row,b0 in zip(y,allrows,b):
            if w:
                for j,t in row: col[j]+=w*t
                rhs0+=w*b0
        lower=sum(min(t,0)*cap for t,cap in zip(col,bounds))
        if lower>rhs0: return ('excluded',lower-rhs0,sum(w!=0 for w in y))
    return '?'

# Excluding n blocks with at least p singletons excludes every larger
# cardinality with at least p: discard extra blocks, keeping p singletons.
# The H bound only needs to hold up to the original target M, so use M as
# "not excluded". Improve H via the first n>H excluded, else keep M.
for s,M in [(3,10),(4,17),(5,26),(6,37)]:
    H=0
    for p in range(s,-1,-1):
        if H==M or monotonic()-start>235: break
        lo=max(p,H+1); hi=M+1
        if lo>M: break
        # Existence with >=p singles is monotone. LP infeasibility need not
        # be monotone; binary search is only for speed. Update the rigorous
        # bound solely on exact exclusions, never on a solver's feasible flag.
        while lo<hi:
            mid=(lo+hi)//2
            ans=lp(s,p,mid,H)
            print("s,p,n,H",s,p,mid,H,ans,flush=True)
            if isinstance(ans,tuple) and ans[0]=='excluded': hi=mid
            else: lo=mid+1
        H=lo-1
        print("certified capped maximum with >=",p,"singleton blocks:",H,
              "(cap",M,")",flush=True)
```
