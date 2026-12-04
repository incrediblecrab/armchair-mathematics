```python
from itertools import combinations_with_replacement, product
from functools import lru_cache, reduce
from collections import Counter, defaultdict
from fractions import Fraction
from math import gcd
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# Average over ALL optimal packs with one fixed ordered-size histogram
# (sizes may swap between labels). Optimize total utility, minimize total
# size, then maximize the count histogram lexicographically from size 1.
# If a coordinate of an a-block is blocked only by an (a-1)-block,
# moving it between these blocks preserves the histogram. This move is
# reversible, with exactly the same two endpoint vertices. Consequently
# the measure counting directed moves out of a-blocks matches the measure
# counting reverse moves into (a-1)-blocks, even after marking endpoint hits.
# No invariance of the truth table is assumed.

@lru_cache(None)
def hists(d,cap):
    if not d: return [()]
    return [(v,)+h for v in range(cap+1) for h in hists(d-1,cap-v)]

def run(s,p,g,transport=True):
    # g indexed by size; values are integers in units of g[s].
    obj,upper=[],[]
    def var(value=0,hi=None):
        j=len(obj); obj.append(-value); upper.append(hi)
        return j
    eq,ub={},{}
    def term(rows,name,j,c):
        if c: rows.setdefault(name,Counter())[j]+=c

    for a in range(1,s+1):
        for h in hists(s,s-a):
            # h[t-1] = external hits in directions of t-blocks. External
            # directions outside the union can be ignored (union preserved).
            if h[0]>p-int(a==1): continue
            for r in range((a if a>=2 else 0)+1):
                for z in range((h[a] if a<s else 0)+1):
                    # r = number of coordinates in this block uniquely
                    # blocked by a block one smaller. z = number of exterior
                    # hits uniquely blocking a coordinate in a block one larger.
                    j=var(g[a],p if a==1 else None)
                    if a==1: term(eq,'singles',j,1)
                    if a>=2:
                        term(eq,('coords',a),j,-a)
                        term(eq,('unique',a),j,-r)
                    if a<s: term(eq,('rev unique',a+1),j,-z)
                    for t in range(2,s+1): term(ub,('used',t,a),j,-h[t-1])
                    if not transport: continue
                    for t,m,forward in ((a,r,True),(a+1,z,False)):
                        if not m: continue
                        # Old donor endpoint becomes the new recipient
                        # endpoint in the reverse move. Its exterior count
                        # increases by one. Sizes other than t,t-1 are
                        # unchanged; hits in old recipient coords may shift
                        # from class t-1 to t, alongside the moved coordinate.
                        H=(t,sum(h)-int(not forward),
                           tuple(h[k-1] for k in range(1,s+1) if k not in (t,t-1)))
                        term(eq,('transport',H),j,m if forward else -m)
                        u=h[t-1]
                        for v in range(1,s+1):
                            if forward:
                                if u+1>=v: term(ub,('atleast',H,v),j,m)
                                if u+t>=v: term(ub,('atmost',H,v),j,-m)
                            elif u>=v:
                                term(ub,('atleast',H,v),j,-m)
                                term(ub,('atmost',H,v),j,m)
    for a in range(2,s+1):
        delta=g[a-1]-g[a]
        keep=defaultdict(list)
        for k in range(1,delta//g[s]+4):
            for K in combinations_with_replacement(range(1,s),k):
                if K.count(1)>p or (p==s and a==2 and 1 not in K): continue
                loss=sum(g[b] for b in K)-max(g[b+1] for b in K)
                if loss<delta or (loss==delta and (k>=2 or K[0]>=a)): continue
                mark=(K==(a-1,))
                cnt=Counter(K)
                # Keep the mark exact; a non-unique multiset cannot use an
                # artificial unique-consecutive transfer. Any longer K has
                # a submultiset above the loss cutoff, also retaining one
                # required singleton and at least two elements if necessary.
                if any(L<=cnt for L in keep[mark]): continue
                keep[mark].append(cnt)
                j=var()
                term(eq,('coords',a),j,1)
                if mark:
                    term(eq,('unique',a),j,1)
                    term(eq,('rev unique',a),j,1)
                for b,v in cnt.items(): term(ub,('used',a,b),j,v)
    def matrix(rows):
        rr,cc,vv=[],[],[]
        for i,row in enumerate(rows.values()):
            for j,v in row.items():
                if v: rr.append(i); cc.append(j); vv.append(v)
        return coo_matrix((vv,(rr,cc)),shape=(len(rows),len(obj)),dtype=np.int64).tocsr()
    A,E=matrix(ub),matrix(eq)
    b=[p if k=='singles' else 0 for k in eq]
    # Give all variables a semantic finite bound to audit rounded duals:
    # number of packed disjoint minimal blocks <= n is not uniform, so do
    # NOT use a guessed dimension. Instead fix a target initial m-pack and
    # optimize inside its union after shrinking each block to size <=s.
    # This restriction has dimension <=s*m. Every variable counts blocks
    # or coordinates, hence is bounded by that same dimension.
    m=s*s+1
    ubx=[s*m if v is None else v for v in upper]
    res=linprog(obj,A_ub=A,b_ub=np.zeros(len(ub)),A_eq=E,b_eq=b,
                bounds=list(zip([0]*len(obj),ubx)),method='highs',
                options={'time_limit':6})
    if not res.success: return None
    # For any row multipliers y>=0,z free, objective max c.x is bounded
    # by z.b plus max over the box of (c - A^Ty - E^Tz).x.
    best=None
    for scale in (10,1000,10**6,10**9):
        y=[max(0,int(round(-v*scale))) for v in res.ineqlin.marginals]
        z=[int(round(-v*scale)) for v in res.eqlin.marginals]
        col=[-q*scale for q in obj]
        val=sum(t*v for t,v in zip(z,b))
        for M,vec in ((A,y),(E,z)):
            for i,t in enumerate(vec):
                if t:
                    for k in range(M.indptr[i],M.indptr[i+1]):
                        col[M.indices[k]]-=t*int(M.data[k])
        val+=sum(max(0,t)*mx for t,mx in zip(col,ubx))
        rat=Fraction(val,scale*g[s])
        if best is None or rat<best: best=rat
    return best

for s in (3,4,5,6):
    for p in range(s+1):
        results=[]
        for den,jumps in [(1,()),(1,(1,)),(1,(2,)),(1,(3,)),
                          (2,(1,)),(4,(1,)),(2,(3,)),(2,(1,1)),
                          (1,(2,1)),(2,(3,1)),(4,(2,1)),(4,(3,2,1))]:
            if len(jumps)>=s: continue
            g=[den]*(s+1)
            for i in range(len(jumps),0,-1): g[i]=g[i+1]+jumps[i-1]
            v=run(s,p,g)
            if v is not None: results.append((v,tuple(g[1:]),den))
        # Different utilities may have different optimal singleton counts.
        # Only a SINGLE utility working for all p proves a global bound;
        # print all per-utility records for that comparison below.
        if p==0: byutility=defaultdict(list)
        for v,g,den in results: byutility[g,den].append((p,v))
        if results:
            v,g,den=min(results)
            print("s,p",s,p,"best conditional upper",str(v),"utility",g,"/",den,
                  "flat upper",next((str(t) for t,h,k in results if len(set(h))==1),'-'),
                  flush=True)
    uniform=[(max(v for _,v in vals),g,den) for (g,den),vals in byutility.items()
             if len(vals)==s+1]
    if uniform:
        print("s",s,"best common utility",min(uniform),
              "(tested assuming an initial s^2+1 pack)",flush=True)
```
