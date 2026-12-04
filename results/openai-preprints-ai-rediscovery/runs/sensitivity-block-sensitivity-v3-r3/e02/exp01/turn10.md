```python
from itertools import combinations_with_replacement, product
from collections import Counter
from functools import reduce
from math import gcd
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# In a least-total-size m-pack, the base hits inside the union are exactly
# the p singleton blocks: any other such hit would shorten its block.
# Thus Turn 9's covering gives 2K <= p + m*d, where K=sum of block sizes.
# At d=4,m=17, writing q,r,t for the numbers of pairs, triples, quads,
# this says 2r+4t <= 3p. For p=0,1,2,3,4 it suffices to exclude cores
# with respectively 17,15,12,10,7 minimal pairs and p singletons.
#
# Enlarge local contexts to the union of all individual block fibers
# through a vertex v. For a least pack choose one target u_j in each
# fiber arbitrarily. If at least one target is not antipodal in its row,
# the distances sum to <K. Therefore some target has the color of v.
# For either c, sum_j Pr[color(u_j)=c] >= Pr[color(v)=c].
# Separate ALL such inequalities by independently minimizing over the
# targets, designating one row as short if necessary. Only use these
# constraints on an entire least pack, not a core obtained by restriction.

start = monotonic()

def test(d, profile, R, least):
    sizes = tuple(s for s,k in enumerate(profile,1) for _ in range(k))
    G = [list(combinations_with_replacement(range(s+1),k))
         for s,k in enumerate(profile,1)]
    V = [sum(a,()) for a in product(*G) if sum(map(sum,a))<=R]
    ids = {v:i for i,v in enumerate(V)}
    n = len(V)
    lo,hi = [0]*n,[1]*n
    adj, fibers = [],[]
    for i,v in enumerate(V):
        if sum(w>0 for w in v)<=1:
            lo[i]=hi[i]=int(any(w==s for s,w in zip(sizes,v)))
        N,F,pos = Counter(),[],0
        for s,k in enumerate(profile,1):
            row=v[pos:pos+k]
            for a,h in Counter(row).items():
                opts=[]
                for b in range(s+1):
                    if sum(v)-a+b>R: continue
                    w=list(row); w[w.index(a)]=b
                    j=ids[v[:pos]+tuple(sorted(w))+v[pos+k:]]
                    if b==a+1: N[j]+=h*(s-a)
                    if b==a-1: N[j]+=h*a
                    # A target of weight b can be chosen non-antipodal
                    # except when the only choice is 000 <-> 111.
                    short = not ((a==0 and b==s) or (a==s and b==0))
                    opts.append((j,short))
                F.append((h,opts))
            pos+=k
        adj.append(N)
        fibers.append(F)

    cuts={}
    def add(kind,terms,rhs):
        co=Counter()
        for j,t in terms: co[j]+=t
        row=tuple(sorted((j,t) for j,t in co.items() if t))
        cuts.setdefault((row,rhs),kind)

    def separate(x):
        for i,N in enumerate(adj):
            for c in (0,1):
                # z is the marginal probability of the chosen color c.
                def z(j): return x[j] if c else 1-x[j]
                zi=z(i)
                lower=[(j,m) for j,m in N.items() if z(j)<zi]
                deg=sum(m for j,m in lower)
                if sum(m*(zi-z(j)) for j,m in lower)>d*zi+1e-8:
                    a=[(i,deg-d)]+[(j,-m) for j,m in lower]
                    if c: add('star1',a,0)
                    else: add('star0',[(j,-t) for j,t in a],d)
                if not least: continue
                chosen=[]
                for h,opts in fibers[i]:
                    j,short=min(opts,key=lambda e:(z(e[0]),not e[1]))
                    alt=min((k for k,ok in opts if ok),key=z)
                    chosen.append((h,j,short,alt))
                a=[(i,1)]+[(j,-h) for h,j,_,_ in chosen]
                if not any(ok for _,_,ok,_ in chosen):
                    _,j,_,k=min(chosen,key=lambda e:z(e[3])-z(e[1]))
                    a.extend(((j,1),(k,-1)))
                if sum(t*z(j) for j,t in a)>1e-8:
                    if c: add('fiber1',a,0)
                    else: add('fiber0',[(j,-t) for j,t in a],len(sizes)-1)

    prefix=(d,profile,R,'least' if least else 'core')
    x=np.array(lo,dtype=float)
    for it in range(120):
        prev=len(cuts)
        separate(x)
        if len(cuts)==prev:
            print(prefix,"not excluded (numerical)",n,"orbits",prev,"cuts",flush=True)
            return '~'
        rr,cc,vv,b=[],[],[],[]
        for row,rhs in cuts:
            k=len(b); b.append(rhs)
            for j,t in row:
                rr.append(k); cc.append(j); vv.append(t)
            rr.append(k); cc.append(n); vv.append(-1)
        A=coo_matrix((vv,(rr,cc)),shape=(len(b),n+1)).tocsr()
        res=linprog([0]*n+[1],A_ub=A,b_ub=b,
                    bounds=list(zip(lo,hi))+[(0,None)],method='highs',
                    options={'time_limit':6})
        if not res.success or monotonic()-start>245:
            print(prefix,"undetermined",flush=True)
            return '?'
        x=res.x[:n]
        if res.fun<=1e-8: continue
        for scale in (10,1000,10**6,10**9,10**12):
            y=[max(0,int(round(-v*scale))) for v in res.ineqlin.marginals]
            g=reduce(gcd,y,0)
            if g>1: y=[t//g for t in y]
            col=[0]*n
            rhs=0
            supp=[]
            for idx,(((row,bj),kind),t) in enumerate(zip(cuts.items(),y)):
                if not t: continue
                rhs+=t*bj
                for j,a in row: col[j]+=a*t
                supp.append((idx,kind,t))
            lower=sum(t*(lo[j] if t>=0 else hi[j]) for j,t in enumerate(col))
            if lower>rhs:
                print(prefix,"EXACT",lower,">",rhs,
                      dict(Counter(kind for _,kind,_ in supp)),flush=True)
                if len(supp)<=22:
                    print("multipliers (cut index, weight):",
                          [(idx,t) for idx,_,t in supp],flush=True)
                return 'no'
        print(prefix,"unverified positive slack",res.fun,flush=True)
        return '?'
    print(prefix,"cut iteration limit",flush=True)
    return '?'

# For d=3,m=7 the sharpened budget leaves only (3,4,0),(3,3,1).
# For m=6 it leaves (2,4,0),(3,3,0),(3,2,1).
cases=[(3,(3,4,0),True),(3,(3,3,1),True),
       (4,(0,17),True),(4,(1,15),False),(4,(2,12),False),
       (4,(3,10),False),(4,(4,7),False),
       (3,(2,4,0),True),(3,(3,3,0),True),(3,(3,2,1),True)]
for d,p,least in cases:
    n=sum(s*k for s,k in enumerate(p,1))
    for R in sorted(set(min(r,n) for r in (2,4,6,9,14,n))):
        if monotonic()-start>240: break
        if test(d,p,R,least) in ('no','?'): break
```
