```python
from collections import Counter
from itertools import product
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# Couple the actual ball marginals to the blocker-incidence LP. An incidence
# of a b-endpoint blocking a coordinate in an a-block is not a free resource:
# its probability is exactly 1-p[v], where v consists of the complete
# b-block and that one coordinate of the distinct a-block.
#
# For given m choose a pack maximizing singleton count, then minimizing total
# size, then maximizing the size histogram lexicographically from small sizes.
# For a>=2 each coordinate needs a blocker. If it has just one blocker b,
# then b<a (otherwise the transfer preserves/improves singleton count and
# improves the tie break). If p=s then EVERY pair coordinate needs a
# singleton blocker: at its shifted base the pair mate is sensitive.
#
# Additional radius-three constraints: if p=s and two coordinates i,j not
# belonging to singleton blocks are BOTH uncovered by singleton endpoints,
# x^i and x^j retain all s singleton directions. Thus x^{i,j} is base
# colored. In fact either uncovered coordinate suffices. For a triple
# with coordinates i,j,k, if i is uncovered then x^i is saturated, and
# both coordinates of the sensitive pair {j,k} there must be covered
# by singleton endpoints at x^i. This gives
#   sum_b Pr[f(x^{i,j,b})=0] >= 1-sum_b Pr[f(x^{i,b})=0].
# More generally the same inequality applies for ANY pair {j,k} sensitive
# at x^i, paying its endpoint's failure probability. Use the center/target
# colors directly; no independence or symmetric-table assumption.
start = monotonic()

def test(P,R,s=5):
    m=sum(P)
    p=P[0]
    group=[(a,k) for a,k in enumerate(P,1) if k]
    cs=[a for a,k in group for _ in range(k)]
    ids={}
    V=[]
    def orbit(blocks):
        v=tuple(sorted((a,w) for a,w in blocks if w))
        if v not in ids:
            ids[v]=len(V); V.append(v)
        return ids[v]
    def get(*blocks):
        return ids[tuple(sorted((a,w) for a,w in blocks if w))]
    orbit(())
    adj=[]
    for v in V:
        cnt=Counter(v)
        N=Counter()
        h=sum(w for a,w in v)
        for a,k in group:
            cnt[a,0]=k-sum(t for (b,w),t in cnt.items() if b==a and w)
        for (a,w),t in list(cnt.items()):
            if not t: continue
            for z,c in ((w+1,a-w),(w-1,w)):
                if not c or h+z-w>R: continue
                W=list(v)
                if w: W.remove((a,w))
                if z: W.append((a,z))
                N[orbit(W)]+=t*c
        adj.append(N)
    nv=len(V)
    lo=[0]*nv; hi=[1]*nv
    for v,i in ids.items():
        if len(v)<=1: lo[i]=hi[i]=int(bool(v) and v[0][0]==v[0][1])
    rows={}
    def add(tag,terms,rhs):
        co=Counter()
        for i,k in terms: co[i]+=k
        key=(tuple(sorted((i,k) for i,k in co.items() if k)),rhs)
        rows.setdefault(key,tag)

    # Work with probabilities of blockers (1-x) in these affine cuts.
    def lower(tag,targets,k):
        add(tag,targets,sum(c for _,c in targets)-k)
    for a,na in group:
        if a<2: continue
        def blockers(weight):
            return [(get((a,1),(b,b)),(nb-int(a==b))*weight(b))
                    for b,nb in group if b<s and nb>int(a==b)]
        lower('block required',blockers(lambda b:1),1)
        lower('unique transfer',blockers(lambda b:1+int(b<a)),2)
        if p==s and a==2:
            lower('saturated pair',blockers(lambda b:int(b==1)),1)
    if p==s:
        for a,na in group:
            if a<2: continue
            i_b=get((a,1),(1,1))
            for t,nt in group:
                if t!=2 or nt<=int(a==t): continue
                # e = x^{i+complete other pair}. If e=1 and none of the
                # s singleton endpoints blocks i, then x^i is saturated,
                # x^{i,j}=0 and some x^{i,j,b}=0. Pointwise union bound.
                e=get((a,1),(2,2))
                ijb=get((a,1),(2,1),(1,1))
                add('shifted saturated pair',[(e,1),(i_b,p),(ijb,p)],2*p)
            if a==3:
                ijb=get((a,2),(1,1))
                lower('shifted triple',[(i_b,p),(ijb,p)],1)

    prefix=(P,R,nv)
    def certify(res):
        for scale in (10,1000,10**6,10**9,10**12):
            y=[max(0,int(round(-v*scale))) for v in res.ineqlin.marginals]
            col=[0]*nv; rhs=0; kinds=Counter()
            for ((terms,b),tag),k in zip(rows.items(),y):
                if k:
                    rhs+=b*k; kinds[tag]+=1
                    for i,c in terms: col[i]+=c*k
            L=sum(t*(lo[i] if t>=0 else hi[i]) for i,t in enumerate(col))
            if L>rhs: return (L-rhs,dict(kinds))
    x=np.array(lo,dtype=float)
    for it in range(90):
        prev=len(rows)
        for i,N in enumerate(adj):
            for sign in (-1,1):
                # z = x or 1-x. Sum positive drops <= s*z(center).
                below=[(j,k) for j,k in N.items() if sign*(x[i]-x[j])>1e-10]
                if sum(k*sign*(x[i]-x[j]) for j,k in below)<=s*(x[i] if sign==1 else 1-x[i])+1e-8:
                    continue
                d=sum(k for j,k in below)
                add('star'+str(sign),[(i,sign*(d-s))]+[(j,-sign*k) for j,k in below],
                    0 if sign==1 else s)
        if it and prev==len(rows): return '~'
        rr=[]; cc=[]; vv=[]; rhs=[]
        for (terms,b) in rows:
            k=len(rhs); rhs.append(b)
            for i,c in terms: rr.append(k); cc.append(i); vv.append(c)
            rr.append(k); cc.append(nv); vv.append(-1)
        A=coo_matrix((vv,(rr,cc)),shape=(len(rhs),nv+1)).tocsr()
        res=linprog([0]*nv+[1],A_ub=A,b_ub=rhs,bounds=list(zip(lo,hi))+[(0,None)],
                    method='highs',options={'time_limit':4})
        if not res.success: return '?'
        if res.fun>1e-8: return certify(res) or '?'
        x=res.x[:nv]
        if monotonic()-start>235: return '?'
    return '?'

# Integer profile pruning by endpoint capacities, using weights w on the
# blocker size. Every blocker multiset costs at least the minimum of a
# single smaller blocker and two arbitrary blockers (or one singleton
# for a saturated pair). These are necessary tests, not constructions.
def profiles(s,m,p):
    for q in range(m-p+1):
        for r in range(m-p-q+1):
            for t in range(m-p-q-r+1):
                P=(p,q,r,t,m-p-q-r-t)
                if p==s and 2*q>p*(s-1): continue
                valid=True
                for W in product((1,2,3),repeat=4):
                    D=0
                    for a in range(2,6):
                        if not P[a-1]: continue
                        allowed=[W[b-1] for b in range(1,5) if P[b-1]>(a==b)]
                        small=[W[b-1] for b in range(1,min(5,a)) if P[b-1]]
                        if not allowed: valid=False; break
                        cost=min(small+[2*min(allowed)])
                        if a==2 and p==s: cost=max(cost,W[0])
                        D+=a*P[a-1]*cost
                    if not valid or D>sum(w*k*(s-b) for b,(w,k) in enumerate(zip(W,P),1)):
                        valid=False; break
                if valid: yield P

for m,p in [(26,4),(25,5),(26,3),(24,5),(26,5)]:
    cand=list(profiles(5,m,p))
    print("m,p",m,p,"candidate profiles",len(cand),flush=True)
    for R in (5,7,9):
        keep=[]
        for idx,P in enumerate(cand):
            if monotonic()-start>230:
                keep.extend(cand[idx:]); break
            out=test(P,R)
            if isinstance(out,tuple):
                print("exact exclusion",P,"R",R,"gap, support",out,flush=True)
            else: keep.append(P)
        cand=keep
        print("R",R,"not excluded:",len(cand),cand[:15],flush=True)
        if not cand or monotonic()-start>230: break
    if monotonic()-start>230: break
```
