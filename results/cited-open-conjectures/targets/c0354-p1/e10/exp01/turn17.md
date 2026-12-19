```python
from math import comb
from functools import cache
from fractions import Fraction
from itertools import combinations
from collections import Counter
import time, zlib, base64
import numpy as np

# Simplify the already-closed finite certificate: can all duals be
# replayed with at most two nonnegative multipliers, without an LP solver,
# anchor enumeration, transferred inequalities, or the 57-template table?
start = time.monotonic()
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0
@cache
def L(n,k):
    return sum(C(n,i) for i in range(k+1))
layers = [(a,b) for a in range(6) for b in range(6-a)]
H = (8192,3172,1588,598,158,26,3172,968,370,112,22,
     1588,370,98,18,598,112,18,158,22,26)
@cache
def weight(p,q):
    return tuple(C(p,a)*C(q,b) for a,b in layers)
@cache
def splits(p,q):
    return tuple(2*L(p+2*r,r)*L(q+12-2*r,6-r) for r in range(7))
def truncated(p,q):
    return max(b-2*C(p,r)*C(q,6-r) for r,b in enumerate(splits(p,q)))

seeds = sorted({
    (2,2),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),
    (3,3),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(3,11),
    (3,12),(3,13),(3,14),(3,16),(4,4),(4,5),(4,6),(4,7),(4,9),
    (4,10),(4,21),(5,5),(5,6),(5,7),(5,10),(5,11),(5,12),
    (6,6),(6,7),(6,8),(7,9),(7,17),(7,39),(9,12),(12,16),
    (13,32),(15,20),(21,27)
})
assert len(seeds)==46
oriented=sorted(set(seeds)|{(q,p) for p,q in seeds})
V=[weight(*s) for s in oriented]
cost=[truncated(*s) for s in oriented]

leaves=[]; rectangles=Counter()
def rectangle(p,P,q,Q):
    P,q=min(P,Q),max(q,p)
    if p>P or q>Q: return
    if sum(c*h for c,h in zip(weight(P,Q),H))<=max(splits(p,q)):
        rectangles["count"]+=1
        rectangles["points"]+=sum(Q-max(q,i)+1 for i in range(p,P+1))
    elif p==P and q==Q:
        leaves.append((p,q))
    elif P-p>=Q-q:
        m=(p+P)//2
        rectangle(p,m,q,Q); rectangle(m+1,P,q,Q)
    else:
        m=(q+Q)//2
        rectangle(p,P,q,m); rectangle(p,P,m+1,Q)
rectangle(2,486,2,486)
leaves.sort()
assert rectangles=={"count":1282,"points":114765} and len(leaves)==3090
W=np.array([weight(*z) for z in leaves],dtype=np.int64)
B=np.array([max(splits(*z)) for z in leaves],dtype=np.int64)
def scalar_all(v,c):
    # For one seed the optimum is at zero or at a W[j]/v[j] breakpoint.
    # Check that every intermediate is representable before vectorization.
    large=int(W.max())*(c+max(v)*sum(H))>=2**63
    wt=W.astype(object) if large else W
    vec=np.asarray(v,dtype=object if large else np.int64)
    cap=np.asarray(H,dtype=object if large else np.int64)
    best=np.array(W@np.array(H),dtype=np.int64)
    piv=np.full(len(W),-1,dtype=np.int16)
    for j in np.flatnonzero(vec):
        den=int(vec[j]); y=wt[:,j]
        value=((c*y+np.maximum(0,den*wt-y[:,None]*vec)@cap)//den).astype(np.int64)
        hit=value<best
        best[hit]=value[hit]; piv[hit]=j
    return best,piv

bounds=[]; pivots=[]
for v,c in zip(V,cost):
    b,j=scalar_all(v,c)
    bounds.append(b); pivots.append(j)
bounds=np.array(bounds); pivots=np.array(pivots)
remaining=set(map(int,np.flatnonzero(bounds.min(axis=0)>B)))
print("rectangle leaves, oriented seed rows, single-row closures, two-row jobs:",
      len(leaves),len(V),len(leaves)-len(remaining),len(remaining),flush=True)

# Try a two-seed dual at two breakpoints. Floating point orders the
# trials only. Every successful certificate below uses Python integers.
ij=np.array(list(combinations(range(21),2)),dtype=np.int16).T
@cache
def breakpoints(r,s):
    u,v=np.asarray(V[r],dtype=float),np.asarray(V[s],dtype=float)
    i,j=ij
    det=u[i]*v[j]-u[j]*v[i]
    sel=det!=0
    return i[sel],j[sel],det[sel],u,v

def exact2(w,r,s,i,j):
    u,v=V[r],V[s]
    den=u[i]*v[j]-u[j]*v[i]
    y=w[i]*v[j]-w[j]*v[i]
    z=u[i]*w[j]-u[j]*w[i]
    if den<0: den,y,z=-den,-y,-z
    if den==0 or min(y,z)<0: return None
    return (y*cost[r]+z*cost[s]+sum(
        h*max(0,den*a-y*b-z*c) for h,a,b,c in zip(H,w,u,v)))//den

proof={}
tested=Counter()
for n in sorted(remaining,key=lambda n:(
        Fraction(int(B[n])-sorted(splits(*leaves[n]))[-2],int(B[n])),leaves[n])):
    if time.monotonic()-start>240: break
    w=weight(*leaves[n]); b=int(B[n]); wt=np.array(w,dtype=float)
    order=sorted(range(len(V)),key=lambda t:(int(bounds[t,n]),t))
    for height in (8,20,len(V)):
        if n in proof or time.monotonic()-start>242: break
        low={8:0,20:8,len(V):20}[height]
        for jpos in range(low,height):
            if n in proof: break
            for ipos in range(jpos):
                r,s=sorted((order[ipos],order[jpos]))
                ii,jj,det,u,v=breakpoints(r,s)
                y=(wt[ii]*v[jj]-wt[jj]*v[ii])/det
                z=(u[ii]*wt[jj]-u[jj]*wt[ii])/det
                good=(y>=0)&(z>=0)
                if not good.any(): continue
                a=y[good]; c=z[good]
                ds=np.maximum(0,wt-a[:,None]*u-c[:,None]*v)
                proposal=a*cost[r]+c*cost[s]+ds@np.array(H,dtype=float)
                h=int(np.argmin(proposal))
                if proposal[h]>b+1.1: continue
                pos=np.flatnonzero(good)[h]
                i,j=int(ii[pos]),int(jj[pos])
                up=exact2(w,r,s,i,j)
                if up is not None and up<=b:
                    proof[n]=(r,s,i,j,up)
                    tested[height]+=1
                    break
print("additional verified two-seed closures by shortlist:",dict(tested))
left=sorted(remaining-set(proof))
print("unresolved by simplified certificate only:",len(left),
      "p,q list:",[leaves[n] for n in left],flush=True)

# If few seeds suffice, emit the selected rows and pivot pairs rather
# than making replay depend on float shortlist decisions.
def encode(data):
    buf=bytearray()
    for x in data:
        x=int(x)
        while x>=128: buf.append(128+(x&127)); x>>=7
        buf.append(x)
    return base64.b85encode(zlib.compress(buf,9)).decode()
forms=sorted({(r,s,i,j) for r,s,i,j,_ in proof.values()})
print("two-row pivot forms (#, then unsigned LEB128 (p1,q1,p2,q2,i,j) records,"
      " zlib/base85):",len(forms),
      encode(x for r,s,i,j in forms for x in (*oriented[r],*oriented[s],i,j)))
if left:
    # Plan only: these extra equalities are not certified by this run.
    uncovered=set(left); suggestions=[]
    for _ in range(40):
        if not uncovered or time.monotonic()-start>252: break
        targets=sorted(uncovered)
        winner=None
        for n in left:
            p,q=leaves[n]; u=weight(p,q); c=truncated(p,q)
            cov=set()
            for k in targets:
                w=weight(*leaves[k]); b=int(B[k])
                if any(w[j]*c+sum(h*max(0,u[j]*a-w[j]*v)
                                 for h,a,v in zip(H,w,u)) < (b+1)*u[j]
                       for j in range(21) if u[j]):
                    cov.add(k)
            if winner is None or len(cov)>len(winner[1]): winner=(n,cov)
        if not winner or not winner[1]: break
        n,cov=winner; suggestions.append((*leaves[n],len(cov))); uncovered-=cov
    print("optional additional coloring jobs for the scalar/two-row replay:",
          suggestions,"not covered by these suggestions:",len(uncovered))

# Record the closest split numerically, distinguishing equality at the
# best product from equalities between irrelevant, smaller products.
ties=[]; nearest=None
for q in range(2,487):
    for p in range(2,q+1):
        ps=splits(p,q); best=max(ps)
        r=tuple(i for i,v in enumerate(ps) if v==best)
        if len(r)>1:
            ties.append((p,q,r,best))
        else:
            second=sorted(ps)[-2]
            item=(Fraction(best-second,best),p,q,r[0],best,second)
            if nearest is None or item<nearest: nearest=item
print("best-product exact ties in the finite triangle:",len(ties),ties[:12])
print("closest distinct best splits (relative gap,p,q,r,B,runner-up):",nearest)
```
