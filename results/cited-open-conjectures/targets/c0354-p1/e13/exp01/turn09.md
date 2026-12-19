```python
from functools import cache
from fractions import Fraction
from math import comb, lcm
from pathlib import Path
from collections import Counter
import gzip, json, tempfile, time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# Search the surviving zero-top branch using actual trace obstructions.
# A strict winner must conflict with BOTH tops: otherwise adjoining a
# compatible top puts it in a branch already bounded by B.
start = time.monotonic()
out = Path(tempfile.mkdtemp(prefix="zero-top-obstructors17-"))
d, p, q, n = 17, 4, 4, 25
B = 1260872
tops = [(4,(1 << (8+e))-1,4) for e in (0,1)]

@cache
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

@cache
def L(n,r):
    return sum(C(n,i) for i in range(r+1))

@cache
def K(n,t):
    if not t: return 1 << n
    r,e = divmod(n-t,2)
    return (1 << e)*L(t+2*r,r)

@cache
def product(d,p,q):
    if min(p,q)==0: return K(d+p+q,max(p,q))
    return 2*max(L(p+2*r,r)*L(q+2*(d//2-r),d//2-r) for r in range(d//2+1))

def U(d,p,q):
    return upper(d,min(p,q),max(p,q))

@cache
def upper(d,p,q):
    n=d+p+q
    if not p: return K(n,q)
    if p==1: return K(n-1,q)
    s=d//2
    base=product(d,p,q)
    single=base
    for r in range(max(0,s-q),min(p,s)+1):
        for X,Y,i,t in ((p+2*r,q+2*(s-r)+1,r,s-r),
                        (q+2*(s-r),p+2*r+1,s-r,r)):
            single=max(single,L(X,i)*L(Y,t)+sum(
                max(C(X-1,j-1)*C(Y,t+1),C(X,j)*C(Y-1,t))
                for j in range(i+1)))
    box=sum(C(p,a)*C(q,b)*U(d-2*(a+b),2*a,2*b)
            for a in range(min(s,p)+1) for b in range(min(q,s-a-1)+1))
    h=min(max(single,box),K(n,p+q),(K(n,p)*K(n,q)) >> n)
    if d>=3 and h>base:
        h=min(h,U(d,p-1,q)+U(d-2,p+1,q),
              U(d,p,q-1)+U(d-2,p,q+1))
    assert h>=base
    return h

@cache
def profile(T):
    a,S,b=T
    k=S.bit_count()
    return tuple((S & ((1<<j)-1)).bit_count() for j in range(d+1))

def passes(T,V):
    a,S,b=T
    c,R,f=V
    surplus=max(x+y-j for j,(x,y) in enumerate(zip(profile(T),profile(V))))
    return surplus>=max(a+c,S.bit_count()+R.bit_count()+b+f-d)

def dominates(T,V):
    # At every possible witness, T is at least as favorable as V for
    # BOTH inequalities, even if the two traces have different sizes.
    a,S,b=T
    c,R,f=V
    diff=min(x-y for x,y in zip(profile(T),profile(V)))
    return diff>=max(a-c,S.bit_count()+b-R.bit_count()-f)

def rc(T):
    a,S,b=T
    return b,((1<<d)-1)^int(f"{S:017b}"[::-1],2),a

def left(e):
    # An intersection obstruction has <= a+3 ones in the first 8+e.
    # Preserve its rank and a, discard b, and shift its ones left as
    # much as this obstruction allows. The result dominates the original.
    k0=8+e
    ans=set()
    for a in range(p+1):
        for k in range(d+1):
            h=min(k,a+3,k0)
            if k-h>d-k0: continue
            S=((1<<h)-1) | (((1<<(k-h))-1)<<k0)
            T=(a,S,0)
            if passes(T,T):
                assert not passes(T,tops[e])
                ans.add(T)
    return ans

def maximal_obstructors(e):
    raw=left(e)|{rc(T) for T in left(1-e)}
    ans=[]
    for T in sorted(raw):
        if any(V!=T and dominates(V,T) and
               (not dominates(T,V) or V<T) for V in raw):
            continue
        ans.append(T)
    assert all(any(dominates(V,T) for V in ans) for T in raw)
    assert all(passes(T,T) and not passes(T,tops[e]) for T in ans)
    return ans

obs=[maximal_obstructors(e) for e in (0,1)]
pairs=set()
for T in obs[0]:
    for V in obs[1]:
        if not passes(T,V): continue
        key=tuple(sorted(set((T,V))))
        rev=tuple(sorted(rc(x) for x in key))
        pairs.add(min(key,rev))
print("Nondominated actual obstructions per top",list(map(len,obs)),
      "passing branch pairs modulo reverse complement",len(pairs),flush=True)

masks=np.arange(1<<d,dtype=np.int32)
pre=[np.zeros(len(masks),dtype=np.int16)]
peak=pre[0].copy()
for j in range(1,d+1):
    pre.append((pre[-1]+((masks>>(j-1))&1)).astype(np.int16))
    np.maximum(peak,2*pre[-1]-j,out=peak)
rank=pre[-1]

def bits(arr):
    return int.from_bytes(np.packbits(arr,bitorder="little").tobytes(),"little")

def uniform(m,p,q,k):
    if not p<=k<=m-q: return 0
    t=max(p,2*k-m+q)
    if t<=max(0,2*k-m): return C(m,k)
    return max(sum(C(t+2*r,i)*C(m-t-2*r,k-i)
                   for i in range(t+r,min(k,t+2*r)+1))
               for r in range(min(k-t,(m-t)//2)+1))

cells=[]; eligible=[]; w=[]; cit=[]
for a in range(p+1):
    for b in range(q+1):
        if a+b>=8: continue
        ok=(peak>=2*a)&(peak>=2*rank+2*b-d)
        for k in range(d+1):
            take=ok&(rank==k)
            if np.any(take):
                cells.append((a,b,k)); eligible.append(bits(take))
                w.append(C(p,a)*C(q,b))
                cit.append(uniform(d,2*a,2*b,k))

@cache
def seedmasks(T):
    c,R,f=T
    peak=np.maximum.reduce([pre[j]+x-j for j,x in enumerate(profile(T))])
    return {(a,b):bits((peak>=a+c)&(peak>=rank+R.bit_count()+b+f-d))
            for a in range(p+1) for b in range(q+1) if a+b<8}

def caps(key):
    filters=[seedmasks(T) for T in key]
    out=[]
    for (a,b,k),mask,h in zip(cells,eligible,cit):
        for filt in filters: mask &= filt[a,b]
        out.append(min(h,mask.bit_count()))
    return out

assert product(d,p,q)==B
# Same proper partial-block rows, refined by slice rank. Fixing both
# outer blocks supplies the full layer rows. No conjectural RHS.
rows=[]; rhs=[]; tags=[]
for i in range(p+1):
    for j in range(q+1):
        for u in range(i+1):
            for v in range(j+1):
                m,P,Q=n-i-j,p-i+2*u,q-j+2*v
                groups={}
                for l,(a,b,k) in enumerate(cells):
                    z=C(p-i,a-u)*C(q-j,b-v)
                    if z:
                        lev=p-a+k+b-i+u-v
                        groups.setdefault(lev,[]).append((l,z))
                if not groups: continue
                tag=(i,j,u,v)
                if i+j:
                    rows.append(sum(groups.values(),[]))
                    rhs.append(U(m-P-Q,P,Q))
                    tags.append((tag,"total"))
                for lev,g in groups.items():
                    rows.append(g); rhs.append(uniform(m,P,Q,lev))
                    tags.append((tag,lev))

# Within a fixed trace rank, every selected trace can also be taken at
# any smaller outer defects. Saturating in this way preserves the clique
# and cannot introduce a top into the zero-top branch.
index={c:i for i,c in enumerate(cells)}
for l,(a,b,k) in enumerate(cells):
    for c in ((a-1,b,k),(a,b-1,k)):
        if c in index:
            rows.append([(l,1),(index[c],-1)])
            rhs.append(0); tags.append(("closure",l,index[c]))

rr=[]; cc=[]; dd=[]
for i,g in enumerate(rows):
    for l,z in g: rr.append(i); cc.append(l); dd.append(z)
A=coo_matrix((dd,(rr,cc)),shape=(len(rows),len(cells))).tocsr()
scale=np.maximum(1,rhs)
Af=A.multiply((1/scale)[:,None]).tocsr()
hh=np.array(rhs)/scale

# Reuse every exact dual on ALL other trace-obstruction branches.
# Its row cost and residual box multipliers are independent of the branch.
keys=sorted(pairs)
cap=[caps(key) for key in keys]
def dot(x,y):
    return sum(a*b for a,b in zip(x,y) if a and b)

ubs=[dot(w,h) for h in cap]
initial=Counter("box cleared" if z<=B else "box live" for z in ubs)
todo={i for i,z in enumerate(ubs) if z>B}
solves=0
certs=[]
while todo and time.monotonic()-start<225:
    i=max(todo,key=lambda j:ubs[j])
    todo.remove(i)
    h=cap[i]
    res=linprog(-np.array(w,dtype=float),A_ub=Af,b_ub=hh,
                bounds=list(zip([0]*len(h),h)),method="highs-ds")
    assert res.success,res.message
    dual=[(j,Fraction(float(y)/int(scale[j])).limit_denominator(10**7))
          for j,y in enumerate(-res.ineqlin.marginals) if y>0]
    den=lcm(*(f.denominator for j,f in dual))
    cover=[0]*len(w); cost=0
    for j,f in dual:
        mult=f.numerator*(den//f.denominator)
        cost+=mult*rhs[j]
        for l,z in rows[j]: cover[l]+=mult*z
    deficits=[max(0,den*wi-z) for wi,z in zip(w,cover)]
    values=[(cost+dot(hh_,deficits))//den for hh_ in cap]
    ubs=[min(x,y) for x,y in zip(ubs,values)]
    todo={j for j in todo if ubs[j]>B}
    certs.append([(tags[j],str(f)) for j,f in dual])
    solves+=1

# Give an actual compatible family, not a layer-count assignment, for
# each surviving obstruction branch: restrict each radius product to
# types passing its forced seeds, then adjoin those seeds. Within the
# restricted product compatibility is guaranteed by its two block counts.
prodmask={}
for r in range(9):
    t=8-r
    for a in range(p+1):
        for b in range(q+1):
            if a+b<8:
                prodmask[r,a,b]=bits((pre[2*r]>=a+r)&
                                     (rank-pre[2*r+1]<=t-b))
layerbits={}
for (a,b,k),mask in zip(cells,eligible):
    layerbits[a,b]=layerbits.get((a,b),0)|mask
def actual(key):
    best=0; radius=-1
    for r in range(9):
        val=0
        for (a,b),mask in layerbits.items():
            mask &= prodmask[r,a,b]
            for T in key: mask &= seedmasks(T)[a,b]
            val+=C(p,a)*C(q,b)*mask.bit_count()
        for a,S,b in key:
            if not ((prodmask[r,a,b]>>S)&1):
                val+=C(p,a)*C(q,b)
        if val>best: best,radius=val,r
    return best,radius
live=[i for i,h in enumerate(ubs) if h>B]
families=[]
for i in sorted(live,key=lambda i:-ubs[i]):
    if time.monotonic()-start>267: break
    val,r=actual(keys[i])
    assert val<=ubs[i]
    families.append((val,r,keys[i]))
    if val>B:
        print("STRICT WIN: all zero-top types in product radius",r,
              "passing every seed, plus the seeds",keys[i],"weight",val,flush=True)
        break
print("Initial",dict(initial),"LP solves",solves,"certified branches",len(keys)-len(live),
      "surviving branches",len(live),"unoptimized live",len(todo),
      "largest integer upper",max(ubs,default=0),"B",B,flush=True)
print("Hardest branches",[(keys[i],ubs[i]) for i in sorted(live,key=lambda i:-ubs[i])[:4]],
      "actual restricted-product searches",len(families),
      "best actual family",max(families,default=None),flush=True)
with gzip.open(out/"certificates.json.gz","wt") as f:
    json.dump({"cells":cells,"branches":keys,"caps":cap,"upper":ubs,
               "rowduals":certs,"actual":families},f,separators=(",",":"))
print("Archive",str(out),"seconds",round(time.monotonic()-start,1),flush=True)
```
