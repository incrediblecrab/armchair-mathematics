```python
from itertools import product, combinations
from functools import lru_cache
from math import gcd
from time import monotonic

w=(8,7); res=(0,0,1,2)
def sub(a,b): return (a[0]-b[0],a[1]-b[1])
def raisej(B,j,d):
    return B[:j]+((B[j][0]+d[0],B[j][1]+d[1]),)+B[j+1:]
def fold(B):
    if B[0]==B[1]: return B,0
    if B[0]<B[1]: return B,1
    return (B[1],B[0])+B[2:],-1
def put(v,k,a):
    t=v.get(k,0)+a
    if t: v[k]=t
    else: v.pop(k,None)
def apply(M,v):
    y={}
    for j,a in v.items():
        for i,b in M[j].items(): put(y,i,a*b)
    return y
@lru_cache(None)
def labels(v):
    def rec(B,t):
        j=len(B)
        if j==3:
            if sum(t)%3==2: yield B+(t,)
            return
        for z in product(range(t[0]+1),range(t[1]+1)):
            if sum(z)%3!=res[j] or (j==1 and B[0]>=z): continue
            yield from rec(B+(z,),sub(t,z))
    return tuple(sorted(rec((),v)))
orders=sorted((d for d in product(range(9),range(8)) if sum(d)>0 and sum(d)%3==0),key=lambda d:(sum(d),d))
tar=labels(w); ti={B:i for i,B in enumerate(tar)}
dom=[(d,B) for d in orders for B in labels(sub(w,d))]; di={x:i for i,x in enumerate(dom)}
mi={}; C=[]; L=[]; F=[]; FK=[]
for d,B in dom:
    c={}; l={}; f={}
    for j in range(4):
        A=raisej(B,j,d); X,s=fold(A)
        if s: put(c,ti[X],s); put(l,ti[X],s*sum(B[j]))
        Y,t=((0,A),1) if j==0 else (((0,(A[1],A[0])+A[2:]),-1) if j==1 else ((j,X),s))
        if t: put(f,mi.setdefault(Y,len(mi)),t)
    C.append(c); L.append(l); F.append(f)
for d,e in combinations(orders,2):
    v=sub(sub(w,d),e)
    if min(v)<0: continue
    for B in labels(v):
        k={}
        for a,b,sg in ((d,e,1),(e,d,-1)):
            for j in range(4):
                X,s=fold(raisej(B,j,b))
                if s: put(k,di[a,X],sg*s)
        if k:
            assert not apply(C,k)
            FK.append(apply(F,k))

def elim(cols,h):
    rr={i:{} for i in range(h)}
    cc={j:set(c) for j,c in enumerate(cols) if c}
    for j,c in enumerate(cols):
        for i,a in c.items(): rr[i][j]=a
    rr={i:r for i,r in rr.items() if r}; pv=[]
    while rr:
        i=min(rr,key=lambda i:(len(rr[i]),i))
        j=min(rr[i],key=lambda j:(len(cc[j]),abs(rr[i][j]),j))
        k=min(cc,key=lambda j:(len(cc[j]),j))
        u=min(cc[k],key=lambda i:(len(rr[i]),abs(rr[i][k]),i))
        if (len(cc[k])-1)*(len(rr[u])-1)<(len(cc[j])-1)*(len(rr[i])-1): i,j=u,k
        r=rr.pop(i); a=r[j]
        for k in r: cc[k].remove(i)
        for u in list(cc[j]):
            row=rr[u]; b=row[j]; g=gcd(a,b); l=a//g; t=b//g
            if l!=1:
                for k in row: row[k]*=l
            for k,x in r.items():
                was=k in row
                put(row,k,-t*x)
                if was and k not in row: cc[k].remove(u)
                if not was and k in row: cc[k].add(u)
            if row:
                g=gcd(*row.values())
                if g>1:
                    for k in row: row[k]//=g
            else: del rr[u]
        for k in r:
            if not cc[k]: del cc[k]
        pv.append((i,j,r))
    return pv

def primitive(v):
    if v:
        g=gcd(*v.values())
        if g>1:
            for k in v: v[k]//=g
    return v
def addbasis(base,v):
    v=dict(v)
    while v:
        i=min(v)
        if i not in base:
            base[i]=primitive(v)
            return True
        b=base[i]; g=gcd(v[i],b[i]); t=v[i]//g; s=b[i]//g
        if s!=1:
            for k in v: v[k]*=s
        for k,x in b.items(): put(v,k,-t*x)
        primitive(v)
    return False
def kervec(pv,j):
    v={j:1}
    for _,k,r in reversed(pv):
        z=-sum(t*v.get(u,0) for u,t in r.items())
        if z:
            g=gcd(z,r[k]); scale=r[k]//g
            if scale!=1:
                for u in v: v[u]*=scale
            v[k]=z//g
    return primitive(v)

pv=elim(C,len(tar))
pidx={j for _,j,r in pv}
rels=sorted(((j,kervec(pv,j)) for j in range(len(dom)) if j not in pidx),
            key=lambda t:(len(t[1]),t[0]))
base={}
for v in FK: addbasis(base,v)
print("classical rank",len(pv),"rank PhiK",len(base),flush=True)
reps=[]
for j,v in rels:
    assert not apply(C,v)
    if addbasis(base,apply(F,v)):
        reps.append(v)
        print("quotient rep: free slot",j,"nnz",len(v),"terms (zero-based slot,coeff)",
              sorted(v.items()) if len(v)<=45 else "reconstruct by back substitution",flush=True)
print("number of reps",len(reps),"final rank",len(base),flush=True)
assert len(reps)==8

def pencil(q):
    M=[dict(c) for c in C]
    for v,l in zip(M,L):
        for i,a in l.items(): put(v,i,q*a)
    return M

# A (r+1)-minor has degree <= r+1. Enough *rational* ranks therefore
# give an upper certificate, unlike a small sample or modular ranks.
r=len(pv); start=monotonic(); done=1
for q in range(1,r+2):
    t0=monotonic()
    p=elim(pencil(q),len(tar))
    if len(p)>r:
        print("LOSS sample",q,len(p),"pivot rows, columns",
              [(i,j) for i,j,_ in p[:r+1]],flush=True)
        break
    done+=1
    if q in (1,2,10) or q%50==0 or q==r+1:
        print("exact evaluations",done,"through",q,"rank",len(p),
              "last seconds",round(monotonic()-t0,3),"total",round(monotonic()-start,1),flush=True)
    if monotonic()-start>235:
        print("incomplete interpolation bound",done,"of",r+2,flush=True)
        break
else:
    print("ALL minors of size",r+1,"vanish at",done,"distinct rationals; formal rank =",r,flush=True)
```
