```python
import os
for k in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS","BLIS_NUM_THREADS"):
    os.environ[k]="1"
from itertools import product, permutations
from collections import Counter, defaultdict
from functools import lru_cache
from math import lcm
from fractions import Fraction
from time import monotonic
import numpy as np

start=monotonic()
def log(*a): print(round(monotonic()-start,1),*a,flush=True)
rng=np.random.default_rng(4060)
short=[(0,)*i+(s,)+(0,)*(3-i) for i in range(4) for s in (-2,2)]
short+=list(product((-1,1),repeat=4))
roots=set(short)
for x in ((2,2,0,0),(-2,-2,0,0),(-2,2,0,0)): roots.update(permutations(x))
a,b,c,d=(0,2,-2,0),(0,0,2,-2),(0,0,0,2),(1,-1,-1,-1)
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def neg(a): return tuple(-x for x in a)
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def act(m,x):
    r=0
    while x:
        j=x&-x; r^=m[j.bit_length()-1]; x^=j
    return r
def mul(m,n): return tuple(act(m,v) for v in n)
def root(a):
    m=[1<<i for i in range(26)]
    for i,b in enumerate(short):
        if b==neg(a):
            k=a[0]; h=sum((a[j]+k)//2 for j in (1,2,3))
            m[i]^=(1<<short.index(a))|((h%2)<<24)|((k%2)<<25)
        elif add(a,b) in short and add(neg(a),b) not in roots:
            m[i]^=1<<short.index(add(a,b))
    if a in short:
        for i,b in enumerate((c,d),24):
            if (2*dot(a,b)//dot(b,b))%2: m[i]^=1<<short.index(a)
    return tuple(m)
def refl(a): return mul(root(a),mul(root(neg(a)),root(a)))
v=mul(refl(b),refl(c))
mats=[mul(root(a),root(d)),mul(root(b),mul(root(c),root(add(b,c)))),
      mul(refl(a),refl(d)),mul(v,v)]
vs=[1<<short.index((2,0,0,0))]; pos={vs[0]:0}
for x in vs:
    for m in mats:
        y=act(m,x)
        if y not in pos: pos[y]=len(vs); vs.append(y)
assert len(vs)==1755
h=np.array([[pos[act(m,x)] for x in vs] for m in mats],dtype=np.uint16)
one=np.arange(1755,dtype=np.uint16)
def cycles(p):
    seen=bytearray(len(p)); out=[]
    for i in range(len(p)):
        if not seen[i]:
            o=[]; j=i
            while not seen[j]: o.append(j); seen[j]=1; j=int(p[j])
            out.append(o)
    return out
def order(p): return lcm(*(len(s) for s in cycles(p)))
def word():
    p=one
    for i in rng.integers(len(h),size=65): p=h[i][p]
    return p
def prime(q):
    for _ in range(2500):
        p=word(); o=order(p)
        if not o%q:
            s=one
            for _ in range(o//q): s=p[s]
            return s
    raise RuntimeError(q)
def orbit(gens,i,used):
    o=[i]; used[i]=1
    for j in o:
        for g in gens:
            k=int(g[j])
            if not used[k]: used[k]=1; o.append(k)
    return o
x,y=prime(5),prime(13)
for _ in range(12000):
    t=word(); u=t[y[np.argsort(t)]]
    if order(x[u]) not in (2,3,4,5,6,12,13): continue
    used=bytearray(1755); o=orbit((x,u),0,used)
    if len(o)<1755:
        parts=[o]+[orbit((x,u),i,used) for i in range(1755) if not used[i]]
        break
assert sorted(map(len,parts))==[390,390,975]
mask=np.zeros(1755,dtype=np.uint8)
for o in parts:
    if len(o)==390: mask[o]=1
ms=[mask]; lookup={np.packbits(mask).tobytes():0}; edges=[]
for z in ms:
    row=[]
    for inv in np.argsort(h,axis=1):
        zz=z[inv]; key=np.packbits(zz).tobytes()
        if key not in lookup: lookup[key]=len(ms); ms.append(zz)
        row.append(lookup[key])
    edges.append(row)
assert len(ms)==2304
n,A,B=4060,1,1756
I=np.arange(n,dtype=np.uint16)
H=np.concatenate((np.zeros((4,1),dtype=np.uint16),1+h,1756+np.array(edges,dtype=np.uint16).T),axis=1)
del ms,lookup
G=145926144000
D=83594796480
log("H rebuilt; target zero-class sum from two-stabilizer count:",D)
def invert(p):
    r=np.empty_like(p); r[p]=I; return r
def trans(gens,u):
    T={u:I}; pts=[u]
    for v in pts:
        for s in gens:
            z=int(s[v])
            if z not in T: T[z]=s[T[v]]; pts.append(z)
    return T
base=np.array([1,2,3,100,1000,1756,2000,3100,4059])
def chain(T,expected):
    pts=list(T); gens=[]; unit=tuple(map(int,base)); seen={unit}
    for _ in range(500):
        v=pts[int(rng.integers(len(pts)))]; s=H[int(rng.integers(4))]
        k=invert(T[int(s[v])])[s[T[v]]]
        if tuple(map(int,k[base])) in seen: continue
        gens.append(k)
        seen={unit}; keys=[unit]; par=[-1]; lab=[-1]
        for j,key in enumerate(keys):
            for l,g in enumerate(gens):
                z=tuple(int(g[i]) for i in key)
                if z not in seen:
                    seen.add(z); keys.append(z); par.append(j); lab.append(l)
        assert len(keys)<=expected
        if len(keys)==expected: return gens,keys,par,lab
    raise RuntimeError(("short chain",len(seen)))
TA,TB=trans(H,A),trans(H,B)
def orbital(T,u,sz):
    data=chain(T,sz); gens=data[0]
    labels=np.full(n,255,dtype=np.uint8); reps=[]; sizes=[]
    used=bytearray(n)
    for v in range(n):
        if not used[v]:
            o=orbit(gens,v,used); labels[o]=len(reps)
            reps.append(v); sizes.append(len(o))
    rows=np.empty((len(T),n),dtype=np.uint8)
    for v,t in T.items(): rows[v-u,t]=labels
    def unions(lo,hi,tot):
        inds=[i for i,x in enumerate(reps) if lo<=x<hi and x!=u]
        for bits in product((0,1),repeat=len(inds)):
            if sum(b*sizes[i] for b,i in zip(bits,inds))==tot:
                yield [i for b,i in zip(bits,inds) if b]
    a,b=(730,1024) if u==A else (780,975)
    opts=[]
    for x,y in product(unions(A,B,a),unions(B,n,b)):
        f=np.zeros(len(reps),dtype=bool)
        f[x+y+([0] if u==A else [])]=True
        lo,hi=(A,B) if u==A else (B,n)
        if np.array_equal(f[rows[0,lo:hi]],f[rows[:,u]]): opts.append(f)
    return data,rows,opts
ca,oa,aa=orbital(TA,A,20480)
cb,ob,bb=orbital(TB,B,15600)
log("orbital-union candidates:",len(aa),len(bb))
def graphs():
    for a,b in product(aa,bb):
        if not np.array_equal(a[oa[0,B:]],b[ob[:,A]]): continue
        M=np.empty((n,n),dtype=bool); M[0]=False; M[0,A:B]=True
        M[A:B]=a[oa]; M[B:]=b[ob]
        assert np.array_equal(M,M.T) and not np.any(M.diagonal())
        for u in (A,B):
            want=np.where(M[u],730,780); want[u]=1755
            if not np.array_equal(M[M[u]].sum(axis=0),want): break
        else: yield M
def flip(M):
    mat=M.astype(np.float64)
    weights=rng.integers(1,2**30,size=n+1).astype(np.float64)
    # A flip normalizes the known stabilizer of the unordered pair's
    # individually labelled endpoints, so preserve its orbit lengths.
    lens=np.bincount(oa[0])[oa[0]]
    def search(x,y):
        while True:
            k=len(np.unique(x))
            totals=(mat@np.stack((weights[x],weights[y]),axis=1)).astype(np.int64)
            sig=np.r_[totals[:,0]*8192+x,totals[:,1]*8192+y]
            _,iv=np.unique(sig,return_inverse=True)
            x,y=iv[:n],iv[n:]
            cnt=np.bincount(x,minlength=iv.max()+1)
            if not np.array_equal(cnt,np.bincount(y,minlength=len(cnt))): return
            if len(cnt)==n:
                p=np.argsort(y)[x].astype(np.uint16)
                if np.array_equal(M,M[p][:,p]): return p
                return
            if len(cnt)==k: break
        c=np.argmin(np.where(cnt>1,cnt,n+1)); v=np.flatnonzero(x==c)[0]
        xx=x.copy(); xx[v]=len(cnt)
        for z in np.flatnonzero(y==c):
            yy=y.copy(); yy[z]=len(cnt)
            p=search(xx,yy)
            if p is not None: return p
    x=lens.copy(); y=lens.copy()
    x[[0,A]]=[n-1,n]; y[[A,0]]=[n-1,n]
    return search(x,y)
for j,M in enumerate(graphs(),1):
    log("strongly regular completion",j)
    t=flip(M)
    if t is not None: break
else: raise RuntimeError("no Ru graph completion")
assert t[0]==A and t[A]==0
log("edge flip verified")
del oa,ob
gens=[*H,t]
TG=trans(gens,0)
assert len(TG)==n
def elements(data):
    gens,keys,par,lab=data
    rows=np.empty((len(keys),n),dtype=np.uint16); rows[0]=I
    for j in range(1,len(rows)): rows[j]=gens[lab[j]][rows[par[j]]]
    return rows
K=[elements(ca),elements(cb)]
ka={s:i for i,s in enumerate(ca[1])}
# Sift EVERY Schreier generator, certifying the point stabilizer is H
# and that [0]+base distinguishes elements of this generated group.
it={v:invert(s) for v,s in TA.items()}
igt={v:invert(s) for v,s in TG.items()}
for v,sv in TG.items():
    for s in gens:
        rem=igt[int(s[v])][s[sv]]
        rem=it[int(rem[A])][rem]
        assert np.array_equal(rem,K[0][ka[tuple(map(int,rem[base]))]])
del it,igt,ka,ca,cb
log("certified group order",len(TG)*len(TA)*len(K[0]))
assert len(TG)*len(TA)*len(K[0])==G
# Compute actual ordinary constituent values from the adjacency eigenspaces.
# Also obtain a conjugacy invariant from every cycle and its translates.
def desc(p):
    cy=cycles(p); o=lcm(*(len(v) for v in cy))
    pat=np.zeros(n,dtype=np.uint32); q=I
    for _ in range(o//2): q=p[q]; pat=(pat<<1)|M[I,q]
    tags=defaultdict(list)
    for v in cy: tags[(len(v),int(pat[v[0]]))].append(v[0])
    sig=tuple(sorted((k,len(v)) for k,v in tags.items()))
    return o,tags,sig
def normalize(p,v):
    s=TG[v]; z=int(np.flatnonzero(s==p[v])[0])
    T=TA if z<B else TB
    r=s[T[z]]
    return int(z>=B),invert(r)[p[r]]
@lru_cache(384)
def col(k,j): return K[k][:,j].copy()
testpts=np.unique(np.r_[0,base])
def ntrans(k,p,q,early):
    # k0*p = q*k0. Both sides are in G, so agreement on a base suffices.
    j=next(int(i) for i in testpts if i and p[i]!=i and i!=(A,B)[k]) if any(
        i and p[i]!=i and i!=(A,B)[k] for i in testpts) else 0
    sel=np.flatnonzero(col(k,int(p[j]))==q[col(k,j)])
    for i in testpts:
        if not len(sel): break
        if i!=j:
            sel=sel[col(k,int(p[i]))[sel]==q[col(k,int(i))[sel]]]
    return len(sel)
def transports(p,dp,q,dq,early):
    choices=[u for u in dp[1] if u[0]>1]
    tag=min(choices,key=lambda u:len(dp[1][u]))
    v=dp[1][tag][0]; k,pp=normalize(p,v); tot=0
    for w in dq[1][tag]:
        l,qq=normalize(q,w)
        if l!=k: continue
        cnt=ntrans(k,pp,qq,early)
        if early and cnt: return 1
        tot+=cnt*tag[0]
    return tot

# Random words only DISCOVER candidates. Exact centralizers, exact tests of
# conjugacy and the independent total D certify completeness.
rng=np.random.default_rng(3276)
seeds=defaultdict(list)
p=I
for it in range(5000):
    for i in rng.integers(5,size=9): p=gens[i][p]
    f=int(np.count_nonzero(I==p))
    if f and it>=1200: continue
    dp=desc(p); bkt=seeds[dp[2]]
    if len(bkt)<3: bkt.append((p,dp))
log("initial cycle/adjacency signatures",len(seeds))
buckets=defaultdict(list)
for ss in seeds.values():
    p,dp=ss[0]; q=I
    for j in range(1,dp[0]):
        q=p[q]; dq=desc(q); arr=buckets[dq[2]]
        if len(arr)<6: arr.append((q,dq))
for sig,ss in seeds.items(): buckets[sig].extend(ss)
classes=defaultdict(list)
total=[0,1]; labels=[]
for wantzero in (True,False):
    for sig,ss in sorted(buckets.items(),key=lambda z:(z[1][0][1][0],z[0])):
        for p,dp in ss:
            f=int(np.count_nonzero(p==I))
            if (f==0)!=wantzero: break
            if any(transports(p,dp,q,dq,True) for q,dq in classes[sig]): continue
            c=transports(p,dp,p,dp,False)
            assert c>0 and G%c==0
            classes[sig].append((p,dp))
            tr=int(M[I,p].sum())
            v783,r=divmod(15*f+1740-tr,80); assert r==0
            v3276=f-1-v783
            row=(dp[0],c,G//c,f,v783,v3276)
            labels.append(row); total[int(f!=0)]+=G//c
            log("CLASS order,centralizer,size,fix,chi783,chi3276:",*row)
    if wantzero:
        log("ZERO CLASS MASS:",total[0],"/",G,"missing from D:",D-total[0])
        assert total[0]<=D
log("class census including identity:",sum(total),"/",G)
if sum(total)==G:
    assert total[0]==D
    vals=[(1,1,783,3276)]+[(s,f,a,b) for o,c,s,f,a,b in labels]
    for i in (2,3):
        assert sum(r[0]*r[i] for r in vals)==0
        assert sum(r[0]*r[i]**2 for r in vals)==G
    assert sum(r[0]*r[2]*r[3] for r in vals)==0
    assert sum(r[0]*r[1]**2 for r in vals)==3*G
    log("ordinary-character orthogonality and rank three verified")
print("D, delta, signed difference:",D,Fraction(D,G),325*D-89*G)
```
