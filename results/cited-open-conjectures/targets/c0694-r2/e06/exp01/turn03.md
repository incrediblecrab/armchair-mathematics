```python
import itertools as it, time, random, math, hashlib
from collections import Counter, deque
from functools import lru_cache
from fractions import Fraction as F
import numpy as np
from scipy.sparse import coo_matrix, bmat, csr_matrix
from scipy.optimize import linprog

start=time.monotonic()
I=tuple(range(16))
U=[(),(5,),(4,2),(3,3),(3,2,2),(2,2,2,2)]
G=[(4,),(3,2),(2,2,2)]
bad={(3,),(2,2)}
def cycles(p):
    z=set(); out=[]
    for i in range(len(p)):
        if p[i]==i or i in z: continue
        c=[]; a=i
        while a not in z:
            c.append(a); z.add(a); a=p[a]
        out.append(tuple(c))
    return sorted(out,key=lambda c:-len(c))
@lru_cache(32768)
def typ(p): return tuple(map(len,cycles(p)))
def perm(shape,L):
    p=list(I); j=0
    for d in shape:
        c=L[j:j+d]; j+=d
        for a,b in zip(c,c[1:]+c[:1]): p[a]=b
    return tuple(p)
@lru_cache(16384)
def inv(p): return tuple(p.index(i) for i in range(len(p)))
def mul(p,q): return tuple(q[i] for i in p)
def swap(p,i,j):
    q=list(p); q[i],q[j]=q[j],q[i]; return tuple(q)
def gens(s):
    m=sum(s); j=0; last=0
    for d in s:
        a=list(range(m)); a[j:j+d]=a[j+1:j+d]+[j]
        yield tuple(a)
        if last==d:
            a=list(range(m)); a[j-d:j+d]=a[j:j+d]+a[j-d:j]
            yield tuple(a)
        j+=d; last=d
def placements(s,h):
    m,k=sum(s),sum(h); L=[p+(-1,) for p in gens(s)]; R=list(gens(h))
    base=(-1,)*k; queue=deque([base]); seen={base}
    while queue:
        z=queue.popleft(); fresh=iter(range(m,m+k))
        yield tuple(a if a>=0 else next(fresh) for a in z)
        for i in range(k):
            if z[i]>=0: continue
            for y in range(m):
                if y in z: continue
                w=z[:i]+(y,)+z[i+1:]
                if w in seen: continue
                queue.append(w); seen.add(w); stack=[w]
                while stack:
                    v=stack.pop()
                    nxt=[tuple(p[a] for a in v) for p in L]
                    nxt.extend(tuple(v[a] for a in p) for p in R)
                    for g in nxt:
                        if g not in seen: seen.add(g); stack.append(g)
@lru_cache(32768)
def canon(a,b):
    remaining={i for i in I if a[i]!=i or b[i]!=i}; comps=[]
    def bfs(i):
        seq=[i]; idx={i:0}; out=bytearray()
        for x in seq:
            for y in (a[x],b[x]):
                if y not in idx: idx[y]=len(seq); seq.append(y)
                out.append(idx[y])
        return bytes(out),seq
    while remaining:
        w,V=bfs(min(remaining))
        comps.append(min([w]+[bfs(i)[0] for i in V[1:]]))
        remaining.difference_update(V)
    return tuple(sorted(comps))
def moment(u,v):
    a,b=typ(u),typ(v)
    if a in bad or b in bad: return None
    if not a: return ("q",b)
    if not b or u==v: return ("q",a)
    ui=inv(u); w=mul(v,ui); c=typ(w)
    if c in bad: return None
    opts=[(a,b,u,v),(b,a,v,u)]
    if sum(c)-len(c)<=4:
        vi,wi=inv(v),inv(w)
        opts.extend([(a,c,ui,w),(c,a,w,ui),(b,c,vi,wi),(c,b,wi,vi)])
    ab=min(o[:2] for o in opts)
    return ("x",min(canon(p,q) for a,b,p,q in opts if (a,b)==ab))
def swaps(m):
    for i,j in it.combinations(range(m),2): yield i,j,1
    if m<16:
        for i in range(m): yield i,m,16-m
    if m<15: yield m,m+1,math.comb(16-m,2)

ids={}; rows=[]; rhs=[]
def vid(k): return ids.setdefault(k,len(ids))
def sparse(rows,n):
    t=[(i,j,int(x)) for i,r in enumerate(rows) for j,x in r.items() if x]
    i,j,d=zip(*t)
    return coo_matrix((d,(i,j)),shape=(len(rows),n),dtype=np.int64).tocsr()
for s in U:
    u=perm(s,I)
    for h in G:
        for labels in placements(s,h):
            g=perm(h,labels); m=max(sum(s),max(labels)+1)
            r=Counter()
            for i,j,w in swaps(m):
                k=moment(u,swap(g,i,j))
                if k is not None: r[vid(k)]+=w
            if s: r[vid(("q",s))]-=1
            rows.append(r); rhs.append(int(not s))
n=len(ids); A=sparse(rows,n); b=np.array(rhs)
def solve(A,b):
    return linprog(np.zeros(A.shape[1]),A_eq=A,b_eq=b,bounds=(0,None),method="highs-ds",
                   options={"primal_feasibility_tolerance":1e-9,"dual_feasibility_tolerance":1e-9})
res=solve(A,b)
print("orbit LP",A.shape,A.nnz,res.status,res.message,"seconds",round(time.monotonic()-start,1),flush=True)

def exact(A,b,x):
    # Recover a rational basic solution by sparse integer elimination on its support.
    keep=set(np.flatnonzero(x>1e-12).tolist())
    M=[]; col={j:set() for j in keep}; rhs=list(map(int,b))
    for i in range(A.shape[0]):
        r={int(j):int(v) for j,v in zip(A.indices[A.indptr[i]:A.indptr[i+1]],
                                           A.data[A.indptr[i]:A.indptr[i+1]]) if j in keep and v}
        M.append(r)
        for j in r: col[j].add(i)
    active=set(range(len(M))); stack=[]
    while active:
        i=min(active,key=lambda i:(len(M[i]),i)); active.remove(i); r=M[i]
        if not r:
            if rhs[i]: return None
            continue
        j=min(r,key=lambda j:(len(col[j]),abs(r[j]),j)); a=r[j]
        for k in r: col[k].remove(i)
        for l in list(col[j]):
            row=M[l]; c=row[j]; g=math.gcd(a,c); e=a//g; f=c//g
            nr={k:e*row.get(k,0)-f*r.get(k,0) for k in row.keys()|r.keys()}
            nr={k:v for k,v in nr.items() if v}
            v=e*rhs[l]-f*rhs[i]
            g=math.gcd(v,*nr.values()) if nr else abs(v)
            if g>1: nr={k:t//g for k,t in nr.items()}; v//=g
            for k in row.keys()-nr.keys(): col[k].remove(l)
            for k in nr.keys()-row.keys(): col[k].add(l)
            M[l]=nr; rhs[l]=v
        stack.append((i,j))
    y=[F(0)]*A.shape[1]
    piv={j for i,j in stack}
    for j in keep-piv: y[j]=F(float(x[j])).limit_denominator(10**9)
    for i,j in reversed(stack):
        y[j]=(F(rhs[i])-sum(v*y[k] for k,v in M[i].items() if k!=j))/M[i][j]
    if min(y)<0: return None
    for i in range(A.shape[0]):
        assert sum(int(A.data[t])*y[A.indices[t]] for t in range(A.indptr[i],A.indptr[i+1]))==b[i]
    return y
def summary(y):
    print("q",[(s,str(y[ids['q',s]])) for s in U[1:]],"positive",sum(v>0 for v in y),
          "max denom bits",max(v.denominator.bit_length() for v in y),flush=True)
if not res.success: raise SystemExit
y=exact(A,b,res.x)
print("base exact feasibility",y is not None,flush=True)
if y is not None: summary(y)

# For the PSD test, impose a stronger sufficient condition first: the A6 moments
# are a mixture of incidence-vector outer products of actual local packings.
P=[p for p in it.permutations(range(6)) if sum(len(c)-1 for c in cycles(p))%2==0]
pidx={p:i for i,p in enumerate(P)}
types=[typ(p) for p in P]; ok=[i for i,s in enumerate(types) if s not in bad and s]
diff=np.array([[pidx[mul(p,inv(q))] for q in P] for p in P])
idx=np.full((360,360),-1,dtype=int); local=Counter()
for s in [(5,),(4,2),(3,3)]:
    u=perm(s,I)
    keyv={}
    for j in ok:
        k=moment(u,P[j]+I[6:])
        if k is not None: keyv[P[j]]=ids[k]
    for i in ok:
        if types[i]!=s: continue
        local[ids["q",s]]+=1
        L=[a for c in cycles(P[i]) for a in c]
        L+=sorted(set(range(6))-set(L)); L=tuple(L)
        for j in ok:
            p=mul(mul(L,P[j]),inv(L))
            if p not in keyv: continue
            k=keyv[p]; idx[i,j]=k
            if i!=j: local[k]+=1
assert np.array_equal(idx,idx.T)
neighbors=[{j for j in range(360) if types[diff[j,i]] not in bad and j!=i} for i in range(360)]
rng=random.Random(161203)
vectors={}; universe=list(range(360))
def add(D):
    r=Counter()
    for a in D:
        V=[diff[b,a] for b in D if b!=a]
        for i in V: r[ids["q",types[i]]]+=1
        for i,j in it.combinations(V,2):
            k=int(idx[i,j]); assert k>=0
            r[k]+=2
    sig=(len(D),tuple(sorted(r.items())))
    vectors.setdefault(sig,tuple(D))
add([0])
for i in ok:
    add([0,i])
    for j in sorted(neighbors[0]&neighbors[i]):
        if i<j: add([0,i,j])
for _ in range(3500):
    size=rng.choice([4,5,6,7,8,9,10,12,16,24]); D=[0]; avail=set(ok)
    favored=rng.choice([(),(),(5,),(4,2),(3,3)])
    while avail and len(D)<size:
        choices=sorted(i for i in avail if types[i]==favored) if favored else []
        k=rng.choice(choices or sorted(avail)); D.append(k); avail.intersection_update(neighbors[k])
    add(D)
sigs=list(vectors); keys=sorted(local); rid={k:i+1 for i,k in enumerate(keys)}
link=[{} for _ in range(1+len(keys))]
for j,(d,pairs) in enumerate(sigs):
    link[0][j]=d
    for k,v in pairs: link[rid[k]][j]=v
left=[{}]+[{k:-local[k]} for k in keys]
B=bmat([[A,None],[sparse(left,n),sparse(link,len(sigs))]],format="csr")
bb=np.r_[b,1,np.zeros(len(keys),dtype=int)]
print("A6 mixture LP",B.shape,"local coordinates",len(keys),"packing profiles",len(sigs),flush=True)
r=solve(B,bb)
print("mixture status",r.status,r.message,"seconds",round(time.monotonic()-start,1),flush=True)
if r.success:
    yy=exact(B,bb,r.x)
    print("rational PSD-by-mixture witness",yy is not None,flush=True)
    if yy is not None:
        summary(yy)
        print("mixture support",[(len(vectors[sigs[j]]),j) for j,v in enumerate(yy[n:]) if v])
        print("exact mixed total weight",sum(d*v for (d,s),v in zip(sigs,yy[n:])),
              "max moment",max(yy[:n]),"seconds",round(time.monotonic()-start,1))
```
