```python
from itertools import combinations, permutations
from collections import Counter, deque
from functools import lru_cache
from fractions import Fraction as F
import math, hashlib
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog

I = tuple(range(16))
U = [(), (5,), (4,2), (3,3), (3,2,2), (2,2,2,2)]
G = [(4,), (3,2), (2,2,2)]
bad = {(3,), (2,2)}
def mul(p,q): return tuple(q[i] for i in p)
@lru_cache(32768)
def inv(p): return tuple(p.index(i) for i in range(len(p)))
@lru_cache(65536)
def typ(p):
    seen=set(); lens=[]
    for i,j in enumerate(p):
        if i==j or i in seen: continue
        a=i; k=0
        while a not in seen:
            seen.add(a); k+=1; a=p[a]
        lens.append(k)
    return tuple(sorted(lens,reverse=True))
def perm(s,L):
    p=list(I); j=0
    for d in s:
        c=L[j:j+d]; j+=d
        for a,b in zip(c,c[1:]+c[:1]): p[a]=b
    return tuple(p)
def swap(p,i,j):
    q=list(p); q[i],q[j]=q[j],q[i]; return tuple(q)
def gens(s):
    m=sum(s); j=last=0
    for d in s:
        a=list(range(m)); a[j:j+d]=a[j+1:j+d]+[j]
        yield tuple(a)
        if last==d:
            a=list(range(m)); a[j-d:j+d]=a[j:j+d]+a[j-d:j]
            yield tuple(a)
        last=d; j+=d
def placements(s,h):
    m,k=sum(s),sum(h); L=[p+(-1,) for p in gens(s)]; R=list(gens(h))
    z=(-1,)*k; seen={z}; Q=deque([z])
    while Q:
        z=Q.popleft(); fresh=iter(range(m,m+k))
        yield tuple(a if a>=0 else next(fresh) for a in z)
        for i in range(k):
            if z[i]>=0: continue
            for y in range(m):
                if y in z: continue
                w=z[:i]+(y,)+z[i+1:]
                if w in seen: continue
                seen.add(w); Q.append(w); stack=[w]
                while stack:
                    v=stack.pop()
                    nxt=[tuple(p[a] for a in v) for p in L]
                    nxt.extend(tuple(v[a] for a in p) for p in R)
                    for g in nxt:
                        if g not in seen: seen.add(g); stack.append(g)
@lru_cache(49152)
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
    for i,j in combinations(range(m),2): yield i,j,1
    if m<16:
        for i in range(m): yield i,m,16-m
    if m<15: yield m,m+1,math.comb(16-m,2)

ids={}; rows=[]; rhs=[]
def vid(k): return ids.setdefault(k,len(ids))
for s in U:
    u=perm(s,I)
    for h in G:
        for labels in placements(s,h):
            g=perm(h,labels); r=Counter()
            for i,j,w in swaps(max(sum(s),max(labels)+1)):
                k=moment(u,swap(g,i,j))
                if k is not None: r[vid(k)]+=w
            if s: r[vid(("q",s))]-=1
            rows.append({j:x for j,x in r.items() if x}); rhs.append(int(not s))
n=len(ids)
q=dict(zip(U[1:],[F(1,114)]*3+[F(53,6270),F(9,1045)]))

# Uniform compatible four-subsets of A6 containing the identity.
P=[p for p in permutations(range(6)) if typ(p) in U[1:4]]
shapes=[typ(p) for p in P]; card=Counter(shapes); m=len(P)
adj=np.array([[int(i!=j and typ(mul(p,inv(v))) not in bad) for j,v in enumerate(P)]
              for i,p in enumerate(P)],dtype=np.int64)
common=adj@adj
assert np.array_equal(adj,adj.T)
twice=(adj*common).sum(axis=1)
assert all(twice%2==0)
inc=twice//2
assert sum(inc)%3==0
total=int(sum(inc)//3)
counts={s:int(inc[shapes.index(s)]) for s in card}
assert all(inc[i]==counts[s] for i,s in enumerate(shapes))
print("rooted four-packings",total,"incidences by type",counts,"type sizes",card,flush=True)

# For distinct compatible 0,u,v, the count is their number of common fourth points.
local={}
for s in U[1:4]:
    u=perm(s,I); i=P.index(u[:6])
    for j,p in enumerate(P):
        if not adj[i,j]: continue
        k=ids[moment(u,p+I[6:])]; v=int(common[i,j])
        assert local.setdefault(k,v)==v
print("distinct local off-diagonal coordinates",len(local),flush=True)

def exact(M,b,x):
    keep=set(np.flatnonzero(x>1e-12).tolist())
    R=[{j:v for j,v in r.items() if j in keep} for r in M]
    b=b[:]; C={j:set() for j in keep}
    for i,r in enumerate(R):
        for j in r: C[j].add(i)
    active=set(range(len(R))); stack=[]
    while active:
        i=min(active,key=lambda i:(len(R[i]),i)); active.remove(i); r=R[i]
        if not r:
            if b[i]: return
            continue
        j=min(r,key=lambda j:(len(C[j]),abs(r[j]),j)); a=r[j]
        for k in r: C[k].remove(i)
        for t in list(C[j]):
            z=R[t]; c=z[j]; g=math.gcd(a,c); e=a//g; f=c//g
            nz={k:e*z.get(k,0)-f*r.get(k,0) for k in z.keys()|r.keys()}
            nz={k:v for k,v in nz.items() if v}
            v=e*b[t]-f*b[i]
            g=math.gcd(v,*nz.values()) if nz else abs(v)
            if g>1: nz={k:w//g for k,w in nz.items()}; v//=g
            for k in z.keys()-nz.keys(): C[k].remove(t)
            for k in nz.keys()-z.keys(): C[k].add(t)
            R[t]=nz; b[t]=v
        stack.append((i,j))
    y=[F(0)]*n
    for j in keep-{j for _,j in stack}: y[j]=F(float(x[j])).limit_denominator(10**9)
    for i,j in reversed(stack):
        y[j]=(F(b[i])-sum(v*y[k] for k,v in R[i].items() if k!=j))/R[i][j]
    return y

for alpha in [F(3,4),F(5,7),F(7,10),F(8,11),F(71,100),F(4,5)]:
    beta={s:card[s]*(q[s]-alpha*counts[s]/total) for s in card}
    single=1-alpha-sum(beta.values())
    if min([single,*beta.values()])<0: continue
    pins={ids["q",s]:v for s,v in q.items()}
    pins.update({k:alpha*v/total for k,v in local.items()})
    M=[{j:v for j,v in r.items() if j not in pins} for r in rows]
    b=[F(v)-sum(x*pins[j] for j,x in r.items() if j in pins) for r,v in zip(rows,rhs)]
    i,j,d=zip(*((i,j,v) for i,r in enumerate(M) for j,v in r.items()))
    A=coo_matrix((d,(i,j)),shape=(len(M),n)).tocsr()
    res=linprog(np.zeros(n),A_eq=A,b_eq=np.array(b,dtype=float),bounds=(0,None),method="highs-ds",
                options={"primal_feasibility_tolerance":1e-9,"dual_feasibility_tolerance":1e-9})
    print("four-set weight",alpha,"LP status",res.status,flush=True)
    if not res.success: continue
    scales=[v.denominator for v in b]
    y=exact([{j:x*scale for j,x in r.items()} for r,scale in zip(M,scales)],
            [v.numerator for v in b],res.x)
    if y is None: continue
    for j,v in pins.items(): y[j]=v
    if min(y)<0: continue
    assert max(y)<=1 and all(sum(v*y[j] for j,v in r.items())==v0 for r,v0 in zip(rows,rhs))
    print("exact witness: singleton",single,"pairs by type",beta,"quadruples",alpha)
    print("q",q,"rows",len(rows),"coordinates",n,"nonzero",sum(v!=0 for v in y),
          "max denominator bits",max(v.denominator.bit_length() for v in y))
    print("sha256 (newline-joined Fraction strings in insertion order, no trailing newline)",
          hashlib.sha256("\n".join(map(str,y)).encode("ascii")).hexdigest())
    break
```
