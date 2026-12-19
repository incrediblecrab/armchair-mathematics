```python
from itertools import permutations, combinations
from functools import lru_cache, reduce
from collections import Counter
from math import factorial as fac, prod, gcd
from hashlib import sha256
from time import monotonic
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import milp, Bounds, LinearConstraint

# Bounded integer feasibility beyond size 55. The six edges form a star:
# 4 is its center, 5+i its leaf for marked cycle i, and 11..15 are unused.
# Keep the center marker distinct: unlike identifying the endpoints of
# disjoint edges, this does not force every double-count LHS to be even.
I=bytes(range(16)); T=list(combinations(range(16),2))
P=list(permutations(range(4))); W=[(0,)+s for s in permutations((1,2,3))]
def canon(g,m):
    a=bytearray(I); seen=(1<<m)-1; k=m
    for i in range(m):
        j,v=i,g[i]
        while v>=m:
            seen|=1<<v; a[j]=k; j,k,v=k,k+1,g[v]
        a[j]=v
    ds=[]
    for i in range(m,16):
        if seen>>i&1 or g[i]==i: continue
        j,d=i,0
        while not (seen>>j&1):
            seen|=1<<j; j,d=g[j],d+1
        ds.append(d)
    for d in sorted(ds):
        for j in range(k,k+d-1): a[j]=j+1
        a[k+d-1]=k;k+=d
    return bytes(a)
@lru_cache(None)
def sz(g,m):
    seen=0;c=Counter()
    for i in range(16):
        if seen>>i&1:continue
        j,d,b=i,0,False
        while not (seen>>j&1):
            seen|=1<<j;b|=j<m;j,d=g[j],d+1
        if not b:c[d]+=1
    return fac(16-m)//prod(d**v*fac(v) for d,v in c.items())
def parts(k,lo=2):
    if not k:yield ()
    for i in range(lo,k+1):
        for s in parts(k-i,i):yield (i,)+s
def gaps(k,m):
    if m==1:yield (k,)
    else:
        for i in range(k+1):
            for s in gaps(k-i,m-1):yield (i,)+s
def odds(m,cap):
    sig=[[],[]]
    for s in permutations(range(m)):
        sig[sum(i>j for i,j in combinations(s,2))&1].append(s)
    u=16-m
    for k in range(u+1):
        for r in range(k+1):
            for ls in parts(k-r):
                z=fac(u-k)*prod(d**a*fac(a) for d,a in Counter(ls).items())
                if fac(u)//z>cap:continue
                for ds in gaps(r,m):
                    for s in sig[(1-k+len(ls))%2]:
                        a=bytearray(I);v=m
                        for i,d in enumerate(ds):
                            j=i
                            for _ in range(d):a[j]=v;j,v=v,v+1
                            a[j]=s[i]
                        for d in ls:
                            for j in range(v,v+d-1):a[j]=j+1
                            a[v+d-1]=v;v+=d
                        yield bytes(a)
@lru_cache(None)
def fibers(o):
    f=Counter()
    for p in range(4,16):
        a=bytearray(o);a[4],a[p]=a[p],a[4]
        a=bytes(p if j==4 else 4 if j==p else j for j in a)
        f[canon(a,5)]+=1
    assert all(12*sz(b,5)==v*sz(o,4) and canon(b,4)==o for b,v in f.items())
    return f
@lru_cache(None)
def nb(g,m):
    a=bytearray(g);c=Counter()
    for i,j in T:
        a[i],a[j]=a[j],a[i];c[canon(a,m)]+=1;a[i],a[j]=a[j],a[i]
    r={}
    for b,v in c.items():
        w,t=divmod(sz(g,m)*v,sz(b,m));assert not t
        r[b]=w
    return r
def cyc(*ww):
    a=bytearray(I)
    for w in ww:
        for i,j in zip(w,w[1:]+w[:1]):a[i]=j
    return bytes(a)
pin={}
for i,w in enumerate(W):
    pin[canon(cyc(w,(4,5)),4)]=i
    for k in range(4):pin[canon(cyc(w[:k+1]+(4,)+w[k+1:]),4)]=-1
pi=[bytes(p)+I[4:] for p in P]
rowmap=[]
for p in P:
    r=[]
    for w in W:
        u=tuple(p[i] for i in w);j=u.index(0);r.append(W.index(u[j:]+u[:j]))
    rowmap.append(r)
@lru_cache(None)
def img(g,m,h):
    p=pi[h];a=bytearray(I)
    for i,j in enumerate(g):a[p[i]]=p[j]
    return canon(a,m)
# Marker types -1=four-marker parent; 0..5=leaf; 6=unused; 7=root.
def box(k):
    t,g=k;o=canon(g,4)
    if o==I:return 1,1
    if sum(i!=v for i,v in enumerate(o)) in (3,4):return 0,0
    if o in pin:
        i=pin[o]
        v=int(i>=0 and (t==-1 or ((g[4]!=4)==(t==7 or t==i))))
        return v,v
    return 0,sz(g,4 if t==-1 else 5)

def run(cap,sub,seconds):
    start=monotonic()
    group=[h for h,p in enumerate(P) if sub==4 or p[0]==0]
    @lru_cache(None)
    def key(t,g):
        rt=min(rowmap[h][t] for h in group) if 0<=t<6 else t
        hs=[h for h in group if not 0<=t<6 or rowmap[h][t]==rt]
        return rt,min(img(g,4 if t==-1 else 5,h) for h in hs)
    Q5=sorted(odds(5,cap))
    Q4=sorted(set(odds(4,cap))|{canon(q,4) for q in Q5})
    O=sorted({o for q in Q4 for o in nb(q,4)})
    eq={}; keys=[]; ids={}; lo=[];hi=[]
    def add(terms,b):
        r=Counter()
        for k,a in terms:
            if k not in ids:
                ids[k]=len(keys);keys.append(k)
                l,u=box(k);lo.append(l);hi.append(u)
            j=ids[k]
            if lo[j]==hi[j]:b-=a*lo[j]
            else:r[j]+=a
        z=sorted((j,v) for j,v in r.items() if v)
        if not z:
            assert b==0
            return
        d=reduce(gcd,(abs(v) for _,v in z))
        if z[0][1]<0:d=-d
        assert b%d==0,("auxiliary symmetry divisibility",b,d)
        z=tuple((j,v//d) for j,v in z);b//=d
        if z in eq:assert eq[z]==b
        eq[z]=b
    for q in Q4:
        add(((key(-1,g),a) for g,a in nb(q,4).items()),sz(q,4))
    # Root coverage follows by the checked double count from the four row
    # and all other markers. Don't feed these redundant rows to the MIP.
    reps=sorted({key(t,I)[0] for t in range(7)})
    for t in reps:
        for q in Q5:
            add(((key(t,g),a) for g,a in nb(q,5).items()),sz(q,5))
    for o in O:
        f=fibers(o);x=key(-1,o)
        for t in reps:
            add([(key(t,b),1) for b in f]+[(x,-1)],0)
        for b,v in f.items():
            add([(key(t,b),1) for t in range(6)]+[(key(6,b),5),(key(7,b),1),(x,-v)],0)
    # Exact domain propagation: every equation tightened in both directions.
    work=list(eq.items()); touched=0
    for it in range(80):
        changed=0
        for r,b in work:
            mn=sum(a*(lo[j] if a>0 else hi[j]) for j,a in r)
            mx=sum(a*(hi[j] if a>0 else lo[j]) for j,a in r)
            if not mn<=b<=mx:
                print("auxiliary-symmetry interval contradiction",it,mn,b,mx,flush=True)
                return "blocked"
            for j,a in r:
                l,u=lo[j],hi[j]
                if a>0:
                    nl=max(l,u-((mx-b)//a));nu=min(u,l+(b-mn)//a)
                else:
                    nl=max(l,u-(b-mn)//(-a));nu=min(u,l+(mx-b)//(-a))
                if (l,u)!=(nl,nu):
                    assert nl<=nu
                    changed+=1;lo[j]=nl;hi[j]=nu
        touched+=changed
        if not changed:break
    free=[j for j in range(len(keys)) if lo[j]!=hi[j]];ix={j:i for i,j in enumerate(free)}
    eq2={}
    for r,b in work:
        b-=sum(a*lo[j] for j,a in r if j not in ix)
        z=tuple((ix[j],a) for j,a in r if j in ix)
        if not z:
            assert b==0
            continue
        d=reduce(gcd,(abs(a) for j,a in z))
        if b%d:
            print("auxiliary-symmetry reduced row divisibility",b,d,flush=True)
            return "blocked"
        z=tuple((j,a//d) for j,a in z);b//=d
        if z in eq2 and eq2[z]!=b:
            print("auxiliary-symmetry reduced duplicate conflict",flush=True)
            return "blocked"
        eq2[z]=b
    piv={};rr=[];cc=[];vv=[];rhs=[]
    for z,b in eq2.items():
        y=b&1
        for j,a in z:
            if a&1:y^=1<<(j+1)
            rr.append(len(rhs));cc.append(j);vv.append(a)
        rhs.append(b)
        while y>1:
            k=y.bit_length()
            if k not in piv:piv[k]=y;break
            y^=piv[k]
        if y==1:
            print("auxiliary-symmetry mod-2 contradiction",len(rhs),flush=True)
            return "blocked"
    M=coo_matrix((np.array(vv,dtype=float),(rr,cc)),shape=(len(rhs),len(free))).tocsc()
    print("star cap/group",cap,len(group),"odd 4/5",len(Q4),len(Q5),
          "propagation tightenings",touched,"free matrix",M.shape,M.nnz,
          "GF2 rank",len(piv),"build sec",round(monotonic()-start,1),flush=True)
    opt={"time_limit":seconds,"mip_rel_gap":1.0}
    res=milp(np.zeros(len(free)),integrality=np.ones(len(free)),
             bounds=Bounds([lo[j] for j in free],[hi[j] for j in free]),
             constraints=LinearConstraint(M,rhs,rhs),options=opt)
    print("solver",res.status,res.message,"elapsed",round(monotonic()-start,1),flush=True)
    if res.x is None:return "unknown" if res.status!=2 else "blocked"
    x=lo.copy()
    for j,w in zip(free,res.x):x[j]=int(round(w))
    # Independent expansion and exact integer verification, including
    # every redundant equality omitted from the solver.
    def val(t,g):
        k=key(t,g);v=x[ids[k]];l,u=box((t,g))
        assert l<=v<=u
        return v
    for q in Q4:
        assert sum(a*val(-1,o) for o,a in nb(q,4).items())==sz(q,4)
    markers=list(range(6))+[6]*5+[7]
    for q in Q5:
        for t in set(markers):
            assert sum(a*val(t,b) for b,a in nb(q,5).items())==sz(q,5)
    for o in O:
        f=fibers(o);v=val(-1,o)
        for t in set(markers):assert sum(val(t,b) for b in f)==v
        for b,m in f.items():assert sum(val(t,b) for t in markers)==m*v
    payload=b''.join(bytes([t+1])+g+x[ids[t,g]].to_bytes(8,'big') for t,g in sorted(keys))
    print("EXACT BOUNDED STAR PASS",cap,"raw coverage rows",len(Q4)+12*len(Q5),
          "four parents",len(O),"five suborbits",sum(len(fibers(o)) for o in O),
          "positive compressed coordinates",sum(v>0 for v in x),
          "SHA256",sha256(payload).hexdigest(),flush=True)
    return "pass"

for cap,secs in [(110,50),(330,45),(2000,75)]:
    result=run(cap,4,secs)
    if result=="blocked" and cap==110:result=run(cap,3,50)
    if result!="pass":break
```
