```python
from itertools import permutations, combinations
from collections import Counter
from functools import lru_cache
from math import factorial as fac, prod, gcd
from functools import reduce
from hashlib import sha256
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import milp, Bounds, LinearConstraint

# A bounded integer test with the double counts actually imposed, not just
# checked as row identities. Start with the disjoint-six-edge assignment.
# For witness-finding only, identify coordinates under its automorphisms.
N=16
I=bytes(range(N))
T=list(combinations(range(N),2))
P=list(permutations(range(4)))
W=[(0,)+s for s in permutations((1,2,3))]
def cyc(*ww):
    a=bytearray(I)
    for w in ww:
        for i,j in zip(w,w[1:]+w[:1]): a[i]=j
    return bytes(a)
def canon(g,m):
    a=bytearray(I); seen=(1<<m)-1; k=m
    for i in range(m):
        j,v=i,g[i]
        while v>=m:
            seen|=1<<v
            a[j]=k
            j,k,v=k,k+1,g[v]
        a[j]=v
    ds=[]
    for i in range(m,N):
        if seen>>i&1 or g[i]==i: continue
        v,d=i,0
        while not (seen>>v&1):
            seen|=1<<v
            v,d=g[v],d+1
        ds.append(d)
    for d in sorted(ds):
        for j in range(k,k+d-1): a[j]=j+1
        a[k+d-1]=k
        k+=d
    return bytes(a)
@lru_cache(None)
def sz(g,m):
    used=0; c=Counter()
    for i in range(N):
        if used>>i&1: continue
        j,d,mark=i,0,False
        while not (used>>j&1):
            used|=1<<j; mark|=j<m
            j,d=g[j],d+1
        if not mark: c[d]+=1
    return fac(N-m)//prod(d**v*fac(v) for d,v in c.items())
def parts(k,lo=2):
    if k==0: yield ()
    for i in range(lo,k+1):
        for s in parts(k-i,i): yield (i,)+s
def gaps(k,m):
    if m==1: yield (k,)
    else:
        for i in range(k+1):
            for s in gaps(k-i,m-1): yield (i,)+s
def odds(m,cap):
    sig=[[],[]]
    for s in permutations(range(m)):
        sig[sum(a>b for a,b in combinations(s,2))%2].append(s)
    u=N-m
    for k in range(u+1):
        for r in range(k+1):
            for ls in parts(k-r):
                den=fac(u-k)*prod(d**v*fac(v) for d,v in Counter(ls).items())
                if fac(u)//den>cap: continue
                for ds in gaps(r,m):
                    for s in sig[(1-k+len(ls))%2]:
                        a=bytearray(I); v=m
                        for i,d in enumerate(ds):
                            j=i
                            for _ in range(d):
                                a[j]=v; j,v=v,v+1
                            a[j]=s[i]
                        for d in ls:
                            for j in range(v,v+d-1): a[j]=j+1
                            a[v+d-1]=v; v+=d
                        yield bytes(a)
@lru_cache(None)
def nb(g,m):
    a=bytearray(g); c=Counter()
    for i,j in T:
        a[i],a[j]=a[j],a[i]
        c[canon(a,m)]+=1
        a[i],a[j]=a[j],a[i]
    r={}
    for h,v in c.items():
        b,z=divmod(sz(g,m)*v,sz(h,m))
        assert not z
        r[h]=b
    return r
@lru_cache(None)
def fiber(o):
    c=Counter()
    for i in range(4,N):
        a=bytearray(o); a[4],a[i]=a[i],a[4]
        a=bytes(i if j==4 else 4 if j==i else j for j in a)
        c[canon(a,5)]+=1
    assert all(canon(b,4)==o and 12*sz(b,5)==v*sz(o,4) for b,v in c.items())
    return c

R=[]
for p in P:
    r=[]
    for w in W:
        v=tuple(p[i] for i in w); j=v.index(0)
        r.append(W.index(v[j:]+v[:j]))
    R.append(r)
send=[[j for j in range(24) if R[j][i]==0] for i in range(6)]
maps=[bytes(p)+I[4:] for p in P]
@lru_cache(None)
def image(g,m,j):
    p=maps[j]; a=bytearray(I)
    for i,v in enumerate(g): a[p[i]]=p[v]
    return canon(a,m)
@lru_cache(None)
def X(o):
    return (4,min(image(o,4,h) for h in range(24)))
@lru_cache(None)
def Y(i,b):
    return (5,min(image(b,5,h) for h in send[i]))
pin={}
for i,w in enumerate(W):
    pin[canon(cyc(w,(4,5)),4)]=i
    for k in range(4):
        pin[canon(cyc(w[:k+1]+(4,)+w[k+1:]),4)]=-1
def bounds(key):
    m,g=key
    o=canon(g,4)
    if o==I: return (1,1)
    if sum(j!=v for j,v in enumerate(o)) in (3,4): return (0,0)
    if o in pin:
        i=pin[o]
        v=int(i>=0 and (m==4 or ((i==0)==(g[4]!=4))))
        return (v,v)
    return 0,sz(g,m)

def run(cap,seconds):
    q5=list(odds(5,cap))
    q4=sorted(set(odds(4,cap))|{canon(q,4) for q in q5})
    O=sorted({o for q in q4 for o in nb(q,4)})
    eq={}; variables={}
    def add(terms,rhs,kind):
        r=Counter()
        for k,a in terms:
            if k not in variables: variables[k]=len(variables)
            r[variables[k]]+=a
        rr=tuple(sorted((j,a) for j,a in r.items() if a))
        if rr in eq:
            assert eq[rr][0]==rhs
        else: eq[rr]=rhs,kind
    for q in q4:
        add(((X(o),a) for o,a in nb(q,4).items()),sz(q,4),"4row")
    for q in q5:
        add(((Y(0,b),a) for b,a in nb(q,5).items()),sz(q,5),"5row")
    for o in O:
        f=fiber(o)
        # One representative marker suffices for partition equations since
        # the marked S4 acts transitively on the six pairs of outside labels.
        add([(Y(0,b),1) for b in f]+[(X(o),-1)],0,"partition")
        for b,v in f.items():
            add([(Y(i,b),2) for i in range(6)]+[(X(o),-v)],0,"double")

    keys=list(variables)
    l,u=map(np.array,zip(*(bounds(k) for k in keys)))
    ix=[];jx=[];ax=[];rhs=[]
    for t,(r,(v,_)) in enumerate(eq.items()):
        for j,a in r: ix.append(t);jx.append(j);ax.append(a)
        rhs.append(v)
    A=coo_matrix((np.array(ax,dtype=np.int64),(ix,jx)),shape=(len(eq),len(keys))).tocsr()
    b=np.array(rhs,dtype=np.int64)
    print("cap",cap,"odd orbits 4/5",len(q4),len(q5),"variables",len(keys),
          "rows",Counter(k for _,k in eq.values()),"nnz",A.nnz,flush=True)
    # Exact mod-2 reduction before MILP, incorporating every double count.
    fixed=l==u
    d=b-A[:,fixed]@l[fixed]
    F=A[:,~fixed].tocsr()
    piv={}
    for i,(a,z) in enumerate(zip(F.indptr,F.indptr[1:])):
        v=int(d[i]%2)
        for j,c in zip(F.indices[a:z],F.data[a:z]):
            if c&1: v^=1<<(int(j)+1)
        while v>1:
            h=v.bit_length()
            if h not in piv:
                piv[h]=v; break
            v^=piv[h]
        if v==1:
            print("inconsistent mod 2 WITH auxiliary symmetry, first row",i,flush=True)
            return
    print("coupled GF(2) rank",len(piv),"consistent",flush=True)
    # Divide common row factors after substituting pinned variables.
    rr=[];cc=[];vv=[];dd=[]
    for i,(a,z) in enumerate(zip(F.indptr,F.indptr[1:])):
        D=reduce(gcd,(abs(int(t)) for t in F.data[a:z]),0)
        if D==0:
            assert not d[i];continue
        assert d[i]%D==0
        j=len(dd); dd.append(d[i]//D)
        for k,t in zip(F.indices[a:z],F.data[a:z]):
            rr.append(j);cc.append(k);vv.append(t//D)
    M=coo_matrix((np.array(vv,dtype=float),(rr,cc)),shape=(len(dd),sum(~fixed))).tocsc()
    res=milp(np.zeros(M.shape[1]),integrality=np.ones(M.shape[1]),
             bounds=Bounds(l[~fixed],u[~fixed]),
             constraints=LinearConstraint(M,dd,dd),
             options={"time_limit":seconds,"mip_rel_gap":0})
    print("MILP status",res.status,res.message,flush=True)
    if res.x is None: return
    x=l.copy();x[~fixed]=np.rint(res.x).astype(np.int64)
    assert np.array_equal(A@x,b) and np.all(l<=x) and np.all(x<=u)
    payload=b''.join(bytes([m])+g+int(x[variables[m,g]]).to_bytes(8,'big')
                     for m,g in sorted(keys))
    print("EXACT bounded witness:",np.count_nonzero(x),"positive coordinates;",
          "largest",x.max(),"SHA256",sha256(payload).hexdigest(),flush=True)
for cap,seconds in [(110,25),(330,45),(2000,95)]:
    run(cap,seconds)
```
