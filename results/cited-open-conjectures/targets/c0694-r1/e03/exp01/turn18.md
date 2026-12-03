```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations, product
from math import factorial, prod
import numpy as np
import sympy as sp
import networkx as nx
from scipy.optimize import milp, Bounds, LinearConstraint
from scipy.sparse import coo_matrix, vstack

# Couple ALL cycle-type equations about BOTH pins to the actual local
# centralizer-orbit equations. Retain integer counts and exact orbit
# capacities throughout. A capacitated integral flow completes the
# nonlocal counts; a failed min-cut becomes a constraint on the local ILP.
N=16
I=bytes(range(N))
T=tuple(combinations(range(N),2))
F=factorial(16)
total=factorial(14)

@lru_cache(None)
def parts(n,cap=16):
    if not n:
        return ((),)
    return tuple((a,)+q for a in range(min(n,cap),0,-1) for q in parts(n-a,a))

def typ(*a):
    return tuple(sorted(a+(1,)*(16-sum(a)),reverse=True))

@lru_cache(None)
def size(q):
    return F//prod(a**m*factorial(m) for a,m in Counter(q).items())

def ctype(g):
    mask=65535; out=[]
    while mask:
        i=(mask&-mask).bit_length()-1;j=i;d=0
        while True:
            mask^=1<<j;d+=1;j=g[j]
            if j==i:
                break
        out.append(d)
    return tuple(sorted(out,reverse=True))

def swap(g,i,j):
    a=bytearray(g);a[i],a[j]=a[j],a[i]
    return bytes(a)

P=sorted(parts(16),key=lambda p:(16-p.count(1),p),reverse=True)
E=[q for q in P if len(q)%2==0]
D=[q for q in P if len(q)%2]
ei={q:i for i,q in enumerate(E)}
di={q:i for i,q in enumerate(D)}
sz=np.array(list(map(size,E)),dtype=np.int64)
A=sp.zeros(len(D),len(E))
for j,p in enumerate(E):
    for i,a in enumerate(p):
        for d in range(1,a//2+1):
            t=p[:i]+p[i+1:]+(d,a-d)
            A[di[tuple(sorted(t,reverse=True))],j]+=a if d*2!=a else a//2
        for h in range(i+1,len(p)):
            b=p[h]
            t=p[:i]+p[i+1:h]+p[h+1:]+(a+b,)
            A[di[tuple(sorted(t,reverse=True))],j]+=a*b
b=sp.Matrix(list(map(size,D)))
M=A.copy();rhs=b.copy()
for q,y in [(typ(),1),(typ(3),0),(typ(2,2),0)]:
    w=sp.zeros(1,len(E));w[ei[q]]=1
    M=M.col_join(w);rhs=rhs.col_join(sp.Matrix([y]))
R,piv=M.row_join(rhs).rref()
free=[i for i in range(len(E)) if i not in piv]
assert [E[i] for i in free]==[typ(5,3),typ(4,4),typ(7),typ(3,3),typ(5)]
u=sp.zeros(len(E),1); V=sp.zeros(len(E),5)
for i,j in enumerate(piv):
    u[j]=R[i,-1]
    for h,t in enumerate(free):
        V[j,h]=-R[i,t]
for h,t in enumerate(free):
    V[t,h]=1
origin=sp.Matrix([0,3,0,0,0])
L=sp.Matrix([[12,0,9,0,0],[0,9,1,0,1],[0,0,1,0,0],
             [0,0,0,4,1],[0,0,0,0,2]])
x0=u+V*origin; B=V*L
assert all(x.is_Integer for x in [*x0,*B])
fixed={ei[typ()],ei[typ(3)],ei[typ(2,2)]}
ix=[i for i in range(len(E)) if i not in fixed]
# Choose one well-inside integer marginal with both second-center types
# present. Scale each inequality by its natural uniform class count.
base=np.array(list(x0),dtype=float)
H=np.array(B.tolist(),dtype=float)
scale=sz[ix]/120
G=np.column_stack((H[ix]/scale[:,None],-np.ones(len(ix))))
r=milp([0,0,0,0,0,-1],integrality=[1]*5+[0],
       bounds=Bounds([-np.inf]*5+[0],[np.inf]*5+[1]),
       constraints=LinearConstraint(G,-base[ix]/scale,np.inf),
       options={"time_limit":10,"mip_rel_gap":0.001})
assert r.x is not None,r.message
a=x0+B*sp.Matrix([int(round(t)) for t in r.x[:5]])
assert M*a==rhs and sum(a)==total and all(0<=x<=s for x,s in zip(a,sz))
a=np.array(list(a),dtype=np.int64)
print("exact common marginal: free counts",a[free].tolist(),
      "a5",a[ei[typ(5)]],"a42",a[ei[typ(4,2)]],flush=True)

@lru_cache(None)
def chi(b,p):
    if not p:
        return 1
    return sum((-1)**sum(t<j<h for j in b) *
               chi(tuple(sorted(b[:i]+(t,)+b[i+1:],reverse=True)),p[1:])
               for i,h in enumerate(b) if (t:=h-p[0])>=0 and t not in b)
X=np.array([[chi(tuple((p[i] if i<len(p) else 0)+15-i for i in range(16)),q)
             for q in E] for p in P],dtype=object)
dims=X[:,ei[typ()]]
assert all(F%int(x)==0 for x in dims)

def branch(mark):
    k=sum(mark);c=bytearray(I);off=0
    for z in mark:
        for i in range(z):
            c[off+i]=off+(i+1)%z
        off+=z
    c=bytes(c);inv=bytes(sorted(range(16),key=c.__getitem__))
    rots=[]
    for shifts in product(*(range(d) for d in mark)):
        f=[];off=0
        for z,s in zip(mark,shifts):
            f.extend(off+(i+s)%z for i in range(z));off+=z
        rots.append((f,sorted(range(k),key=f.__getitem__)))

    @lru_cache(None)
    def canon(raw):
        vs={bytes(16*f[raw[i]>>4]+(raw[i]&15) for i in ri) for f,ri in rots}
        return min(vs),len(vs)

    rep={};sizes={}
    def key(g):
        used=(1<<k)-1;raw=bytearray(k)
        for i in range(k):
            j=g[i];h=0
            while j>=k:
                used|=1<<j;h+=1;j=g[j]
            raw[i]=16*j+h
        head,m=canon(bytes(raw))
        mask=65535^used;tail=[]
        while mask:
            i=(mask&-mask).bit_length()-1;j=i;h=0
            while True:
                mask^=1<<j;h+=1;j=g[j]
                if j==i:
                    break
            tail.append(h)
        v=head+bytes(sorted(tail))
        if v not in rep:
            rep[v]=bytes(g)
            sizes[v]=factorial(16-k)*m//prod(
                h**s*factorial(s) for h,s in Counter(tail).items())
        return v

    @lru_cache(None)
    def moves(v):
        g=rep[v]
        return Counter(key(swap(g,i,j)) for i,j in T)

    idv=key(I);cv=key(c)
    rows=set()
    for start in (idv,cv):
        shell={start}
        for h in range(1,4):
            shell={w for v in shell for w in moves(v)}
            if h%2:
                rows.update(shell)
    radiusrows=len(rows)
    # Include every odd permutation supported entirely on the marked
    # letters, and every such permutation times an exterior transposition.
    for q in permutations(range(k)):
        g=bytes(q)+I[k:]
        if (16-len(ctype(g)))%2:
            rows.add(key(g))
        else:
            rows.add(key(swap(g,k,k+1)))
    rows=sorted(rows)
    cols=sorted(set().union(*(moves(v).keys() for v in rows)))
    pos={w:j for j,w in enumerate(cols)}
    ri=[];ci=[];da=[]
    for i,v in enumerate(rows):
        for w,h in moves(v).items():
            m,rem=divmod(sizes[v]*h,sizes[w])
            assert not rem and 1<=m<=120
            ri.append(i);ci.append(pos[w]);da.append(m)
    Q=coo_matrix((np.array(da,dtype=np.int64),(ri,ci)),shape=(len(rows),len(cols))).tocsr()
    rvec=np.array([sizes[v] for v in rows],dtype=np.int64)
    lo=np.zeros(len(cols),dtype=np.int64)
    hi=np.array([sizes[w] for w in cols],dtype=np.int64)
    U=[];W=[]
    for j,w in enumerate(cols):
        g=rep[w]
        U.append(ei[ctype(g)])
        W.append(ei[ctype(bytes(inv[t] for t in g))])
        if w in (idv,cv):
            lo[j]=hi[j]=1
        elif min(sum(x!=y for x,y in zip(g,p)) for p in (I,c))<5:
            hi[j]=0
    U=np.array(U);W=np.array(W)
    # Exact connection coefficients for capacities of ordered type pairs.
    G=X.T@((np.array([F//int(x) for x in dims],dtype=object)*X[:,ei[typ(*mark)]])[:,None]*X)
    J=G*sz.astype(object)[:,None]*sz.astype(object)[None,:]
    assert np.all(J%(F*F)==0)
    J=(J//(F*F)).astype(np.int64)
    assert np.array_equal(J.sum(axis=0),sz) and np.array_equal(J,J.T)
    for i,j,w in zip(U,W,cols):
        J[i,j]-=sizes[w]
    assert np.all(J>=0)
    n=len(E);nc=len(cols)
    Z=coo_matrix((np.ones(2*nc,dtype=np.int64),
                  (np.r_[U,n+W],np.tile(np.arange(nc),2))),shape=(2*n,nc)).tocsr()
    C=vstack((Q,Z),format='csr')
    lb=np.r_[rvec,np.zeros(2*n,dtype=np.int64)]
    ub=np.r_[rvec,a,a]
    print("branch",mark,"odd H-rows",len(rows),"including",radiusrows,
          "radius-three rows; adjacent even H-orbits",nc,flush=True)
    for it in range(3):
        sol=milp(np.zeros(nc),integrality=np.ones(nc),bounds=Bounds(lo,hi),
                 constraints=LinearConstraint(C,lb,ub),
                 options={"time_limit":42,"mip_rel_gap":0})
        if sol.x is None:
            print("no verified local candidate:",sol.message,flush=True)
            return
        x=np.rint(sol.x).astype(np.int64)
        assert np.all(lo<=x) and np.all(x<=hi) and np.all(lb<=C@x) and np.all(C@x<=ub)
        marg=Z@x
        left=a-marg[:n];right=a-marg[n:]
        assert sum(left)==sum(right)
        net=nx.DiGraph()
        for i in range(n):
            net.add_edge(-1,i,capacity=int(left[i]))
            net.add_edge(n+i,-2,capacity=int(right[i]))
        for i,j in zip(*np.nonzero(J)):
            net.add_edge(int(i),n+int(j),capacity=int(J[i,j]))
        flow,f=nx.maximum_flow(net,-1,-2)
        if flow==sum(left):
            y=np.zeros((n,n),dtype=np.int64)
            for i,j in zip(*np.nonzero(J)):
                y[i,j]=f[int(i)][n+int(j)]
            assert np.all(y>=0) and np.all(y<=J)
            assert np.array_equal(y.sum(axis=1),left) and np.array_equal(y.sum(axis=0),right)
            assert np.array_equal(Q@x,rvec) and sum(x)+int(y.sum())==total
            # Each integer y_ij <= remaining capacity can be distributed
            # greedily over the remaining H-orbits of that pair, respecting
            # every individual upper bound. These orbits touch no local row.
            print("EXACT simultaneous bounded integer projection: 226 class rows and",
                  len(rows),"mixed orbit rows; local centers",int(sum(x)),
                  "flow completion",int(flow),"nonzero completion pairs",
                  np.count_nonzero(y),"cut rounds",it,flush=True)
            return
        cut,(src,sink)=nx.minimum_cut(net,-1,-2)
        lset=np.array([i in src for i in range(n)])
        rset=np.array([n+i in src for i in range(n)])
        new=lset[U].astype(np.int64)-rset[W].astype(np.int64)
        bound=int(a[lset].sum()-a[rset].sum()-J[np.ix_(lset,~rset)].sum())
        assert new@x<bound
        C=vstack((C,coo_matrix(new.reshape(1,-1))),format="csr")
        lb=np.r_[lb,bound];ub=np.r_[ub,total]
        print("adding verified transport cut, deficit",int(sum(left)-cut),flush=True)

for mark in [(5,),(4,2)]:
    branch(mark)
```
