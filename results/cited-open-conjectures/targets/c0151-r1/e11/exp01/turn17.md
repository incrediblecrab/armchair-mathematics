```python
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations
from math import comb, factorial, prod
import numpy as np
from scipy import sparse

# Independent audit of the transfer from eight-slot residuals to ordinary
# adjacency matrices. Check flag classification on every labeled mask, and
# compare two integer computations of each entire expected Gram matrix.
def bit(i,j):
    i,j=sorted((int(i),int(j)))
    return 1 << (j*(j-1)//2+i)

def induced(H,slots):
    z=np.zeros_like(H)
    for j in range(len(slots)):
        for i in range(j):
            z|=((H&bit(slots[i],slots[j]))!=0).astype(H.dtype)*bit(i,j)
    return z

def forbidden(k):
    return [sum(bit(i,j) for i,j in combinations(s,2)) for s in combinations(range(k),5)]

def valid(H,k):
    ok=np.ones(H.shape,bool)
    for f in forbidden(k):
        ok&=(H&f)!=f
    return ok

def classifier(r,p):
    k=r+p; masks=np.arange(1<<comb(k,2),dtype=np.uint32)
    tab=np.full(len(masks),-1,np.int32); orders=[]
    if r in (0,2):
        canon=np.minimum.reduce([induced(masks,tuple(range(r))+pr)
                                 for pr in permutations(range(r,k))])
        for edge in ((None,) if not r else (0,1)):
            ok=valid(masks,k)
            if edge is not None:ok&=(masks&1)==edge
            opts=np.unique(canon[ok])
            tab[ok]=sum(orders)+np.searchsorted(opts,canon[ok])
            orders.append(len(opts))
    else:
        # Reconstruct the numbering used by the rational certificate.
        nr=comb(r,2);ns=1<<r
        gs=np.arange(1<<(comb(k,2)-nr),dtype=np.int32)
        P=np.array(list(permutations(range(r))));nb=np.arange(ns,dtype=np.int32)
        back=sum(((nb[None,:]>>P[:,i,None])&1)<<i for i in range(r))
        bp=np.array([[bit(i,j) for i,j in P[:,[a,b]]]
                     for b in range(r) for a in range(b)],np.uint32)
        root_seen=np.zeros(1<<nr,bool)
        def priv(j):
            a=back[j,gs%ns]
            if p==1:return a
            b=back[j,(gs//ns)%ns]
            return np.maximum(a,b)+ns*np.minimum(a,b)+(gs//(ns*ns))*ns*ns
        for t in range(1<<nr):
            if root_seen[t]:continue
            imgs=bp[[j for j in range(nr) if t>>j&1]].sum(0,dtype=np.uint32)
            roots,which=np.unique(imgs,return_index=True)
            root_seen[roots]=True
            if any((t&f)==f for f in forbidden(r)):continue
            red=np.minimum.reduce([priv(j) for j in np.flatnonzero(imgs==t)])
            ok=valid(t+(gs<<nr),k)
            opts=np.unique(red[ok])
            offset=sum(orders)
            for m,j in zip(roots,which):
                a=priv(j);legal=ok[a]
                tab[int(m)+(gs[legal]<<nr)]=offset+np.searchsorted(opts,red[a[legal]])
            orders.append(len(opts))

    # Independent reference: compute the least mask in each orbit by
    # propagating minima under adjacent transpositions, without using the
    # root-type tables, root automorphisms, or private encoding above.
    gens=[]
    for i in list(range(r-1) if r>=4 else ())+list(range(r,k-1)):
        perm=list(range(k));perm[i],perm[i+1]=perm[i+1],perm[i]
        gens.append(induced(masks,perm))
    ref=masks.copy()
    while True:
        old=ref.copy()
        for perm in gens:
            np.minimum(ref,ref[perm],out=ref)
        if np.array_equal(old,ref):break
    ok=valid(masks,k)
    assert np.array_equal(tab>=0,ok)
    # Check bijectivity, not just invariance under some permutations.
    u,ix=np.unique(tab[ok],return_index=True)
    representatives=ref[ok][ix]
    assert np.array_equal(u,np.arange(sum(orders)))
    assert np.array_equal(representatives[tab[ok]],ref[ok])
    assert len(np.unique(representatives))==len(u)
    print("root/private",r,p,"legal labeled flags",int(ok.sum()),
          "types",len(orders),"distinct flags",len(u),flush=True)
    return tab,orders

groups=[(0,4),(2,3),(4,2),(6,1)]
tables=[classifier(*group) for group in groups]
assert sum(len(o) for t,o in tables)==164
assert sum(sum(o) for t,o in tables)==6257
assert sum(sum(n*n for n in o) for t,o in tables)>0

V=tuple(range(8))
cycles=[]
for k in range(2,9):
    cycles.append({sum({bit(t[j-1],t[j]) for j in range(k)})
        for t in permutations(V,k) if t[0]==min(t) and (k==2 or t[1]<t[-1])})

def pullback(A,tuples):
    return sum(A[tuples[:,i],tuples[:,j]].astype(np.uint32)*bit(i,j)
               for j in range(tuples.shape[1]) for i in range(j))

P=[0,0,100007340808,141475911236,-21400400057,-58229795400,
   12110496462,5973267564,-1498053813]
L=10**11
def audit(A):
    n=len(A)
    tuples=np.array(list(combinations_with_replacement(range(n),8)))
    wt=np.array([factorial(8)//prod(factorial(int(v)) for v in np.bincount(t))
                 for t in tuples],dtype=np.int64)
    assert sum(wt)==n**8
    H=pullback(A,tuples)
    # Homogeneous cycle densities: check with replacement even when the
    # two slots of a nonconsecutive pair draw the same underlying vertex.
    power=np.eye(n,dtype=np.int64)
    trace=Fraction(0)
    for k in range(1,9):
        power=power@A
        if k<2:continue
        ways=sum(((H&m)==m).astype(np.int32) for m in cycles[k-2])
        assert int(wt@ways)==len(cycles[k-2])*n**(8-k)*int(np.trace(power))
        trace+=Fraction(P[k],L)*Fraction(4,n)**k*int(np.trace(power))

    for (r,p),(tab,orders) in zip(groups,tables):
        nf=sum(orders)
        # Direct conditional count: for each ordered actual host-root tuple,
        # count the flags of all ordered private tuples, then take outer
        # products. No enumeration or isomorphism of slot graphs here.
        t=np.indices((n,)*(r+p),dtype=np.int16).reshape(r+p,-1).T
        ix=tab[pullback(A,t)]
        assert ix.min()>=0
        C=sparse.csr_matrix((np.ones(len(ix),np.int64),ix,
                             np.arange(n**r+1,dtype=np.int32)*n**p),
                            shape=(n**r,nf))
        C.sum_duplicates()
        ref=(C.T@C).tocsr()*3360

        # Independently average the slot-graph coefficients. Use BOTH
        # orientations of every private split, keeping ordered entry (i,j).
        roots=list(permutations(V,2) if r==2 else combinations(V,r))
        den=len(roots)*comb(8-r,p)
        assert 3360%den==0
        O=sparse.csr_matrix((nf,nf),dtype=np.int64)
        I=[];J=[]
        def flush():
            if not I:return
            nonlocal O
            O=O+sparse.coo_matrix((np.tile(wt,len(I)),
                 (np.concatenate(I),np.concatenate(J))),shape=(nf,nf)).tocsr()
            I.clear();J.clear()
        for root in roots:
            rem=tuple(a for a in V if a not in root)
            sides=list(combinations(rem,p))
            flags=[tab[induced(H,root+s)] for s in sides]
            assert min(a.min() for a in flags)>=0
            for i,s in enumerate(sides):
                assert set(s).isdisjoint(sides[-1-i])
                I.append(flags[i]);J.append(flags[-1-i])
            if len(I)>=64:flush()
        flush()
        delta=O*(3360//den)-ref
        delta.eliminate_zeros()
        assert delta.nnz==0
    print("exact transfer on",n,"vertices,",n**8,"ordered eight-slot draws;",
          "all cycle moments and all Gram entries agree; trace gap",9-trace,flush=True)

audit(np.ones((4,4),dtype=np.int64)-np.eye(4,dtype=np.int64))
colors=np.array([0,0,1,1,2,3])
A=(colors[:,None]!=colors).astype(np.int64)
A[0,2]=A[2,0]=0
audit(A)
```
