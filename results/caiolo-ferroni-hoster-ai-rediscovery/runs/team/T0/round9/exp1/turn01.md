```python
from itertools import product
from fractions import Fraction as Q
from collections import Counter
import numpy as np

V = np.array(list(product(range(3), repeat=6)), dtype=np.int16)
pw = np.array([243,81,27,9,3,1], dtype=np.int16)
lead = (V != 0).argmax(axis=1)
NV = V * V[np.arange(729), lead, None] % 3
elim = np.array([((V - V[:, [p]] * w) % 3) @ pw for p,w in zip(lead,NV)])
normals = V[(V != 0).any(axis=1) & (V == NV).all(axis=1)]
assert len(normals) == 364

def mask(bits):
    return sum(1 << int(i) for i in np.flatnonzero(bits))

def gamma(f):
    def h(s):
        return sum((-1)**((s^j).bit_count()) * int(f[j])
                   for j in range(16) if (j & s) == j)
    return (h(15), h(14)+h(13)+h(11), h(10))

def evaluations(g):
    a,b,c = g
    return (a,16*a+4*b+c,c)  # x = 0, 1, -1

def simplex(M, c):
    m,n = len(M),len(c)
    T = [list(map(Q, list(row)+[int(i==k) for k in range(m)]+[1]))
         for i,row in enumerate(M)]
    T.append(list(map(Q, [-v for v in c]+[0]*(m+1))))
    basis = list(range(n,n+m))
    while True:
        j = next((j for j in range(n+m) if T[-1][j]<0), None)
        if j is None:
            break
        _,_,i = min((T[i][-1]/T[i][j],basis[i],i)
                    for i in range(m) if T[i][j]>0)
        T[i] = [v/T[i][j] for v in T[i]]
        for k in range(m+1):
            if k != i and T[k][j]:
                a = T[k][j]
                T[k] = [u-a*v for u,v in zip(T[k],T[i])]
        basis[i] = j
    z = [Q(0)]*n
    for i,j in enumerate(basis):
        if j<n:
            z[j] = T[i][-1]
    y = T[-1][n:n+m]
    assert all(v>=0 for v in z+y)
    assert all(sum(a*b for a,b in zip(row,z))<=1 for row in M)
    assert all(sum(row[j]*v for row,v in zip(M,y))>=c[j] for j in range(n))
    assert sum(y)==sum(a*b for a,b in zip(c,z))==T[-1][-1]
    return z,y

def generators(u, ordinary, pts):
    I = np.eye(6,dtype=np.int16)
    mats = [I[[1,0,2,3,4,5]]]
    for j in ([2,3,4,5] if ordinary else range(6)):
        a=I.copy(); a[j,j]=2; mats.append(a)
    if ordinary:
        a=I.copy(); a[0,0]=a[1,1]=2; mats.append(a)
    for i,j in [(2,3),(2,4),(3,4),(4,3)]:
        a=I.copy(); a[i,j]=1; mats.append(a)
    for i in [2,3,4]:
        if ordinary:
            a=I.copy(); a[i,0]=1; a[i,1]=2; mats.append(a)
        else:
            for j in [0,1]:
                a=I.copy(); a[i,j]=1; mats.append(a)
    a=I.copy(); a[:,5]+=u; mats.append(a)
    index={int(v):i for i,v in enumerate(pts@pw)}
    perms=[]
    for a in mats:
        p=[index[int(v)] for v in NV[((pts@a.T)%3)@pw]@pw]
        assert sorted(p)==list(range(len(pts)))
        perms.append(p)
    return perms

def orbits(masks,perms):
    idx={v:i for i,v in enumerate(masks)}
    v=np.array(masks,dtype=np.uint64)
    par=list(range(len(v)))
    def root(i):
        while i!=par[i]:
            par[i]=par[par[i]]
            i=par[i]
        return i
    for p in perms:
        w=np.zeros_like(v)
        for j,k in enumerate(p):
            w |= ((v>>j)&1)<<k
        for i,b in enumerate(w.tolist()):
            par[root(i)]=root(idx[b])
    groups={}
    for i in range(len(v)):
        groups.setdefault(root(i),[]).append(i)
    return list(groups.values())

def run(ordinary):
    u=np.array([1,1,0,0,0,0] if ordinary else [0,0,1,0,0,0],dtype=np.int16)
    e6=np.array([0,0,0,0,0,1],dtype=np.int16)
    pts0=normals[(normals[:,5]==0)&(normals[:,0]*normals[:,1]!=0)]
    pts=np.vstack((pts0,[0,0,1,0,0,0],*[NV[int(((e6+i*u)%3)@pw)] for i in range(3)]))
    pts=pts.astype(np.int16)
    assert len(set((pts@pw).tolist()))==len(pts)==58
    codes=(pts@pw).tolist()
    def rank(m):
        piv=[None]*6
        r=0
        while m:
            b=m&-m; m-=b; w=codes[b.bit_length()-1]
            while w:
                j=lead[w]
                if piv[j] is None:
                    piv[j]=w; r+=1; break
                w=elim[piv[j],w]
        return r
    traces=[mask(row) for row in ((normals@pts.T)%3==0)]
    top=(1<<len(pts))-1
    flats={top}
    for h in sorted(set(traces)):
        flats.update({f&h for f in flats})
    F=[[] for _ in range(7)]
    for f in sorted(flats):
        F[rank(f)].append(f)
    assert F[0]==[0] and F[6]==[top] and set(F[5])=={h for h in traces if rank(h)==5}
    print("\nATTACH", "ordinary" if ordinary else "exceptional",
          "flats by rank",list(map(len,F)),flush=True)
    U=[np.array(layer,dtype=np.uint64) for layer in F]
    flags=[np.ones((1,1),dtype=np.int64)]
    aug=[np.ones((1,3),dtype=np.int64)]
    xs=(0,1,-1)
    for r in range(1,7):
        cap=min(3,r-1)
        eff=5 if r==6 else min(4,r)
        frows=np.ones((len(F[r]),1<<cap),dtype=np.int64)
        vals=np.zeros((len(F[r]),3),dtype=np.int64)
        for k in range(cap+1):
            d=eff-k
            # Propositions 4.6-4.7: F* at proper flats, H* at the top.
            coeff=np.array([(-1)**(d+1)*sum(x**j for j in range(d+(r!=6)))
                            for x in xs],dtype=np.int64)
            for i,b in enumerate(U[r]):
                sub=(U[k]&b)==U[k]
                vals[i]+=coeff*aug[k][sub].sum(axis=0)
                if k:
                    frows[i,1<<(k-1):1<<k]=flags[k][sub].sum(axis=0)
        if r==6:
            vals[0]+=aug[4].sum(axis=0)
        flags.append(frows); aug.append(vals)
    g0=gamma(np.r_[flags[6][0],flags[4].sum(axis=0)])
    assert evaluations(g0)==tuple(aug[6][0])
    inc=(U[4][:,None]&U[5][None,:])==U[4][:,None]
    ds=[]
    for j,h in enumerate(F[5]):
        sub=inc[:,j]
        delta=gamma(np.r_[np.zeros(8,dtype=int),flags[5][j]-flags[4][sub].sum(axis=0)])
        assert evaluations(delta)==tuple(aug[5][j]-aug[4][sub].sum(axis=0))
        ds.append(delta)
    A,B,C=g0
    s=Q(-B,2*C); q=s.denominator; p=s.numerator
    def gain(g):
        return g[0]*q*q+g[1]*p*q+g[2]*p*p
    print("parent",g0,"R",Q(B*B,4*A*C),"s",s,"G0(s)",Q(gain(g0),q*q),flush=True)
    perms=generators(u,ordinary,pts)
    KO=orbits(F[4],perms); HO=orbits(F[5],perms)
    blocknorm={h:tuple(map(int,n)) for h,n in zip(traces,normals)}
    for j,inds in enumerate(HO):
        assert len({ds[i] for i in inds})==1
        i=inds[0]
        print("H",j,"normal","".join(map(str,blocknorm[F[5][i]])),
              "size",len(inds),"delta",ds[i],"gain",Q(gain(ds[i]),q*q))
    pos=[j for j,I in enumerate(HO) if gain(ds[I[0]])>0]
    print("K/H orbits",len(KO),len(HO),"positive orbit indices",pos)
    if not pos:
        print("EXACT LP MAX",Q(gain(g0),q*q),"all dual weights zero",flush=True)
        return
    cnt=np.column_stack([inc[:,HO[j]].sum(axis=1) for j in pos])
    for I in KO:
        assert np.all(cnt[I]==cnt[I[0]])
    profiles=Counter(tuple(map(int,row)) for row in cnt)
    M=sorted(row for row in profiles if any(row))
    c=[len(HO[j])*gain(ds[HO[j][0]]) for j in pos]
    z,y=simplex(M,c)
    dual=[v/(q*q*profiles[row]) for row,v in zip(M,y)]
    label_y={row:v for row,v in zip(M,dual)}
    Y=[label_y.get(tuple(map(int,row)),Q(0)) for row in cnt]
    for i,dg in enumerate(ds):
        assert sum(Y[k] for k in np.flatnonzero(inc[:,i]))>=Q(gain(dg),q*q)
    bound=Q(gain(g0),q*q)+sum(Y)
    print("primal per positive orbit",list(map(str,z)))
    print("dual: (positive-block count profile, number K, weight per K)",
          [(row,profiles[row],str(v)) for row,v in zip(M,dual) if v])
    print("max gain",sum(Y),"EXACT LP MAX",bound,flush=True)

for ordinary in (False,True):
    run(ordinary)
```
