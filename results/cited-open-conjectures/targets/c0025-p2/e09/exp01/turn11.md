```python
from fractions import Fraction
from itertools import combinations
from collections import Counter
from math import prod
import numpy as np

def co2_orthogonal_pairs():
    G, H, n = 42305421312000, 908328960, 46575
    assert H*n == G
    f = sum(1 << i for i in (0,1,5,6,7,9,11))
    code = [0]
    for i in range(12):
        c = f << i
        c |= (c.bit_count()%2) << 23
        code += [a^c for a in code]
    octads = [a for a in code if a.bit_count()==8]
    octset = set(octads)
    def bits(t): return [i for i in range(24) if int(t)>>i & 1]
    def mask(s): return sum(1<<int(i) for i in s)
    O = next(a for a in octads if a>>22==3)
    inside,outside = bits(O),bits(O^((1<<24)-1))
    meet = [a for a in octads if (a&O).bit_count()==4]
    def sig(r,s):
        return frozenset(a&O for a in meet if a>>r&1 and a>>s&1)
    def lift(cycles):
        p = list(range(24))
        for c in cycles:
            for a,b in zip(c,c[1:]+c[:1]): p[a]=b
        by = {sig(outside[0],s):s for s in outside}
        for s in outside:
            p[s]=by[frozenset(mask(p[i] for i in bits(t)) for t in sig(outside[0],s))]
        assert all(mask(p[i] for i in bits(a)) in octset for a in octads)
        return np.array(p,dtype=np.uint8)
    seven = [i for i in inside if i!=23]
    gs = [np.array([(j+1)%23 for j in range(23)]+[23],dtype=np.uint8),
          lift([seven[:3]]),lift([seven])]
    E = np.arange(24,dtype=np.uint8)
    def schreier(gs,b):
        pts,tr = [b],{b:E}
        for y in pts:
            for g in gs:
                z = int(g[y])
                if z not in tr:
                    pts.append(z)
                    tr[z]=g[tr[y]]
        inv = {y:np.argsort(t).astype(np.uint8) for y,t in tr.items()}
        out = {}
        for y in pts:
            for g in gs:
                p=inv[int(g[y])][g[tr[y]]]
                if not np.array_equal(p,E): out[p.tobytes()]=p
        return np.array(list(tr.values())),list(out.values())

    _,st22 = schreier(gs,22)
    six = [i for i in inside if i<22]
    swap = lift([[22,23],six[:2]])
    pg = st22+[swap]
    # Enumerate M22:2 using its faithful action on the 24 coordinates.
    # A short base suffices to index every permutation and all its conjugates.
    rng=np.random.default_rng(46575)
    for attempt in range(8):
        trs,base,gs=[],[],pg
        size=887040
        while size>1 and gs:
            b=int(np.flatnonzero(gs[0]!=E)[0])
            T,gs=schreier(gs,b)
            if len(gs)>9: gs=[gs[i] for i in rng.choice(len(gs),9,replace=False)]
            assert size%len(T)==0
            size//=len(T)
            trs.append(T)
            base.append(b)
        if size==1: break
    assert size==1 and len(base)<=12
    mats=E[None,:]
    for T in trs: mats=mats[:,T].reshape(-1,24)
    assert len(mats)==887040
    def keys(m): return m.astype(np.uint64) @ (np.uint64(1) << (5*np.arange(len(base),dtype=np.uint64)))
    keys0=keys(mats[:,base])
    idx=np.argsort(keys0)
    keys0=keys0[idx]
    assert np.all(keys0[1:]!=keys0[:-1])
    mats=mats[idx]
    matinv=np.argsort(mats,axis=1).astype(np.uint8)
    unseen=np.ones(len(mats),dtype=bool)
    classes=[]
    while np.any(unseen):
        k=int(np.flatnonzero(unseen)[0])
        p=mats[k]
        im=np.take_along_axis(mats,p[matinv[:,base]],axis=1)
        ks=np.unique(keys(im))
        zz=np.searchsorted(keys0,ks)
        assert np.array_equal(keys0[zz],ks) and np.all(unseen[zz])
        unseen[zz]=False
        classes.append((p.copy(),len(ks)))
    assert sum(c for p,c in classes)==887040
    print("M22:2 coordinate group base",base,"ordinary classes",len(classes),flush=True)
    del mats,matinv,im

    # v=4(e22-e23) is fixed.  Points are +/- minimal vectors x
    # satisfying x22=x23.  The base point is +/-4(e22+e23).
    I=np.eye(24,dtype=np.int8)
    pairs=[4*(I[i]+s*I[j]) for i,j in combinations(range(24),2) for s in (-1,1)]
    signs=np.array([[1]+[1-2*(t>>j&1) for j in range(7)]
                    for t in range(128) if t.bit_count()%2==0],dtype=np.int8)
    V=np.zeros((64*759,24),dtype=np.int8)
    for i,o in enumerate(octads): V[64*i:64*i+64,bits(o)]=2*signs
    S=np.array([[1-2*(c>>i&1) for i in range(24)] for c in code if not c>>23],dtype=np.int8)
    X=np.vstack([pairs,V]+[S*(np.ones(24,dtype=np.int8)-4*I[j]) for j in range(24)])
    X=np.ascontiguousarray(X[X[:,22]==X[:,23]])
    assert len(X)==n
    ix={row.tobytes():i for i,x in enumerate(X) for row in (x,-x)}
    assert len(ix)==2*n
    b0=ix[(4*(I[22]+I[23])).tobytes()]
    # The sign kernel comprises the Golay words zero on coordinates 22,23.
    # A lift swapping the coordinates carries an additional overall minus
    # sign, immaterial on unordered vector pairs.
    kernel=[c for c in code if c>>22==0]
    assert len(kernel)==1024
    W=1<<np.arange(24,dtype=np.uint32)
    support=(X!=0).astype(np.uint32)@W
    hist=Counter()
    for p,c in classes:
        Z=X[:,np.argsort(p)]
        ok=np.all(abs(Z)==abs(X),axis=1)
        supp=support[ok]
        dif=((Z[ok]<0)^(X[ok]<0)).astype(np.uint32)@W
        for sign in kernel:
            bad=(dif^sign)&supp
            y=int(np.count_nonzero((bad==0)|(bad==supp)))
            assert y>=1
            hist[y]+=c
    assert sum(hist.values())==H and hist[n]==1 and all(n*c%y==0 for y,c in hist.items())
    rank=Fraction(sum(y*c for y,c in hist.items()),H)
    D=G-sum(n*c//y for y,c in hist.items())
    print("Co2/(2^10:M22:2) degree",n,"rank",rank,"stabilizer histogram",sorted(hist.items()),
          "D",D,"delta",Fraction(D,G),"325D-89|G|",325*D-89*G,flush=True)

    def induced(Y):
        p=np.fromiter((ix[a.tobytes()] for a in Y),dtype=np.int32,count=n)
        assert len(np.unique(p))==n
        return p
    # Use a smaller generating set for the orbital algebra computation;
    # rank from the full stabilizer above certifies its orbit partition.
    hs=[induced(X[:,np.argsort(p)]) for p in [*st22[:4],swap]]
    span={0}
    for c in kernel:
        if c in span: continue
        Y=X.copy()
        Y[:,bits(c)]*=-1
        hs.append(induced(Y))
        span|={a^c for a in span}
    def labels(hs):
        lab=np.full(n,-1,dtype=np.int32)
        reps=[]
        for i in range(n):
            if lab[i]>=0: continue
            k=len(reps)
            reps.append(i)
            z=np.array([i])
            lab[z]=k
            while len(z):
                v=np.unique(np.concatenate([g[z] for g in hs]))
                z=v[lab[v]<0]
                lab[z]=k
        return lab,reps
    lab,reps=labels(hs)
    if len(reps)!=rank:
        hs.extend(induced(X[:,np.argsort(p)]) for p in st22[4:])
        lab,reps=labels(hs)
    assert len(reps)==rank and all(g[b0]==b0 for g in hs)
    T=(3<<22)|3
    blocks=[bits(T)]+[bits(a^T) for a in octads if a&T==T]
    Y=X.copy()
    for b in blocks:
        s=X[:,b].sum(axis=1,keepdims=True)
        assert np.all(s%2==0)
        Y[:,b]=X[:,b]-s//2
    Y[:,blocks[1]]*=-1
    gs=hs+[induced(Y)]
    par=np.full(n,-1,dtype=np.int32)
    tag=np.full(n,-1,dtype=np.int32)
    par[b0]=b0
    z=np.array([b0])
    while len(z):
        layers=[]
        for j,g in enumerate(gs):
            v=g[z]
            good=par[v]<0
            v=v[good]
            par[v]=z[good]
            tag[v]=j
            layers.append(v)
        z=np.concatenate(layers)
    assert np.all(par>=0)
    invs=np.array([np.argsort(g).astype(np.int32) for g in gs]+[np.arange(n,dtype=np.int32)])
    trans=[]
    comm=True
    for b in reps:
        q=np.arange(n,dtype=np.int32)
        v=np.full(n,b,dtype=np.int32)
        while np.any(q!=b0):
            v=invs[tag[q],v]
            q=par[q]
        sec=lab[v]
        C=np.bincount(len(reps)*lab+sec,minlength=len(reps)**2).reshape(len(reps),-1)
        comm &= np.array_equal(C,C.T)
        trans.append(int(sec[b0]))
    print("Co2/(2^10:M22:2) subdegrees",np.bincount(lab).tolist(),
          "multiplicity-free by orbital structure constants:",comm,flush=True)
co2_orthogonal_pairs()
```
