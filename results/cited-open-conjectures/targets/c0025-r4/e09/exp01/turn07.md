```python
from collections import Counter
from fractions import Fraction
from itertools import product, combinations
from math import lcm
from time import monotonic
import numpy as np

def scan(q, budget):
    start = monotonic()
    N = q**6 * (q**6-1) * (q*q-1)
    I = np.eye(7,dtype=np.int16)
    rec = np.array([0]+[pow(i,-1,q) for i in range(1,q)],dtype=np.int16)
    rng = np.random.default_rng(20261207+q)
    def mul(a,b):
        return (a@b)%q
    def norm(x):
        j = np.argmax(x!=0,axis=-1)[...,None]
        return x*rec[np.take_along_axis(x,j,axis=-1)]%q
    def root(strings,neg,t):
        x = np.zeros_like(I)
        for chain in strings:
            for j,(u,v) in enumerate(zip(chain,chain[1:])):
                if neg:
                    x[v,u] = j+1
                else:
                    x[u,v] = len(chain)-1-j
        return (I+t*x+(t*t*int(rec[2])%q)*mul(x,x))%q
    A = ((0,1),(2,3,4),(5,6))
    B = ((1,2),(4,5))
    gens = [root(z,b,1) for z in (A,B) for b in (False,True)]
    def weyl(z,t):
        x = root(z,False,t)
        return mul(mul(x,root(z,True,-int(rec[t]))),x)
    wa,wb = weyl(A,1),weyl(B,1)
    ha,hb = (mul(weyl(z,2),weyl(z,q-1)) for z in (A,B))
    for k1,k2,k3 in product(range(1,q),repeat=3):
        d = np.array([1,k1,k2,k3,k2,k1,1],dtype=np.int16)
        form = np.diag(d)[:,::-1]
        if all(np.array_equal(mul(g.T,mul(form,g)),form) for g in gens):
            break
    else:
        raise ArithmeticError("invariant form not found")
    def inv(g):
        return (g[...,::-1,::-1].swapaxes(-2,-1)
                * (rec[d][:,None]*d[None,:]%q))%q
    assert all(np.array_equal(mul(inv(g),g),I) for g in gens+[ha,hb])
    def transversal(generators,key,limit):
        reps = [I]
        keys = {key(I)}
        for v in reps:
            for s in generators:
                w = mul(s,v)
                x = key(w)
                if x not in keys:
                    keys.add(x)
                    reps.append(w)
                    assert len(reps)<=limit
        return np.array(reps)
    ii,jj = np.array(list(combinations(range(7),2))).T
    def wedge(x,y):
        return norm((x[...,ii]*y[...,jj]-x[...,jj]*y[...,ii])%q)
    pointkey = lambda g:norm(g[:,0]).tobytes()
    planekey = lambda g:wedge(g[:,0],g[:,1]).tobytes()
    n = (q**6-1)//(q-1)
    T0 = transversal(gens,pointkey,n)
    planes = transversal(gens,planekey,n)[:,:,:2].copy()
    assert len(T0)==len(planes)==n
    planeids = wedge(planes[:,:,0],planes[:,:,1])
    S = transversal(gens[2:]+[ha],
                    lambda g:(g[:,0].tobytes(),planekey(g)),(q+1)*(q-1))
    assert len(S)==q*q-1
    T = mul(T0[:,None],S[None,:]).reshape(-1,7,7)
    TI = inv(T)

    W = transversal([wa,wb],lambda g:g.tobytes(),48)
    pos = {}
    for w in W:
        for x in gens[::2]:
            s = mul(mul(w,x),inv(w))
            if not np.any(np.tril(s,-1)):
                pos[(s!=I).tobytes()] = s
    assert len(pos)==6
    hg = list(pos.values())+[hb]
    assert all(np.array_equal(h[:,0],I[:,0]) and planekey(h)==planekey(I) for h in hg)
    hsize = q**6*(q-1)
    H = transversal(hg,lambda g:g.tobytes(),hsize)
    assert len(H)==hsize and len(H)*len(T)==N
    HI = inv(H)
    print("G2",q,"transversal factors",len(T0),len(S),len(H),"attained order",N,flush=True)

    digits = q**np.arange(7,dtype=np.int64)
    def ix(v):
        return v@digits
    allv = (np.arange(q**7)[:,None]//digits%q).astype(np.int16)
    pv = allv[1:][np.all(norm(allv[1:])==allv[1:],axis=1)]
    pg = np.array([ix(norm(mul(pv,g.T))) for g in gens])
    invix = np.full(q**7,-1,dtype=np.int32)
    invix[ix(pv)] = np.arange(len(pv))
    pg = invix[pg]
    assert np.min(pg)>=0
    remaining = set(range(len(pv)))
    pointorbits = []
    while remaining:
        orb = [remaining.pop()]
        for x in orb:
            for g in pg:
                y = int(g[x])
                if y in remaining:
                    remaining.remove(y)
                    orb.append(y)
        if len(orb)<=4095:
            pointorbits.append(pv[orb])
    singular = norm(T0[:,:,0])
    pix = np.full(q**7,-1,dtype=np.int32)
    pix[ix(singular)] = np.arange(n)
    print("projective orbit degrees in range:",sorted(map(len,pointorbits)),
          "hexagon plane degree:",len(planes),flush=True)

    # Encode the images of three vectors. Prove a base by checking TH.
    radix = np.array([1,q**7,q**14],dtype=np.int64)
    def pack(x):
        return (digits@x)@radix
    for _ in range(100):
        base = rng.integers(q,size=(7,3),dtype=np.int16)
        hkeys = np.unique(pack(mul(H,base)))
        if len(hkeys)==len(H) and np.count_nonzero(np.isin(pack(mul(TI,base)),hkeys))==1:
            break
    else:
        raise ArithmeticError("base not certified")
    hib,tb = mul(HI,base),mul(T,base)
    def sig(g):
        p = pix[ix(norm(mul(singular,g.T)))].tolist()
        seen = bytearray(n)
        cc = Counter()
        for i in range(n):
            j,k = i,0
            while not seen[j]:
                seen[j]=1
                j=p[j]
                k+=1
            if k:
                cc[k]+=1
        return tuple(sorted(cc.items()))
    def matches(s,x):
        j = np.minimum(np.searchsorted(s,x),len(s)-1)
        return int(np.count_nonzero(s[j]==x))
    def power(g,k):
        r = I
        while k:
            if k&1:
                r = mul(r,g)
            g = mul(g,g)
            k >>= 1
        return r
    rows, orbs, tried = [],{},set()
    covered = 0
    def add(g):
        nonlocal covered
        key = g.tobytes()
        if key in tried:
            return
        tried.add(key)
        st = sig(g)
        old = orbs.get(st,[])
        cand = []
        # An early match proves conjugacy; only new representatives require
        # the full transversal for the exact centralizer computation.
        for k in range(0,len(T),4096):
            sl = slice(k,k+4096)
            y = pack(mul(TI[sl],mul(g,tb[sl])))
            if any(matches(s,y) for s in old):
                return
            cand.append(y)
        ts = np.concatenate(cand)
        orb = np.unique(pack(mul(H,mul(g,hib))))
        assert len(H)%len(orb)==0
        cen = (len(H)//len(orb))*matches(orb,ts)
        assert cen and N%cen==0
        size = N//cen
        covered += size
        assert covered<=N
        orbs.setdefault(st,[]).append(orb)
        fixes = [int(np.count_nonzero(np.all(norm(mul(v,g.T))==v,axis=1))) for v in pointorbits]
        gp = mul(g,planes)
        fixes.append(int(np.count_nonzero(np.all(wedge(gp[:,:,0],gp[:,:,1])==planeids,axis=1))))
        o = lcm(*(k for k,m in st))
        assert np.array_equal(power(g,o),I)
        rows.append((o,fixes,size))
        # Include every power, not only prime-order powers: nonregular
        # mixed-order classes can be rare in direct sampling.
        for j in range(2,o):
            add(power(g,j))
    add(I)
    for g in gens+hg+[ha]:
        add(g)
    for i in range(10000):
        if covered==N or monotonic()-start>budget:
            break
        if i%7==0:
            g = I
            for j in rng.integers(6,size=10):
                g = mul(hg[j],g)
        elif i%7==1:
            g = H[rng.integers(len(H))]
        else:
            g = mul(T[rng.integers(len(T))],H[rng.integers(len(H))])
        add(g)
    print("G2",q,"class sum",covered,"of",N,"classes",len(rows),flush=True)
    for j,(kind,deg) in enumerate([("projective",len(v)) for v in pointorbits]+[("hexagon planes",n)]):
        miss = sorted((o,s) for o,fs,s in rows if fs[j]==0)
        D = sum(s for o,s in miss)
        if covered==N:
            assert sum(fs[j]*s for o,fs,s in rows)==N
            print("EXACT",q,kind,deg,"D",D,"delta",Fraction(D,N),"margin",325*D-89*N,
                  "missed",sorted(Counter(miss).items()),flush=True)
        else:
            print("PARTIAL",q,kind,deg,"certified D interval",[D,D+N-covered],
                  "lower margin",325*D-89*N,flush=True)

scan(3,55)
scan(5,215)
```
