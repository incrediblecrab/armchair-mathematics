```python
from itertools import product, combinations_with_replacement
from math import comb
from time import monotonic
import numpy as np

def ranks(edges):
    # Bipartite vertex cover in the edge-to-endpoint incidence graph.
    shape = (3,) * len(edges)
    R = np.full(shape, 7, np.int8)
    digits = np.indices(shape, dtype=np.int8)
    for U in range(128):
        cost = np.full(shape, U.bit_count(), np.int8)
        for i, (a,b) in enumerate(edges):
            if not ((U >> a) & (U >> b) & 1):
                cost += digits[i]
        np.minimum(R, cost, out=R)
    return R

def coefficients(R, caps, fixed=()):
    # A variable thick bundle has states empty, singleton, full constant,
    # full coefficient of (multiplicity-2). Unit and absent edges are literal.
    R = R[tuple(slice(c+1) for c in caps)]
    if R.flat[-1] != 7:
        return None
    F = np.ones(R.shape, bool)
    for i,c in enumerate(caps):
        if c:
            t = R.swapaxes(0,i)
            F.swapaxes(0,i)[:-1] &= t[1:] > t[:-1]
    variable = tuple(i for i,c in enumerate(caps) if c == 2 and i not in fixed)
    for i in variable:
        R = R.take([0,1,2,2], axis=i)
        F = F.take([0,1,2,2], axis=i)
    shape = R.shape + (4,)
    def zeta(V):
        for i,c in enumerate(caps):
            if not c:
                continue
            t = V.swapaxes(0,i)
            if i in variable:
                t[3] += t[1]
            if c == 2:
                t[2] += t[0] + 2*t[1]
            t[1] += t[0]
        return V
    # Prop. 4.6: A[j] is the lower-flat zeta sum of (-1)^j F*,
    # restricted to rank-j summands and truncated modulo x^4.
    A = []
    V = np.zeros(shape, np.int64)
    V.reshape(-1,4)[0,0] = 1
    A.append(zeta(V))
    for k in range(1,8):
        ix = np.flatnonzero(F & (R == k))
        b = np.zeros((len(ix),4), np.int64)
        for j in range(k):
            a = A[j].reshape(-1,4)[ix]
            for t in range(min(3,k-j)+1):
                b[:,t:] -= a[:,:4-t]
        V = np.zeros(shape, np.int64)
        V.reshape(-1,4)[ix] = b
        A.append(zeta(V))
    top = tuple(slice(2,4) if i in variable else c for i,c in enumerate(caps))
    H = -A[7][top].reshape(-1,4).copy()
    for t in (1,2,3):
        H[:,t:] -= A[7-t][top].reshape(-1,4)[:,:4-t]
    d,h1,h2,h3 = H.T
    c = h1-6*d
    b = h2-15*d-4*c
    a = h3-20*d-6*c-2*b
    return np.stack((d,c,b,a), axis=1)

def at(K,caps,sizes,fixed):
    variable = [i for i,c in enumerate(caps) if c==2 and i not in fixed]
    from math import prod
    w = [prod((sizes[i]-2) for i,t in zip(variable,bits) if t)
         for bits in product(range(2),repeat=len(variable))]
    return tuple(map(int,np.array(w) @ K))

def H_and_D(g):
    d,c,b,a = g
    return ([sum(g[j]*comb(6-2*j,i-j) for j in range(4) if 0<=i-j<=6-2*j)
             for i in range(7)],
            b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d)

def run(name,edges,patterns,fixed,examples):
    R = ranks(edges)
    rows, consts, domains = [], [], []
    skipped = 0
    start = monotonic()
    for caps in patterns:
        K = coefficients(R,caps,fixed)
        if K is None:
            skipped += 1
            continue
        rows.append(K)
        domains.append(caps)
        consts.append(K[0])
        for desc,sizes,expected in examples:
            if tuple(min(2,s) for s in sizes)==caps:
                g = at(K,caps,sizes,fixed)
                assert expected is None or g==expected
                print(desc, sizes, "gamma,H*,D",g,*H_and_D(g),flush=True)
    K, C = np.concatenate(rows), np.array(consts)
    print(name,"rank-7 domains, skipped, total coefficient rows, zero rows, seconds:",
          len(C),skipped,len(K),np.sum(np.all(K==0,axis=1)),round(monotonic()-start,2))
    def signs(V):
        d,c,b,a = V.T
        return np.stack((d,-1000*d+100*c-10*b+a,d-c+b-a,a),axis=1)
    S, B = signs(K), signs(C)
    print("minima for [G(0),-1000G(-1/10),G(-1),g3] over constant rows:", B.min(0).tolist())
    print("all coefficient rows: negative counts, zero counts, minimum strictly positive:",
          (S<0).sum(0).tolist(),(S==0).sum(0).tolist(),
          [int(v[v>0].min()) for v in S.T],flush=True)
    if S.min()<0 or B.min()<=0:
        nz = np.any(K!=0,axis=1)
        for sign in (-1,1):
            good = []
            for n in range(1,501):
                weights = np.array([100**3,-n*100**2,n*n*100,-n**3],np.int64)
                if (sign*(K[nz]@weights)>=0).all() and (sign*(C@weights)>0).all():
                    good.append(n)
            print("common sign",sign,"at -n/100; n range",
                  (min(good),max(good)) if good else None)
        for j in range(4):
            for caps,k in zip(domains,rows):
                bad = np.flatnonzero(signs(k)[:,j]<0)
                if len(bad):
                    print("first negative row",j,caps,int(bad[0]),k[bad[0]].tolist())
                    break

# Chain: 012,234,456, with the connector edge 24 fixed at multiplicity 2.
ends = [(s,t,r,m) for s,t in combinations_with_replacement((1,2),2)
        for r,m in product((1,2), repeat=2)]
run("CHAIN",[(0,2),(1,2),(0,1),(2,3),(5,4),(6,4),(5,6),(4,3),(2,4)],
    (l+r+(2,) for l,r in combinations_with_replacement(ends,2)),(8,),
    [("chain example",(1,1,4,1,1,1,4,3,2),None)])

# Windmill: exchange the blades and swap their two spoke endpoints.
blades = [(s,t,r) for s,t in combinations_with_replacement((0,1,2),2)
          if t for r in (1,2)]
edges = [e for a in (1,3,5) for e in ((0,a),(0,a+1),(a,a+1))]
run("WINDMILL INCLUDING CLAW",edges,
    (l+m+r for l,m,r in combinations_with_replacement(blades,3)),(),
    [("windmill cross-check",(1,1,2,1,1,3,1,1,4),(588,35596,150645,41794)),
     ("claw cross-check",(0,2,4,0,2,4,0,4,4),(2235,120318,479851,127294))])
```
