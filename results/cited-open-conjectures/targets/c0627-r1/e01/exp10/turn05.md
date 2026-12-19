```python
from itertools import combinations_with_replacement
from functools import lru_cache
from time import monotonic
import numpy as np

# Find support-size thresholds for several uniform LOWER bounds on cells.
# Then deliberately search mixed caps that escape all those certificates.
start = monotonic()
bits = np.arange(5)
subs = ((np.arange(1,31)[:,None] >> bits) & 1).astype(np.int16)
pc = np.array([i.bit_count() for i in range(32)], dtype=np.int16)
pow6 = 6**bits
degs = (np.arange(7776)[:,None] // pow6) % 6
D = np.array([np.bincount(x,minlength=5)
              for x in combinations_with_replacement(range(5),6)])
s = np.array([-1,1,1,1,-2])

@lru_cache(None)
def margins(q):
    f = np.concatenate([q*D + u*s for u in range(q)])
    f = f[(f>=0).all(1)].astype(np.int32)
    return f, (f @ subs.T).astype(np.int32)

def decode(m):
    rm = (m[:,None] >> (5*bits)) & 31
    cm = np.stack([((rm >> j) & 1) @ (2**bits) for j in bits],axis=1)
    return rm,cm

V = {k:[] for k in range(10,26)}
w = np.array([i.bit_count() for i in range(32768)],dtype=np.uint8)
lo = np.arange(32768,dtype=np.int32)
for hi in range(0,1024,8):
    h = np.arange(hi,hi+8,dtype=np.int32)[:,None]
    m = ((h<<15)|lo).ravel()
    k = (w[h]+w).ravel()
    a,b,c = (m>>5)&31,(m>>10)&31,(m>>15)&31
    ok = (k>=10)&(a<=b)&(b<=c)
    m,k = m[ok],k[ok]
    _,cm = decode(m)
    ok = (cm[:,1]<=cm[:,2])&(cm[:,2]<=cm[:,3])
    for n in V:
        V[n].append(m[ok & (k==n)])
V = {k:np.concatenate(v) for k,v in V.items()}

def staircase(q,b,deadline):
    F,FS = margins(q)
    # A row subset I needs <= sum_j min(C_j, capacity(I,j)).
    T = np.minimum(b*pc[np.arange(32)[:,None] & np.arange(1,31)][:,None,:],
                   np.arange(6*q+1)[None,:,None]).astype(np.int16)
    last = 26
    for k in range(25,9,-1):
        ids = np.flatnonzero(degs.sum(1)==k)
        index = np.empty(7776,dtype=np.int32)
        index[ids] = np.arange(len(ids))
        y = degs[ids].astype(np.int32)
        cost = np.zeros((len(ids),len(F)),dtype=np.int32)
        ok = np.ones_like(cost,dtype=bool)
        for j in bits:
            x = F[None,:,j]
            ok &= x<=b*y[:,j,None]
            cost += (k*x-6*q*y[:,j,None])**2
        cost[~ok] = 10**8
        rank = np.argsort(cost,axis=1,kind="stable").astype(np.uint16)
        num = ok.sum(1)
        for off in range(0,len(V[k]),2048):
            if monotonic()>deadline:
                print("partial staircase",q,b,"guaranteed threshold",last,
                      "incomplete level",k,off,flush=True)
                return last
            m = V[k][off:off+2048]
            rm,cm = decode(m)
            a,c = index[pc[rm]@pow6],index[pc[cm]@pow6]
            live = np.arange(len(m))
            for n in range(7):
                for i in range(n+1):
                    j = n-i
                    h = live[(num[a[live]]>i)&(num[c[live]]>j)]
                    if not len(h):
                        continue
                    v = F[rank[c[h],j]]
                    rhs = T[cm[h,0],v[:,0]].copy()
                    for l in range(1,5):
                        rhs += T[cm[h,l],v[:,l]]
                    fits = (FS[rank[a[h],i]]<=rhs).all(1)
                    keep = np.ones(len(m),dtype=bool)
                    keep[h[fits]] = False
                    live = live[keep[live]]
                if not len(live):
                    break
            for h in live:
                R = rank[a[h],:num[a[h]]]
                C = rank[c[h],:num[c[h]]]
                found = False
                for ci in C:
                    rhs = T[cm[h],F[ci]].sum(0)
                    if (FS[R]<=rhs).all(1).any():
                        found = True
                        break
                if not found:
                    print("exact staircase: exponent, uniform cap, least universally positive "
                          "support size, failing mask one size below:",
                          q,b,last,int(m[h]),flush=True)
                    return last
        last = k
    return last

chart = [(4,3,12)]  # established in turn 3
for q,b in ((4,2),(8,3),(8,5)):
    h = staircase(q,b,min(monotonic()+53,start+160))
    if h<=25:
        chart.append((q,b,h))
print("universal lower-cap chart (denominator,numerator,required cells):",chart,flush=True)

# Check balanced profiles, including all placements of the extra copies.
# If q>=256, floor((12q-6)/m)/q >= (12-6/256)/m-1/256.
for q in (4,8,16,32,64,128,256):
    unresolved = []
    for m in range(14,26):
        a,r = divmod(12*q-6,m)
        if a+(r>0)>=q:
            continue
        if not any(q%p==0 and (m-r)*(a*p>=b*q)+r*((a+1)*p>=b*q)>=h
                   for p,b,h in chart):
            unresolved.append(m)
    print("balanced caps: q, support sizes >=14 not certified by chart:",q,unresolved,flush=True)
print("balanced caps, all dyadic q>=256: support sizes not certified:",
      [m for m in range(14,26)
       if not any(m>=h and p*(12*256-6-m)>=256*m*b for p,b,h in chart)],flush=True)

# All 5-part compositions and ALL cuts, without quantizing the matrix when
# ruling out a witness. Trying smaller exponents first only accepts witnesses.
def first_pair(M,q):
    F,FS = margins(q)
    def ordered(cap):
        ids = np.flatnonzero((F<=cap).all(1))
        cost = ((F[ids].astype(np.int64)*int(M.sum())-6*q*cap)**2).sum(1)
        return ids[np.argsort(cost,kind="stable")]
    R,C = ordered(M.sum(1)),ordered(M.sum(0))
    table = subs @ M
    for ci in C:
        rhs = np.minimum(table,F[ci]).sum(1)
        fit = np.flatnonzero((FS[R]<=rhs).all(1))
        if len(fit):
            return F[R[fit[0]]],F[ci]
    return None

rng = np.random.default_rng(69261202)
def make(q,m,mode):
    pos = rng.choice(25,m,replace=False)
    if mode==0:
        weights = rng.integers(1,100,size=m)
    elif mode==1:
        weights = 1 << rng.integers(0,13,size=m)
    elif mode==2:
        # Concentrate on a random union of rows and columns.
        weights = (1 << (rng.integers(0,6,size=5)[pos//5]
                         +rng.integers(0,6,size=5)[pos%5]))
    elif mode==3:
        # Many caps just below a dyadic threshold on the full support.
        weights = rng.choice([3,3,3,4,4,7,8,15],m)
    else:
        weights = np.ones(m,dtype=np.int64)
        weights[rng.choice(m,rng.integers(1,m),replace=False)] = 32
    v = np.ones(m,dtype=np.int64)
    rem = 12*q-6-m
    while rem:
        w = weights*(v<q-1)
        add = np.minimum(q-1-v,rem*w//w.sum())
        if not add.any():
            ix = rng.choice(np.flatnonzero(w),rem,replace=False,p=w[w>0]/w.sum())
            v[ix] += 1
            break
        v += add
        rem -= int(add.sum())
    M = np.zeros(25,dtype=np.int64)
    M[pos] = v
    assert M.sum()==12*q-6 and M.max()<q
    return M.reshape(5,5)

from collections import Counter
import networkx as nx
def selection(M,q,R,C):
    G = nx.DiGraph()
    for i in range(5):
        G.add_edge(10,i,capacity=int(R[i]))
        G.add_edge(5+i,11,capacity=int(C[i]))
        for j in range(5):
            G.add_edge(i,5+j,capacity=int(M[i,j]))
    value,f = nx.maximum_flow(G,10,11)
    X = np.array([[f[i][5+j] for j in range(5)] for i in range(5)])
    A = ((np.array([0,3,5,6,7])[:,None] >> np.arange(2,-1,-1)) & 1)
    assert value==6*q and X.sum()==6*q and (X<=M).all() and (X>=0).all()
    assert not (X.sum(1)@A % q).any() and not (X.sum(0)@A % q).any()
    return X.tolist()

hardest = None
negative = None
for q in (4,8,16,32,64,256):
    stat = Counter()
    for rep in range(50):
        if monotonic()-start>267:
            break
        for m in range(14,26):
            M = make(q,m,rep%5)
            if any(q%p==0 and np.count_nonzero(p*M>=b*q)>=h for p,b,h in chart):
                stat["chart"] += 1
                continue
            for t in (4,8,16,32,64,128,256):
                if t>q:
                    break
                result = first_pair(M//(q//t),t)
                if result is not None:
                    stat[f"grid{t}"] += 1
                    if hardest is None or t>hardest[0]:
                        R,C = (x*(q//t) for x in result)
                        hardest = (t,q,M.tolist(),selection(M,q,R,C))
                    break
            else:
                result = None
            if result is None:
                # The last attempted grid was the actual exponent.
                negative = (q,M.tolist())
                break
        if negative is not None:
            break
    print("mixed caps: exponent, tested, certificates:",q,sum(stat.values())+int(negative is not None),
          dict(stat),flush=True)
    if negative is not None:
        break
print("exact zero candidate:",negative,"hardest positive (grid,q,M,X):",hardest,flush=True)
```
