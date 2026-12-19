```python
from pathlib import Path
import sys

work = Path("/tmp/ktt_parity_78ifyxph")
sys.path.insert(0, str(work))
src = r'''
import time
from itertools import permutations, product, combinations_with_replacement
from collections import Counter
import numpy as np
import parity8 as e

def dual(x):
    return tuple(x[0]-a for a in reversed(x))

def expand():
    original = e.pieri()
    G = list(original)
    seen = {b for _,b,_ in G}
    def add_orbit(l,m,v,tag):
        W = (tuple(x-l[-1] for x in l),tuple(x-m[-1] for x in m),dual(v))
        for weights in (W,tuple(map(dual,W))):
            for a,b,w in permutations(weights):
                v0 = dual(w)
                t,rem = divmod(sum(a)+sum(b)-sum(v0),8)
                assert rem==0 and t>=0
                c = tuple(x+t for x in v0)
                key = e.boundary(a,b,c)
                if key and key not in seen:
                    H = e.hives(key)
                    assert len(H)==1,(a,b,c,H)
                    seen.add(key)
                    G.append(((tag,a,b,c),key,H[0]))
    for _,b,_ in original:
        add_orbit(*e.parts(b),"Pieri orbit")
    orbit_size = len(G)
    # Vertical strip in the indicated rows. Use the least lambda for
    # which adding that strip produces a partition, with lambda_8=0.
    for delta in product(range(2),repeat=8):
        if not any(delta):
            continue
        l=[0]*8
        for r in reversed(range(7)):
            l[r]=l[r+1]+max(0,delta[r+1]-delta[r])
        m=tuple(int(i<sum(delta)) for i in range(8))
        add_orbit(tuple(l),m,tuple(x+y for x,y in zip(l,delta)),"strip orbit")
    return G, len(original), orbit_size

def small_circuits(G,k):
    n=len(G)
    bits=(n-1).bit_length()
    mask=(1<<bits)-1
    P=[e.parity(b) for _,b,_ in G]
    if k==1:
        yield from ((i,) for i,p in enumerate(P) if p==0)
        return
    if k==2:
        yield from ((i,i) for i,p in enumerate(P) if p)
    # Sort pairs by (parity, first index, second index). The search
    # intervals impose strict index order, not division by orbit sizes.
    shift=2*bits
    assert shift+24<=63 and 2<=k<=4
    R=np.fromiter((((p^P[j])<<shift)|(i<<bits)|j
                   for i,p in enumerate(P) for j in range(i+1,n)),
                  np.int64,count=n*(n-1)//2)
    R.sort()
    if k==2:
        for x in R[:R.searchsorted(1<<shift)]:
            v=int(x); i,j=(v>>bits)&mask,v&mask
            if P[i]:
                yield i,j
        return
    if k==3:
        L=(np.array(P,dtype=np.int64)<<shift)|np.arange(n,dtype=np.int64)
    else:
        L=R
    key=(L>>shift)<<shift
    lo=R.searchsorted(key+(((L&mask)+1)<<bits))
    hi=R.searchsorted(key+(1<<shift))
    for t in np.flatnonzero(lo<hi):
        u=int(L[t])
        left=(u&mask,) if k==3 else ((u>>bits)&mask,u&mask)
        for x in R[lo[t]:hi[t]]:
            v=int(x)
            ids=left+((v>>bits)&mask,v&mask)
            if e.minimal([P[i] for i in ids]):
                yield ids

def examine(G,ids):
    S=sum(G[i][1] for i in ids)
    assert e.parity(S)==0
    b=S>>1
    H=e.hives(b)
    assert H
    Z=sum(G[i][2] for i in ids)
    split=any(Z-a in H for a in H)
    return b,H,Z,split

def go(G,original,k):
    tic=time.monotonic()
    n=0
    hist=Counter()
    bad=Counter()
    tests=Counter()
    sig=Counter()
    D={}
    example=None
    for ids in small_circuits(G,k):
        if max(ids)<original:
            continue
        n+=1
        b,H,Z,split=examine(G,ids)
        c=len(H)
        hist[c]+=1
        if not split:
            bad[c]+=1
            if example is None or c<example[0]:
                example=(c,ids,e.parts(b))
        if c==3:
            pair={a+d for a,d in combinations_with_replacement(H,2)}
            if b not in D:
                HH=e.hives(2*b)
                assert pair.issubset(HH)
                D[b]=HH
            HH=D[b]
            assert Z in HH
            tests[len(pair),len(HH),split]+=1
            spreads=sorted(t[0]-t[-1] for t in e.parts(b))
            if spreads[0]>=3 and spreads[2]>=6:
                sig[len(pair),len(HH)]+=1
            if len(HH)>6:
                print("COUNTEREXAMPLE",e.parts(b),"generator boundaries",
                      [e.parts(G[i][1]) for i in ids],"H(1),H(2)",c,len(HH),
                      "base arrays",H,"outside arrays",set(HH)-pair,flush=True)
                return True
    print("length",k,"with at least one new generator:",n,
          "base counts",sorted(hist.items()),"nonsplits",sorted(bad.items()),
          "base-three (pair count,H2,Z splits)",sorted(tests.items()),
          "distinct base-three boundaries",len(D),
          "base-three passing spread screen",sorted(sig.items()),
          "smallest nonsplit",example,"seconds",round(time.monotonic()-tic,2),flush=True)
    return False
'''
(work/"strip8.py").write_text(src)
import strip8 as s
G,n0,n1=s.expand()
print("generator counts: initial / with Pieri symmetries / with minimal vertical-strip symmetries",
      n0,n1,len(G),flush=True)
for k in range(1,5):
    if s.go(G,n0,k):
        break
```
