```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import comb
import time
import numpy as np

# Is the uniform six-addition obstruction sharp? Search for five even
# additions of height 2 on a seed with unmarked heights 0, marks 1,3.
# Only pairs and quadruples of additions can then repair a deletion.
G, LOW = 4096, 0x555
ALL = (1 << G)-1
def add(x,y):
    return x ^ y ^ ((x & y & LOW)<<1)
def neg(x):
    return x ^ ((x & LOW)<<1)
def vert(i):
    return 0 if i == 0 else 4**(i-1)
seed = [vert(s%4)+64*vert(s//4) for s in range(16) for _ in range(2)]

@lru_cache(None)
def ops(g):
    out = []
    for j in range(6):
        a,s = (g>>(2*j))&3,4**j
        if a:
            lo = ((1<<((4-a)*s))-1)*(ALL//((1<<(4*s))-1))
            out.append((lo,ALL^lo,a*s,(4-a)*s))
    return out
def shift(x,g):
    for lo,hi,f,b in ops(g):
        x = ((x&lo)<<f) | ((x&hi)>>b)
    return x
def digits(g,d=7):
    return tuple((g>>(2*j))&3 for j in range(d))
def count(gs):
    K = 28
    d = np.zeros((K+1,)+(4,)*7,dtype=np.int64)
    d[(0,)*8] = 1
    for i,g in enumerate(gs):
        k = min(K,i+1)
        d[1:k+1] += np.roll(d[:k],digits(g),axis=tuple(range(1,8)))
    assert int(d[K].sum()) == comb(len(gs),K)
    return int(d[(K,)+(0,)*7])

def find(hole6,hole8,deadline):
    # T is the sum of the five additions g_i. Their four-sums y_i=T-g_i
    # must all be holes at 8, and sum_i y_i=0. A pair g_i+g_j is
    # 2T-y_i-y_j. Only the 64 possible values of 2T affect these tests.
    H = sorted(hole8)
    pos = {v:i for i,v in enumerate(H)}
    allH = (1<<len(H))-1
    visited = 0
    for lo in range(64):
        T = sum(((lo>>j)&1)<<(2*j) for j in range(6))
        T2 = add(T,T)
        adj = [sum(1<<j for j,v in enumerate(H) if
                   add(T2,neg(add(u,v))) in hole6) for u in H]
        def dfs(chosen,ysum,can):
            nonlocal visited
            if len(chosen)==4:
                visited += 1
                j = pos.get(neg(ysum))
                if j is not None and (can>>j)&1:
                    return chosen+(j,)
                return
            while can:
                b = can & -can
                i = b.bit_length()-1
                ans = dfs(chosen+(i,),add(ysum,H[i]),can&adj[i])
                if ans is not None:
                    return ans
                can ^= b
            return
        ans = dfs((),0,allH)
        if ans is not None:
            gs = [add(T,neg(H[i])) for i in ans]
            for k,holes in [(2,hole6),(4,hole8)]:
                for idx in combinations(range(5),k):
                    y = 0
                    for i in idx:
                        y = add(y,gs[i])
                    assert y in holes
            return gs,lo+1,visited
        if time.monotonic()>deadline:
            return "timed out",lo+1,visited
    return None,64,visited

for a,b in [(0,1),(0,2),(0,10)]:
    U = [i for i in range(32) if i not in (a,b)]
    d = [1]+[0]*10
    for z,i in enumerate(U,1):
        for k in range(min(10,z),0,-1):
            d[k] |= shift(d[k-1],seed[i])
    ab = add(seed[a],seed[b])
    H = {k: {y for y in range(G) if not ((d[k]|shift(d[k-2],ab))>>y)&1}
         for k in range(5,11)}
    print("marks",(a,b),"horizontal deletion-hole counts for k=5..10:",
          [len(H[k]) for k in range(5,11)],flush=True)
    gs,nt,nleaf = find(H[6],H[8],time.monotonic()+65)
    print("all-height-2 five-addition search:",gs,"2T classes visited",nt,
          "quadruples with checked fifth",nleaf,flush=True)
    if isinstance(gs,list):
        obj = [g+4096*({a:1,b:3}.get(i,0)) for i,g in enumerate(seed)]
        obj.extend(g+8192 for g in gs)
        counts = [count(obj+[0]*n) for n in (0,1,12)]
        assert counts[0] == 0 < counts[1] <= counts[2]
        print("explicit additions, six horizontal coordinates:",[digits(g,6) for g in gs],
              "unrestricted N28 at lengths (37,38,49), padded with zeros:",counts,flush=True)
```
