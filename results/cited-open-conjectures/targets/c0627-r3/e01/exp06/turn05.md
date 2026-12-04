```python
from itertools import permutations
from functools import lru_cache
from math import comb
import numpy as np

# Five independent cap choices. Include every permutation of the cap patterns
# giving the rank-5 minima or the exceptions to one-site pumping, plus pure sites.
q, L, r = 9, 17, 5
caps = sorted(set().union(*(set(permutations(c)) for c in
    [(0,1,8,8), (1,1,7,8), (0,0,4,13), (0,0,0,17)])))
n = len(caps)
assert n == 40
U = range(q)

@lru_cache(None)
def H(a,b):
    h = [dict() for _ in U]
    for x in range(a+1):
        for y in range(b+1):
            p = h[(x-y)%q]
            p[x+y] = p.get(x+y,0) + comb(a,x)*comb(b,y)
    return h

@lru_cache(None)
def edges(g,c):
    a,b,k,d = c
    h,j = H(a,b),H(k,d)
    return [(u,v,tuple(sorted({i+l for i in h[(-v-g*u)%q] for l in j[v]})))
            for u in U for v in U if h[(-v-g*u)%q] and j[v]]

def append(P,g,lo,hi,omit):
    # Batch index is mixed radix: the newest site's cap is most significant.
    N = P.shape[-1]
    result = np.zeros((q,q,n*N),dtype=np.uint64)
    for k,c in enumerate(caps):
        out = result[:,:,k*N:(k+1)*N]
        for u,v,ls in edges(g,c):
            for l in ls:
                if lo <= l <= hi:
                    out[:,v,:] |= P[:,u,:] << (hi-l if omit else l-lo)
    return result

def byte_rows(P,width):
    N = P.shape[-1]
    A = np.ascontiguousarray(P.transpose(2,0,1).reshape(N,81),dtype='<u8')
    return A.view(np.uint8).reshape(N,81,8)[:,:,:((width+7)//8)].reshape(N,-1)

def disjoint_count(prefix,suffix):
    # For each suffix byte and its value, store a bitset of all prefix
    # profiles hit by that byte. OR over bytes gives the exact matching set.
    total = len(prefix)
    full = (1 << total)-1
    tables = []
    sample = suffix[::97]
    for j in range(prefix.shape[1]):
        p = prefix[:,j]
        used = int(np.bitwise_or.reduce(p))
        if not used:
            continue
        singles = {1<<b:int.from_bytes(np.packbits((p & (1<<b)) != 0,
                        bitorder="little").tobytes(),"little") for b in range(8)}
        lut = [0]*256
        for x in range(1,256):
            lut[x] = lut[x & (x-1)] | singles[x & -x]
        freq = np.bincount(sample[:,j],minlength=256)
        score = sum(int(freq[x])*lut[x].bit_count() for x in np.flatnonzero(freq))
        if score or np.any(suffix[:,j] & used):
            tables.append((score,j,np.array(lut,dtype=object)))
    todo = np.arange(len(suffix))
    matched = np.zeros(len(todo),dtype=object)
    for i,(_,j,lut) in enumerate(sorted(tables,key=lambda w:-w[0])):
        matched |= lut[suffix[todo,j]]
        if i % 4 == 3:
            keep = matched != full
            todo,matched = todo[keep],matched[keep]
            if not len(todo):
                return 0,None
    misses = sum(total-int(m).bit_count() for m in matched)
    if not misses:
        return 0,None
    k = int(np.flatnonzero(matched != full)[0])
    missing = full ^ int(matched[k])
    p,s = (missing & -missing).bit_length()-1,int(todo[k])
    return misses,tuple(caps[i] for i in (p%n,p//n,s%n,(s//n)%n,s//n**2))

def indexed_count(cs,gs):
    # Independent unrestricted integer certificate for the reported examples.
    W = 86
    P = [[int(u==v) for v in U] for u in U]
    for (a,b,c,d),g in zip(cs,gs):
        h,j = H(a,b),H(c,d)
        M = [[sum(m << (W*l) for l,m in h[(-v-g*u)%q].items()) *
              sum(m << (W*l) for l,m in j[v].items()) for v in U] for u in U]
        cols = list(zip(*M))
        P = [[sum(x*y for x,y in zip(row,col)) for col in cols] for row in P]
    return (sum(P[u][u] for u in U) >> (W*45)) & ((1<<W)-1)

I = np.eye(q,dtype=np.uint64)[:,:,None]
active = {1:list(U),-2:[2]}
for radius in (0,1,2,4,9):
    lo,hi = max(0,9-radius),min(L,9+radius)
    width = 2*(hi-lo)+1
    offset = 45-2*hi-3*lo
    assert offset >= 0
    results = []
    example = None
    for g,twists in active.items():
        if not twists:
            continue
        S = append(append(append(I,g,lo,hi,False),g,lo,hi,False),g,lo,hi,False)
        # For a prefix u->v omitting d relative to 2*hi, its suffix v->u
        # must select 3*lo + offset + d. Both now use the same bit position.
        S >>= offset
        S &= (1<<width)-1
        suffix = byte_rows(S.swapaxes(0,1),width)
        del S
        left = []
        for t in twists:
            P = append(append(I,t,lo,hi,True),g,lo,hi,True)
            holes,cs = disjoint_count(byte_rows(P,width),suffix)
            results.append(((g,t),holes))
            if holes:
                left.append(t)
                if example is None:
                    example = (g,t,cs,indexed_count(cs,[t,g,g,g,g]))
        active[g] = left
        del suffix
    print("radius",radius,"settings per family",n**5,
          "no witness with each site in",(lo,hi),results,
          "total restricted failures",sum(k for f,k in results),
          "first (ordinary,incoming twist,caps in order,unrestricted N45)",example,
          flush=True)
    if not any(active.values()):
        break
```
