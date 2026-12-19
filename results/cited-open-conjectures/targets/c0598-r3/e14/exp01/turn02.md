```python
from pathlib import Path
import sys
work = Path("/home/runner/work/_temp/w/two_guard_llduphye")
sys.path.insert(0, str(work))
(work/"local.py").write_text(r'''
from base import *

def hood(A):
    return tuple(a | 1<<v for v,a in enumerate(A))

@lru_cache(None)
def dilations(A):
    N = hood(A)
    D = [0]*(1<<len(A))
    for m in range(1,len(D)):
        b = m & -m
        D[m] = D[m^b] | N[b.bit_length()-1]
    return D

def parked(A, masks=(), links=()):
    # h,u stay put. The robber stays in Q. The third cop can also use
    # the listed boundary representatives, with only established cop edges.
    n = len(A)
    B = list(A)
    for m in masks:
        B = list(attach(B,m))
    for i,j in links:
        B[n+i] |= 1<<(n+j)
        B[n+j] |= 1<<(n+i)
    N = hood(B)
    D = dilations(A)
    full = (1<<n)-1
    S = [full & ~b for b in N]
    while True:
        T = S.copy()
        for c,b in enumerate(N):
            for v in bits(b):
                T[c] &= D[S[v]]
        if T == S:
            return tuple(S)
        S = T

@lru_cache(None)
def usable(A):
    return tuple(m for m in rows(A) if all(parked(A,(m,))))

def components(A,mask):
    out = []
    D = dilations(A)
    while mask:
        m = mask & -mask
        while (b := (D[m] & mask)) != m:
            m = b
        out.append(m)
        mask ^= m
    return tuple(out)

def restrict(A,m):
    vs = tuple(bits(m))
    return tuple(sum(1<<j for j,w in enumerate(vs) if A[v] & 1<<w) for v in vs)

@lru_cache(None)
def resistant(A,m):
    return evasion(restrict(A,m),1)

@lru_cache(None)
def territories(A,closed):
    return components(A, ((1<<len(A))-1) & ~closed)

def guarded_static(A, masks):
    # Even granting both departing guards every mask, check whether holding
    # the roaming cop fixed at c lets one guard leave and win in the
    # robber's component of Q-N[c]. Return all states not so eliminated.
    ans = []
    for v,b in enumerate(hood(A)):
        good = 0
        for t in territories(A,b):
            if resistant(A,t) or any((m&t) and not (m & (1<<v)) for m in masks):
                good |= t
        ans.append(good)
    return tuple(ans)

def row_pair(A,a,b,same,edge):
    # Both rows are private to their own guards. Common neighbors of
    # h,u never provide an exit while either guard stays, so need not be
    # selected as private rows. Use this only for DISTINCT representatives.
    n = len(A)
    B = attach(attach(A,a), b | (int(edge)<<n))
    if same:
        B = attach(B,3<<n)
    else:
        B = attach(attach(B,1<<n),2<<n)
    return not p6(B)
''')
from local import *
atlas,records,counts = cores()
for n in (6,7):
    js = sorted({j for _,w,j in records if w==n})
    ns, raw, fail, caphist = [],0,[],Counter()
    for j in js:
        A = adj(atlas[j])
        U = usable(A)
        raw += len(rows(A))
        ns.append(len(U))
        if not all(guarded_static(A,U)):
            fail.append(j)
        caphist[len(U)//10] += 1
    print("W order",n,"distinct Q",len(js),"one-row candidates before/after parked game",
          raw,sum(ns),"min/max after",min(ns),max(ns),"histogram by tens",sorted(caphist.items()),
          "Q already excluded even granting every private mask",len(fail))
print("module",work/"local.py")
```
