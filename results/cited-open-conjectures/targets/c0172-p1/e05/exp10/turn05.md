```python
from collections import Counter
from functools import cache
from itertools import product
import numpy as np

# Extract a smaller positive certificate from the same ring search: can
# each star be witnessed entirely inside ONE incident cell? Ignore mixed
# masks only for this sufficient test, not to infer noncolorability.
R = (0,2,8,3)
H = ((0,1,7,3),(1,4,8,7))
T = ((0,1,6),(0,2,4),(0,4,6),(1,4,6),(2,4,8),(3,5,7),(3,5,8),(5,7,8))
N = [set() for _ in range(9)]
for h in (R,*H,*T):
    for v,w in zip(h,h[1:]+h[:1]):
        N[v].add(w)
        N[w].add(v)
D = [tuple(R[(i+d*j)%4] for j in range(4)) for i in range(4) for d in (1,-1)]
W = list(product(range(4),repeat=4))

@cache
def path(t,w):
    i = t%2
    a,x,b,y = w[i:]+w[:i]
    for mids in product(range(4),repeat=1+t//2):
        s = (x,)+mids+(y,)
        if all(c not in (a,b) for c in s) and all(j!=k for j,k in zip(s,s[1:])):
            return True
    return False

# All tips use 2,3. Swapping them fixes p=0,q=0/1, so a cell needs
# only the tip-change bit. Bits 3,2,1,0 witness p,q,left,right locally.
@cache
def prune(s):
    return tuple(z for z in sorted(s) if not any(z!=v and (z>>4)==(v>>4)
                 and (z|v)==v for v in s))

C = ((np.arange(4**9,dtype=np.uint32)[:,None]>>(2*np.arange(9,dtype=np.uint32)))&3).astype(np.uint8)
B = np.uint8(1)<<C
pc = np.array([m.bit_count() for m in range(16)],dtype=np.uint8)
good = np.stack([pc[np.bitwise_or.reduce(B[:,sorted(ns)],axis=1)]>=3 for ns in N],axis=1)
assert min(map(len,N))>=3
accept = np.array([[path(t,w) for w in W] for t in range(4)])
allow = [accept[:,sum(C[:,v].astype(np.uint16)*4**(3-i) for i,v in enumerate(h))] for h in H]
letters = {s:Counter() for s in ("marked","full","ordinary")}
for t,u in product(range(-1,4),repeat=2):
    if (t,u)==(-1,-1):
        continue
    use = np.ones(len(C),dtype=bool)
    covered = set()
    for j,k in enumerate((t,u)):
        if k!=-1:
            covered.update(H[j])
            use &= allow[j][k]
    for v in set(range(9))-covered-set(R):
        use &= good[:,v]
    for p,l,q,r in D:
        pair = []
        for qc in (0,1):
            ix = np.flatnonzero(use & (C[:,p]==0) & (C[:,q]==qc) & (C[:,l]==2) & (C[:,r]>=2))
            z = (C[ix,r]-2)<<4
            for v,sh in ((p,3),(q,2),(l,1),(r,0)):
                z |= (1<<sh) if v in covered else good[ix,v].astype(np.uint8)<<sh
            pair.append(prune(frozenset(np.unique(z).tolist())))
        letters["marked" if -1 in (t,u) else "full"][tuple(pair)] += 1
for t in range(4):
    pair = tuple(tuple(16*d+15 for d in (0,1) if path(t,(0,2,q,2+d))) for q in (0,1))
    letters["ordinary"][pair] += 1

def strong(A):
    return sum(1<<(z>>4) for z in A if (z&15)==15)

for k,L in letters.items():
    hist = Counter()
    for (a,b),m in L.items():
        hist[strong(a),strong(b)] += m
    print(k,"all four terminals locally satisfied: (equal,unequal) parity permissions"
          " (1=stay, 2=switch, 3=either, 0=neither):",sorted(hist.items()))

@cache
def join(A,B):
    return prune(frozenset(((a^b)&16)|((a|b)&12)|(a&2)|(b&1)
                           for a in A for b in B if (a&1) or (b&2)))

def closes(A):
    return any(z<16 and (z&12)==12 and (z&3)!=0 for z in A)

for hard in (True,False):
    def norm(a):
        return tuple(v for v in a if not hard or (v&15)==15)
    dp,alpha = Counter(),Counter()
    for (a,b),m in letters["marked"].items():
        dp[norm(a),norm(b),False] += m
    for k in ("full","ordinary"):
        for (a,b),m in letters[k].items():
            alpha[norm(a),norm(b),k=="full"] += m
    print("Sufficient certificate:", "every cell satisfies every terminal" if hard else
          "each terminal satisfied in at least one incident cell")
    seen = {}
    repeat = None
    for n in range(1,21):
        state = frozenset(dp)
        if state in seen and repeat is None:
            repeat=(seen[state],n)
        seen.setdefault(state,n)
        hist = Counter()
        for (a,b,f),m in dp.items():
            if f:
                hist[closes(a),closes(b)] += m
        if n in (3,5,7):
            assert sum(hist.values())==64*(132**(n-1)-4**(n-1))
            print(n, sorted(hist.items()))
        if n>=7 and repeat:
            print("recurrent state-set lengths",repeat,"size",len(state))
            break
        nxt = Counter()
        for (a,b,h),m in dp.items():
            for (c,d,f),v in alpha.items():
                nxt[join(a,c),join(b,d),h or f] += m*v
        dp=nxt
```
