```python
from pathlib import Path
import sys, time
from collections import Counter

work = Path("/tmp/forest7x7_kreb3dsq")
sys.path.insert(0, str(work))
import experiment as ex

joint_source = r'''
from functools import lru_cache
import experiment as ex

START = (127,)*7
DEG = (3,3,3,4,4,4,4)
# One byte per high-row subset. No carry or borrow between bytes:
# the biased differences in the flow test lie between 103 and 153.
GUARD = int.from_bytes(bytes([128])*128, "little")
CAP = {d: [int.from_bytes(bytes(min(d,(m&s).bit_count()) for s in range(128)),
                          "little") for m in range(128)] for d in (3,4)}

def prepare(F, reverse=False):
    d = ex.margins(F)
    need = int.from_bytes(bytes(sum(d[i] for i in ex.bits(s)) for s in range(128)),
                          "little")
    @lru_cache(None)
    def flow(S):
        supply = sum(CAP[t][m] for t,m in zip(DEG,S))
        return ((GUARD+supply-need) & GUARD) == GUARD

    opts = []
    byedge = {}
    for U,q,ps,c in ex.projections(F):
        if reverse:
            c = ex.tr_edges(c)
        Qs = tuple(Q for Q in range(128)
                   if Q.bit_count()==q and (Q&7).bit_count() in ps)
        idx = len(opts)
        opts.append((U,q,ps,c,Qs))
        for e in ex.bits(c):
            byedge.setdefault(e,[]).append(idx)

    @lru_cache(None)
    def forced(S):
        c = 0
        for U,q,ps,cover,Qs in opts:
            a = sum(not (m&U) for m in S[:3])
            b = sum(not (m&U) for m in S[3:])
            if any(p<=a and q-p<=b for p in ps):
                c |= cover
        return c

    @lru_cache(None)
    def choose(S,idx):
        U,q,ps,c,Qs = opts[idx]
        states = set()
        for Q in Qs:
            V = [m & ~U if Q>>j & 1 else m for j,m in enumerate(S)]
            states.add(tuple(sorted(V[:3])+sorted(V[3:])))
        return tuple(sorted(s for s in states if flow(s)))

    @lru_cache(None)
    def advance(S,e):
        return tuple(sorted({s for idx in byedge.get(e,()) for s in choose(S,idx)}))

    assert flow(START)
    return forced,advance,flow

def joint(F):
    f0,a0,t0 = prepare(F)
    f1,a1,t1 = prepare(ex.transpose(F),True)
    goal = sum(m<<(7*i) for i,m in enumerate(F))
    seen = set()
    def visit(X,Y):
        if (X,Y) in seen:
            return None
        seen.add((X,Y))
        left = goal & ~(f0(X)|f1(Y))
        if not left:
            return X,Y
        best = None
        for e in ex.bits(left):
            xs,ys = a0(X,e),a1(Y,e)
            if not xs and not ys:
                return None
            if best is None or len(xs)+len(ys)<len(best):
                best = [(x,Y) for x in xs]+[(X,y) for y in ys]
        for x,y in best:
            ans = visit(x,y)
            if ans is not None:
                return ans
        return None
    ans = visit(START,START)
    return ans,len(seen),t0.cache_info().misses+t1.cache_info().misses
'''
(work/"joint_search.py").write_text(joint_source)
import joint_search as js

forests = [tuple(map(int,line.split())) for line in (work/"survivors.txt").read_text().splitlines()]
assert len(forests)==15
t = time.monotonic()
passed = []
counts = Counter()
for i,F in enumerate(forests):
    ans,nodes,flows = js.joint(F)
    counts["joint states visited"] += nodes
    counts["block flow tests"] += flows
    if ans is not None:
        passed.append(F)
    print(i+1, F, "joint feasible:",ans is not None,
          "states:",nodes,"flow tests:",flows,flush=True)
(work/"joint_survivors.txt").write_text("\n".join(" ".join(map(str,F)) for F in passed))
print("first failures: margins/matching",198,"individual rectangles",1059-15,
      "joint rectangles",15-len(passed),"pass",len(passed))
print(dict(counts),"seconds",round(time.monotonic()-t,2))
```
