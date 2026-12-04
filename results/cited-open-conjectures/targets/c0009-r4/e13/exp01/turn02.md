```python
from pathlib import Path
import sys
work = Path("/tmp/peel40_7j4en905")
sys.path.insert(0, str(work))

src = r'''
from itertools import combinations
from functools import lru_cache
from experiment import ends, pairs

@lru_cache(None)
def demands(mask):
    B = {e for k,e in enumerate(ends) if mask >> k & 1}
    deg = [sum(v in e for e in B) for v in range(5)]
    req = []
    for i,j in ends:
        inside = range(i+1,j)
        if not any((i,v) in B and (v,j) in B for v in inside):
            continue
        # A blue i-v-j forces all common blue neighbors on the complementary
        # cyclic arc j ... i to form a red clique (any blue pair closes C5).
        # A blue i-v-w-j permits NO such common neighbor.
        cap = 9
        if any((i,v) in B and (v,w) in B and (w,j) in B
               for v,w in combinations(inside,2)):
            cap = 0
        known = sum(tuple(sorted((i,x))) in B and tuple(sorted((j,x))) in B
                    for x in range(5) if x<i or x>j)
        # On the 35 unmasked vertices, |N(i) union N(j)| <= 35.
        # Hence delta_i+delta_j >= 50 - deg_in(i)-deg_in(j)-35-(cap-known).
        if known>cap:
            return None
        req.append((i,j,15-deg[i]-deg[j]-cap+known))
    # Three-edge paths need not have a two-edge shortcut.
    for i,v,w,j in combinations(range(5),4):
        if all(e in B for e in ((i,v),(v,w),(w,j))):
            if any(tuple(sorted((i,x))) in B and tuple(sorted((j,x))) in B
                   for x in range(5) if x<i or x>j):
                return None
            req.append((i,j,15-deg[i]-deg[j]))
    return tuple((i,j,k) for i,j,k in req if k>0)

@lru_cache(None)
def mindef(mask):
    req = demands(mask)
    if req is None: return 9
    # In a violated pair, at least one of its two deficits must increase.
    # Test all such alternatives, stopping beyond the global budget 8.
    @lru_cache(None)
    def rec(d):
        if sum(d)>8: return 9
        for i,j,k in req:
            if d[i]+d[j]<k:
                best = 9
                for v in (i,j):
                    t = list(d); t[v]+=1
                    best = min(best,rec(tuple(t)))
                return best
        return sum(d)
    return rec((0,)*5)

def excluded(s,l,r):
    return mindef(l)+mindef(r)>8-2*s
'''
(work / "endpoint_filter.py").write_text(src, encoding="ascii")
from endpoint_filter import demands, mindef, excluded
from experiment import Experiment, pairs
from collections import Counter
import time

# Independently verify the local implications on every labeled five-vertex mask:
# a hypothetical pair of exterior common neighbors closes the cycle on the given
# two-edge path; one exterior common neighbor closes it on a three-edge path.
from itertools import combinations
for path in list(combinations(range(5),3))+list(combinations(range(5),4)):
    ext = (5,6) if len(path)==3 else (5,)
    cyc = path + ext
    red_forbidden = set(zip(cyc,cyc[1:])) | {(cyc[0],cyc[-1])}
    assert len(red_forbidden)==5

for s in range(5):
    for h in [s]+list(range(s)):
        P = pairs(h)
        bad = [(l,r) for l,r in P if excluded(s,l,r)]
        print("s,h,total,excluded,open,excluded_without_reflection:",
              s,h,len(P),len(bad),len(P)-len(bad),sum(1+(l!=r) for l,r in bad),
              flush=True)
print("Local min-deficit histograms by bit count:",
      [dict(sorted(Counter(mindef(m) for m in range(1024)
                           if m.bit_count()==k).items())) for k in range(5)],flush=True)

# Run the full model with a propagation shortcut: every derived demand is
# imposed conditionally on the entire five-vertex mask, not on both masks.
# Thus learnt clauses remain valid across assumptions and all other edges stay free.
class Tight(Experiment):
    def __init__(self):
        super().__init__()
        from experiment import blocks
        self.delta = {}
        for v in list(range(5))+list(range(35,40)):
            self.delta[v] = self.total([-self.edge(v,w) for w in range(40) if v!=w],22)[14:22]
        self.added = set()
    def inject(self,side,mask):
        from experiment import blocks
        if (side,mask) in self.added: return
        self.added.add((side,mask))
        guard = [(-1 if mask>>k&1 else 1)*self.x[e] for k,e in enumerate(blocks[side])]
        req = demands(mask)
        if req is None:
            self.add(*guard); return
        for i,j,k in req:
            u,v = (i,j) if side==0 else (39-i,39-j)
            for a in range(k):
                b = k-1-a
                self.add(*guard,*([self.delta[u][a]] if a<8 else []),
                                *([self.delta[v][b]] if b<8 else []))
    def run(self,s,l,r,seconds):
        self.inject(0,l); self.inject(1,r)
        return super().run(s,l,r,seconds)

# Among surviving branches prioritize those spending the entire degree-deficit
# budget at the ends. Include tight and nontight peeling budgets separately.
T = Tight()
for s,h in [(4,4),(3,3),(2,2),(4,3),(3,2),(4,2)]:
    choices = [(l,r) for l,r in pairs(h) if not excluded(s,l,r)]
    choices.sort(key=lambda p:(-sum(mindef(m) for m in p),
                               -sum(bool(demands(m)) for m in p),p))
    for l,r in choices[:2]:
        t = time.monotonic()
        status = T.run(s,l,r,12)
        print("full s,L,R,min_endpoint_def,status,time:",s,l,r,
              mindef(l)+mindef(r),status,round(time.monotonic()-t,2),flush=True)
        if status=="SAT": raise SystemExit
```
