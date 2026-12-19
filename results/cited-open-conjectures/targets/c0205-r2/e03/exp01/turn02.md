```python
from pathlib import Path

work = Path("/tmp/digraph3_zx9w8654")
src = r'''
from itertools import combinations
from collections import Counter
import pickle
import time
import numpy as np
from pysat.solvers import Solver

def positions(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def minimal_masks(values):
    kept = []
    for m in sorted(set(map(int, values)), key=int.bit_count):
        if not any((t & m) == t for t in kept):
            kept.append(m)
    return kept

def degree_clauses(group, r, exact):
    n = len(group)
    if r > n or (exact and r < 0):
        yield []
        return
    if r > 0:
        yield from combinations(group, n-r+1)
    if exact and r < n:
        for t in combinations(group, r+1):
            yield [-v for v in t]

class Joint:
    def __init__(self, x, y):
        self.x, self.y = x, y
        n = x+y
        self.arcs = [(u,v) for u in range(n) for v in range(n)
                     if u != v and (u < x) == (v < x)]
        self.groups = [[i+1 for i,(u,v) in enumerate(self.arcs) if u == t]
                       for t in range(n)] + [
                       [i+1 for i,(u,v) in enumerate(self.arcs) if v == t]
                       for t in range(n)]
        group_masks = [sum(1 << (i-1) for i in g) for g in self.groups]
        xx = (1 << x)-1
        rect = [[sum(1 << (i*y+j) for i in positions(a) for j in positions(b))
                 for b in range(1 << y)] for a in range(1 << x)]
        fc, hc, internal, aa, bb, has_ax, has_by, caps = [], [], [], [], [], [], [], []
        full = (1 << n)-1
        for s,t in combinations(range(n),2):
            alive = full ^ (1 << s) ^ (1 << t)
            A = (alive-1) & alive
            while A:
                B = alive ^ A
                ax,bx,ay,by = A & xx,B & xx,A >> x,B >> x
                fc.append(rect[ax][by])
                hc.append(rect[bx][ay])
                aa.append(rect[ax][ay])
                bb.append(rect[bx][by])
                has_ax.append(bool(ax))
                has_by.append(bool(by))
                ban = sum(1 << i for i,(u,v) in enumerate(self.arcs)
                          if ((A >> u) & 1) and ((B >> v) & 1))
                internal.append(ban)
                caps.append([(g & ~ban).bit_count() for g in group_masks])
                A = (A-1) & alive
        assert len(fc) == 28050
        self.fc,self.hc,self.internal,self.aa,self.bb = [
            np.array(v,dtype=np.uint64) for v in (fc,hc,internal,aa,bb)]
        self.has_ax,self.has_by = np.array(has_ax),np.array(has_by)
        self.caps = np.ascontiguousarray(np.array(caps,dtype=np.int8).T)

    def solve(self, H, F):
        x,y = self.x,self.y
        hm = sum(1 << (i*y+j) for j,m in enumerate(H) for i in positions(m))
        hf,ff = np.uint64(hm),np.uint64(F)
        fx = [0]*x
        fy = [0]*y
        for e in positions(F):
            i,j = divmod(e,y)
            fx[i] += 1
            fy[j] += 1
        dx = [sum((m >> i) & 1 for m in H) for i in range(x)]
        dy = [m.bit_count() for m in H]
        lower = ([3-t for t in fx] + [max(0,4-t) for t in dy] +
                 [max(0,4-t) for t in dx] + [3-t for t in fy])
        exact = [True]*x + [False]*y + [False]*x + [True]*y
        cross = self.hc & hf
        no_f = (self.fc & ff) == 0
        possible = no_f & (cross != 0) & ((cross & (cross-np.uint64(1))) == 0)
        possible &= ~self.has_ax | ((self.aa & ff) != 0)
        possible &= ~self.has_by | ((self.bb & ff) != 0)
        for cap,r in zip(self.caps,lower):
            if r:
                possible &= cap >= r
        cross1, ban1 = cross[possible], self.internal[possible]
        clauses = [list(c) for g,r,eq in zip(self.groups,lower,exact)
                   for c in degree_clauses(g,r,eq)]
        selectors = {}
        for e in positions(hm):
            bans = minimal_masks(ban1[cross1 == np.uint64(1 << e)])
            assert bans, ("stage-one survivor lost its last witness",H,F,e)
            if bans == [0]:
                continue
            choices = []
            for b in bans:
                if b.bit_count() == 1:
                    choices.append(-b.bit_length())
                else:
                    if b not in selectors:
                        w = len(self.arcs)+len(selectors)+1
                        selectors[b] = w
                        clauses.extend([[-w,-(i+1)] for i in positions(b)])
                    choices.append(selectors[b])
            clauses.append(choices)

        # Each remaining directed cut needs at least one selected internal arc.
        # Add violated cuts lazily; each added clause is necessary for every completion.
        rounds = 0
        with Solver(name='g4', bootstrap_with=clauses) as sat:
            while sat.solve():
                model = sum(1 << (v-1) for v in sat.get_model()
                            if 0 < v <= len(self.arcs))
                if not rounds:
                    need = np.unique(self.internal[no_f & (cross == 0)])
                violated = need[(need & np.uint64(model)) == 0]
                if not len(violated):
                    edges = [self.arcs[i] for i in positions(model)]
                    edges += [(i,x+j) for i,j in (divmod(e,y) for e in positions(F))]
                    edges += [(x+j,i) for i,j in (divmod(e,y) for e in positions(hm))]
                    return "SAT",rounds,sorted(edges)
                for b in minimal_masks(violated):
                    sat.add_clause([i+1 for i in positions(b)])
                rounds += 1
        return ("UNSAT before connectivity cuts" if not rounds else
                "UNSAT after connectivity cuts"),rounds,None

def certificate(x,y,edges):
    n = x+y
    E = set(edges)
    assert len(E) == len(edges) and all(0 <= u < n and 0 <= v < n and u != v for u,v in E)
    adj = [{v for u,v in E if u == i} for i in range(n)]
    deg = [(sum(i in a for a in adj),len(adj[i])) for i in range(n)]
    assert all(di >= 4 and do == 3 for di,do in deg[:x])
    assert all(di == 3 and do >= 4 for di,do in deg[x:])
    sets = [s for k in range(3) for s in combinations(range(n),k)]
    def reached(u,s,skip=None):
        seen,stack = {u},[u]
        while stack:
            a = stack.pop()
            for b in adj[a]:
                if (a,b) != skip and b not in s and b not in seen:
                    seen.add(b)
                    stack.append(b)
        return seen
    for s in sets:
        alive = set(range(n)).difference(s)
        assert all(reached(u,s) == alive for u in alive)
    witnesses = []
    for u,v in edges:
        s = next((s for s in sets if u not in s and v not in s and
                  v not in reached(u,s,(u,v))),None)
        assert s is not None, (u,v)
        witnesses.append((u,v,s))
    return dict(arcs=edges, indegree_outdegree=deg,
                strongly_connected_deletion_sets=len(sets), deletion_witnesses=witnesses)

def run_joint(root):
    cache = {}
    for key in [(4,7,3,10),(5,6,3,9),(5,6,3,10),(5,6,4,10)]:
        x,y,l,h = key
        reps = pickle.loads((root/("case_%d_%d_%d_%d.pkl"%key)).read_bytes())
        if reps and (x,y) not in cache:
            cache[x,y] = Joint(x,y)
        counts, hist = Counter(), Counter()
        start = time.monotonic()
        for H,F in reps:
            outcome,rounds,edges = cache[x,y].solve(H,F)
            counts[outcome] += 1
            hist[rounds] += 1
            if edges is not None:
                cert = certificate(x,y,edges)
                print("VERIFIED HIT",key,"H",H,"F",F,cert,flush=True)
                return
        assert sum(counts.values()) == len(reps)
        print(key,"screen survivors",len(reps),"joint results",dict(counts),
              "cut-round histogram",dict(sorted(hist.items())),
              "seconds",round(time.monotonic()-start,2),flush=True)
'''
(work/"joint.py").write_text(src)
exec(compile(src,str(work/"joint.py"),"exec"))
run_joint(work)
```
