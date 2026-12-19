```python
from pathlib import Path
import tempfile
work = Path(tempfile.mkdtemp(prefix="sixrow_"))
src = r'''
from itertools import combinations, permutations
from collections import Counter
import random, time
import numpy as np

N = 16
I = tuple(range(N))
def images(*cs):
    p = list(I)
    for c in cs:
        for i,j in zip(c,c[1:]+c[:1]):
            p[i] = j
    return tuple(p)
def pack(p):
    return sum(int(x) << (4*i) for i,x in enumerate(p))
def unpack(v):
    return tuple((v>>(4*i))&15 for i in I)
def cycles(U):
    for tail in permutations(U[1:]):
        yield (U[0],)+tail
pairs = list(combinations(I,2))
A,B = np.asarray([(4*a,4*b) for a,b in pairs],dtype=np.uint64).T
def hits(v):
    w = np.uint64(v)
    d = ((w>>A)^(w>>B))&np.uint64(15)
    return (w^(d<<A)^(d<<B)).tolist()
def extend(q,a,b):
    s,t = 4*a,4*b
    d = ((q>>s)^(q>>t))&15
    return q^(d<<s)^(d<<t)

class Shell:
    def __init__(self, split, seed):
        self.split = split
        self.rng = random.Random(seed)
        b = images((0,1,2,3),(4,5)) if split else images((0,1,2,3,4))
        self.roots = (I,b)
        self.rows = {}
        self.five = {}
        self.byroot = [[],[]]
        for j,g in enumerate(self.roots):
            def translated(c):
                v = pack(g)
                for a,b in zip(c,c[1:]+c[:1]):
                    v ^= (g[a]^g[b]) << (4*a)
                return v
            for F in combinations(I,4):
                outside = tuple(x for x in I if x not in F)
                for c in cycles(F):
                    self.rows.setdefault(translated(c),[]).append((j,outside))
            for U in combinations(I,5):
                for c in cycles(U):
                    v = translated(c)
                    self.byroot[j].append(v)
                    self.five[v] = self.five.get(v,0) | (1<<j)
        self.owner = {}
        self.chosen = set()
        self.frozen = set()
        self.n5 = [0,0]
        self.missing = set(self.rows)
        for g in self.roots:
            v = pack(g)
            self.add(v,hits(v))
            self.frozen.add(v)
    def add(self,v,hh):
        assert v not in self.chosen and not any(h in self.owner for h in hh)
        self.chosen.add(v)
        flag = self.five.get(v,0)
        for j in range(2):
            self.n5[j] += (flag>>j)&1
        self.owner.update(dict.fromkeys(hh,v))
        self.missing.difference_update(hh)
    def remove(self,v):
        assert v not in self.frozen and v not in self.five
        self.chosen.remove(v)
        for h in hits(v):
            assert self.owner.pop(h) == v
            if h in self.rows:
                self.missing.add(h)
    def seed_fives(self):
        for j in range(2):
            L = self.byroot[j][:]
            self.rng.shuffle(L)
            for v in L:
                if self.n5[j] == 910:
                    break
                if v in self.chosen or any(self.n5[k] == 910 and self.five[v]&(1<<k) for k in range(2)):
                    continue
                hh = hits(v)
                if self.owner.keys().isdisjoint(hh):
                    self.add(v,hh)
                    self.frozen.add(v)
        assert self.n5 == [910,910]
    def candidates(self,q):
        outside = self.rows[q][0][1]
        vs = [extend(q,a,b) for a,b in combinations(outside,2)]
        self.rng.shuffle(vs)
        return (v for v in vs if v not in self.five)
    def fill(self):
        self.seed_fives()
        initial = len(self.missing)
        todo = sorted(self.missing)
        self.rng.shuffle(todo)
        for q in todo:
            if q in self.missing:
                for v in self.candidates(q):
                    hh = hits(v)
                    if self.owner.keys().isdisjoint(hh):
                        self.add(v,hh)
                        break
        greedy = len(self.missing)
        stuck = set()
        best = greedy
        steps = 0
        start = time.monotonic()
        while self.missing-stuck and steps < 8000 and time.monotonic()-start < 65:
            steps += 1
            q = self.rng.choice(sorted(self.missing-stuck))
            choice = None
            for v in self.candidates(q):
                hh = hits(v)
                blocked = {self.owner[h] for h in hh if h in self.owner}
                if not self.frozen.isdisjoint(blocked):
                    continue
                if choice is None or len(blocked)<len(choice[2]):
                    choice = (v,hh,blocked)
                    if not blocked:
                        break
            if choice is None:
                stuck.add(q)
                continue
            v,hh,blocked = choice
            for w in blocked:
                self.remove(w)
            self.add(v,hh)
            best = min(best,len(self.missing))
        print("split",self.split,"union rows",len(self.rows),"unfilled after fives/greedy/repair",
              initial,greedy,len(self.missing),"repair steps",steps,"best",best,"frozen-blocked",len(stuck),
              "centers",len(self.chosen),"distinct global transposition hits",len(self.owner),
              "five counts",self.n5,flush=True)
'''
(work/"shell.py").write_text(src)
print("workspace",str(work),flush=True)
import sys, gc
sys.path.insert(0,str(work))
from shell import Shell
for split in (False,True):
    s = Shell(split,1600+int(split))
    s.fill()
    (work/("split" if split else "cycle")).write_text("\n".join(f"{v:016x}" for v in sorted(s.chosen)))
    del s
    gc.collect()
```
