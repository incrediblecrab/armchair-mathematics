```python
from pathlib import Path
from itertools import combinations
from math import comb
from time import monotonic
from pysat.solvers import Cadical195

work = Path("/tmp/mc4ap8_4owks827")
src = (work / "encoding.py").read_text()
assert src.count("        misses = []") == 1
assert src.count("            p = q") == 1
src = src.replace("        misses = []", "        outer = [p]\n        misses = []")
src = src.replace("            p = q", "            p = q\n            outer.append(p)")
anchor = "        self.exact(misses, 129-m)"
assert src.count(anchor) == 1

extra = r'''
        # Peel the same AP8 from its other endpoint: smallest column in
        # each row, then largest row in each column, alternately.
        p = outer[0]
        inner = [p]
        misses2 = []
        for t in range(6):
            q = {}
            for v in self.V:
                line = ([(v,b) for b in self.V if (v,b) in p] if t%2 == 0
                        else [(a,v) for a in reversed(self.V) if (a,v) in p])
                if not line:
                    continue
                seen = -1
                for e in line:
                    if seen != -1:
                        q[e] = self.both(p[e], seen)
                    seen = self.either(seen, p[e])
                misses2.append(-seen)
            inner.append(q)
            p = q
        assert len(misses2) == 129
        for t in range(7):
            for e in outer[t].keys() & inner[6-t].keys():
                # The two partial zigzags concatenate at e. Vertices of
                # the inner extension are strictly inside the endpoints
                # of e, and those of the outer extension strictly outside.
                self.add(-outer[t][e], -inner[6-t][e])
        self.exact(misses2, 129-m)

        D = 2*(m-125)
        surplus = {}
        for v in self.V:
            deg = self.scan([-r[v,w] for w in self.V if w != v],10+D)[-1]
            self.add(deg[10])
            surplus[v] = [1] + deg[11:] + [-1]
        self.exact([z for v in self.V for z in surplus[v][1:-1]], D)

        # A pair has at least 3-da-db common red neighbours if red,
        # and at least 5-da-db if blue, where dv = blue_degree(v)-10.
        # If there is a detour on this arc, all common neighbours lie on it.
        for u,v in o:
            interior = (v-u)%25-1
            for base,guard in [(3,()),(5,(r[u,v],))]:
                need = base-interior
                if need <= 0:
                    continue
                for a in range(need):
                    b = need-1-a
                    za = surplus[u][min(a+1,D+1)]
                    zb = surplus[v][min(b+1,D+1)]
                    self.add(-det[u,v], *guard, za, zb)

        # Each saturated directional class is a blue 7-clique.
        # In its increasing order s1,...,s7, no blue edge can run
        # from before s1 to s7, or from s4 to strictly between s4,s5.
        # Either edge alone extends the clique to the specified blue AP8.
        for v in self.V:
            line = [w for w in self.V if w != v]
            for pool in ([o[v,w] for w in line], [o[w,v] for w in line]):
                cnt = self.scan(pool,7)
                full = cnt[-1][7]
                for i,x in enumerate(line):
                    at7 = self.both(pool[i],cnt[i][6])
                    at4 = self.both(pool[i],self.both(cnt[i][3],-cnt[i][4]))
                    for j,y in enumerate(line[:i]):
                        self.add(-at7, cnt[j+1][1], r[y,x])
                    for j in range(i+1,len(line)):
                        self.add(-full,-at4,cnt[j+1][5],r[x,line[j]])
'''
src = src.replace(anchor, anchor + "\n" + extra)
(work / "strengthened.py").write_text(src)
exec(src)

# Measure how much AP8 avoidance prunes the projected orientation
# words, independently of SAT. A 1 is outgoing, a 0 incoming. Maximize
# red edges on the 14 neighbours: only an earlier 1 and later 0 can
# be red. Every AP8 in the complementary forced-blue graph rules out
# the word. The cut is the number of neighbours scanned before wrapping
# from vertex 25 to vertex 1.
def forced_ap(word, cut):
    seq = list(range(cut,14)) + list(range(cut))
    L = [[1]*14 for _ in seq]
    R = [[1]*14 for _ in seq]
    for width in range(1,14):
        for i in range(14-width):
            j = i+width
            a,b = sorted((seq[i],seq[j]))
            blue = not (word[a] and not word[b])
            L[i][j] = max(L[i][j-1], 1+R[i+1][j] if blue else 1)
            R[i][j] = max(R[i+1][j], 1+L[i][j-1] if blue else 1)
            if L[i][j] >= 8:
                return True
    return False

survive = [0]*15
ballots = 0
for positions in combinations(range(14),7):
    word = [int(i in positions) for i in range(14)]
    if any(2*sum(word[:i]) < i for i in range(1,15)):
        continue
    ballots += 1
    for cut in range(15):
        survive[cut] += not forced_ap(word,cut)
print("saturated ballot words",ballots,"surviving forced-blue AP8 by cut 0..14",
      survive,flush=True)

for m in (129,125,128,126,127):
    f = Instance(m)
    start = monotonic()
    with Cadical195(bootstrap_with=f.C) as s:
        ans = None
        while ans is None and monotonic()-start < 40:
            s.conf_budget(3000)
            ans = s.solve_limited()
        print("blue",m,"vars",f.nv,"clauses",len(f.C),"result",ans,
              "conflicts",s.accum_stats()["conflicts"],
              "sec",round(monotonic()-start,2),flush=True)
        if ans is True:
            pos = set(s.get_model())
            bits = "".join("1" if f.R[e] in pos else "0" for e in f.pairs)
            counts = recount(25,bits)
            print("lex red bits",bits,"independent (blue, MC4, AP8)",counts,
                  "tuple totals",comb(25,4),comb(25,8),flush=True)
            assert counts == (m,0,0)
            (work/f"witness-{m}.bits").write_text(bits)
            break
```
