```python
from pathlib import Path
from tempfile import mkdtemp
import ctypes.util, importlib.util, shutil

work = Path(mkdtemp(prefix="tprop1-", dir="."))
print("workspace:", work, flush=True)
print("exact solver availability:",
      {p: bool(importlib.util.find_spec(p)) for p in ("z3", "cvc5", "pysmt", "pysat")},
      {p: shutil.which(p) for p in ("z3", "cvc5", "yices-smt2")},
      "libz3:", ctypes.util.find_library("z3"), flush=True)

src = r'''
from itertools import product
from collections import Counter
import hashlib, json

levels = (0, 1, 2, 5)
cols = tuple((s*x, s*y, s, s) for s in (1,-1)
             for x,y in product(levels, repeat=2))

def minimal(states):
    ans = []
    for z in sorted(set(states), key=lambda x:(sum(x), x)):
        if not any(all(a <= b for a,b in zip(w,z)) for w in ans):
            ans.append(z)
    return tuple(ans)

def covers(successors, target):
    return all(any(all(a <= b for a,b in zip(w,z)) for w in successors)
               for z in target)

# Reduced states are used only to reconstruct the reference words.
def step(states, col):
    x,y,s,_ = col
    out = []
    for p,q,d,e,f,h in states:
        for j in (0,1,2):
            # For a pool recipient, select largest deficit for a good,
            # smallest deficit for a chore; restore sorted pool labels.
            a,b = p+s,q+s
            if j == 2:
                if s > 0: b -= 4*s
                else: a -= 4*s
            if max(a,b) > 4: continue
            dx = x*(1-4*(j==0))
            dy = y*(1-4*(j==1))
            rx = max(0,-x if j==0 else x)
            ry = max(0,-y if j==1 else y)
            E = min(e+dx,d+dx-4*rx)
            H = min(h+dy,f+dy-4*ry)
            if max(E,H) <= 0:
                out.append((min(a,b),max(a,b),d+dx,E,f+dy,H))
    return minimal(out)

def reconstruct():
    words, refs = [()], [((0,)*6,)]
    transitions = witnesses = 0
    k = 0
    while k < len(refs):
        for c,col in enumerate(cols):
            nxt = step(refs[k],col)
            assert nxt, (words[k], col)
            hit = next((h for h,r in enumerate(refs) if covers(nxt,r)), None)
            if hit is None:
                hit = len(refs)
                refs.append(nxt)
                words.append(words[k]+(c,))
            transitions += 1
            witnesses += len(refs[hit])
        k += 1
        if k >= 1000:
            raise RuntimeError("reconstruction diverged from the reported size")
    return words, refs, transitions, witnesses

# Independent, fully labeled replay: evaluate the original inequality using
# utility totals and actual eligibility, before applying any state dominance.
def replay(word):
    states = {(0,)*8}
    for c in word:
        col = cols[c]
        out = set()
        for state in states:
            for j in range(4):
                z = []
                for i,u in enumerate(col):
                    D,Q = state[2*i:2*i+2]
                    assert (D-Q)%4 == 0
                    R = (D-Q)//4
                    D = D + u - 4*(u if i==j else 0)
                    R = max(R, 0, -u if i==j else u)
                    if D > 4*R: break
                    z.extend((D,D-4*R))
                else: out.add(tuple(z))
        states = minimal(out)
    return states

# For a fixed suffix map, let c_i be the number of missed goods plus
# three times the number of received chores. The map passes for *all*
# magnitudes iff c_i<=4 and D_i <= (4-c_i)R_i in every row:
# bound the unfavorable increments by c_i times the new largest repair.
# Necessity follows by zeroing favorable magnitudes and tying the others.
def capacities(state):
    cap = []
    for i in range(4):
        D,Q = state[2*i:2*i+2]
        R = (D-Q)//4
        cap.append(max(c for c in range(5) if D <= (4-c)*R))
    return tuple(cap)

def fixed_map_suffices(cap, ng, nc):
    for rec in product(range(4),repeat=ng+nc):
        if all(ng-rec[:ng].count(i)+3*rec[ng:].count(i) <= cap[i]
               for i in range(4)):
            return True
    return False
'''
(work / "search.py").write_text(src)
ns = {}
exec(src, ns)
from collections import Counter
from functools import lru_cache
import hashlib, json

words, refs, nt, nw = ns["reconstruct"]()
print("reconstruction: references, transitions, first-target witnesses:",
      len(words), nt, nw, "depths:", sorted(Counter(map(len,words)).items()), flush=True)
payload = json.dumps(words, separators=(",",":"))
(work/"words.json").write_text(payload)
print("word ID list sha256:", hashlib.sha256(payload.encode()).hexdigest(), flush=True)

fronts = [ns["replay"](w) for w in words]
assert all(fronts)
(work/"fronts.json").write_text(json.dumps(fronts, separators=(",",":")))
print("labeled minimal-state counts: total, min, max:",
      sum(map(len,fronts)), min(map(len,fronts)), max(map(len,fronts)), flush=True)
fixed = lru_cache(None)(ns["fixed_map_suffices"])
unresolved = {}
for k in range(1,5):
    for ng in range(k+1):
        ids = [idx for idx,F in enumerate(fronts)
               if not any(fixed(tuple(sorted(ns["capacities"](z))), ng, k-ng) for z in F)]
        unresolved[f"{ng}g{k-ng}c"] = ids
print("seeds still needing magnitude-dependent maps:",
      {key:len(ids) for key,ids in unresolved.items()}, flush=True)
(work/"unresolved.json").write_text(json.dumps(unresolved))
```
