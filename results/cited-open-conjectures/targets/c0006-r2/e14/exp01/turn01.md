```python
from pathlib import Path
import tempfile

root = Path(tempfile.mkdtemp(prefix="mc6_ap6_halves_", dir=".")).resolve()
print("Work directory:", root, flush=True)
src = r'''
from itertools import combinations, product
from pathlib import Path
from math import comb
from time import monotonic
import hashlib
import numpy as np
from pysat.solvers import Solver

ROOT = Path(__file__).resolve().parent

def half_words():
    # A saturated half has a blue AP6 iff its word contains one of
    # these six-letter subsequences. Keep all matched prefixes in a bitset.
    bad = [p for p in product(range(3), repeat=6)
           if all(p[i] >= p[j] for i,j in [(0,5),(1,5),(1,4),(2,4),(2,3)])]
    match = [0,0,0]
    starts = ends = 0
    for t,p in enumerate(bad):
        starts |= 1 << (6*t)
        ends |= 1 << (6*t+5)
        for i,x in enumerate(p):
            match[x] |= 1 << (6*t+i)
    def visit(w, state):
        if len(w) == 14:
            yield w
            return
        for x in range(3):
            new = state | (((state << 1) | starts) & match[x])
            if not (new & ends):
                yield from visit(w+(x,), new)
    words = list(visit((),0))
    assert len(words) == 158 and words == sorted(words)
    for w in words:
        assert not any(w[a]>=w[f] and w[b]>=w[f] and w[b]>=w[e]
                       and w[c]>=w[e] and w[c]>=w[d]
                       for a,b,c,d,e,f in combinations(range(14),6))
    return words

def setup():
    W = half_words()
    (ROOT/"words.txt").write_text("".join("".join(str(x+1) for x in w)+"\n" for w in W))
    E = np.zeros((28,28),dtype=np.int16)
    for v,(i,j) in enumerate(combinations(range(28),2),1):
        E[i,j] = v
    def rank(i,r): return 379 + 3*i + r
    def choice(h,t): return 463 + len(W)*h + t
    clauses = []
    for h in range(2):
        selectors = [choice(h,t) for t in range(len(W))]
        clauses.append(selectors)
        for t,w in enumerate(W):
            for i,r in enumerate(w):
                clauses.append([-selectors[t],rank(14*h+i,r)])
        for i in range(14):
            D = [rank(14*h+i,r) for r in range(3)]
            clauses.append(D)
            clauses.extend([[-p,-q] for p,q in combinations(D,2)])
            for r in range(3):
                clauses.append([-D[r]]+[s for s,w in zip(selectors,W) if w[i]==r])
        for i,j in combinations(range(14),2):
            edge = int(E[14*h+i,14*h+j])
            # Direct table support for a red edge. Rank increases remain free.
            clauses.append([-edge]+[s for s,w in zip(selectors,W) if w[i]<w[j]])
    for i in range(14):
        for j in range(14,28):
            for r,s in product(range(3),repeat=2):
                if (r,s) not in [(0,2),(2,0)]:
                    clauses.append([-rank(i,r),-rank(j,s),int(E[i,j])])
    a,b,c,d,e,f = np.asarray(list(combinations(range(28),6)),dtype=np.int16).T
    red = np.stack([E[a,b],E[b,c],E[c,d],E[d,e],E[e,f],E[a,f]])
    blue = np.stack([E[a,f],E[b,f],E[b,e],E[c,e],E[c,d]])
    return E, clauses, red, blue

def check_witness(E, values):
    masks = [sum(1 << (j-i-1) for j in range(i+1,28) if values[E[i,j]])
             for i in range(28)]
    def R(i,j): return (masks[i] >> (j-i-1)) & 1
    nr = nb = n = 0
    for a,b,c,d,e,f in combinations(range(28),6):
        n += 1
        nr += R(a,b)*R(b,c)*R(c,d)*R(d,e)*R(e,f)*R(a,f)
        nb += not (R(a,f) or R(b,f) or R(b,e) or R(c,e) or R(c,d))
    print("Independent check: six-sets, red MC6, blue AP6:", n,nr,nb, flush=True)
    assert (n,nr,nb)==(376740,0,0)
    out = " ".join(format(m,"x") for m in masks)
    (ROOT/"witness.txt").write_text(out+"\n")
    print("Red row masks:",out,flush=True)

def cut(z,red,blue):
    if z>0: return blue[:,z-1].tolist()
    return (-red[:,-z-1]).tolist()

def search(seconds=200):
    E,base,red,blue = setup()
    log = ROOT/"hits.txt"
    old = list(map(int,log.read_text().split())) if log.exists() else []
    print("Table size per half:",158,"ordered pairs:",158**2,
          "base clauses:",len(base),"restored cuts:",len(old),flush=True)
    rng = np.random.default_rng(413+len(old))
    deadline = monotonic()+seconds
    with Solver(name="m22",bootstrap_with=base) as s, log.open("a") as out:
        for z in old: s.add_clause(cut(z,red,blue))
        s.set_phases(list(range(1,379)))
        rounds = 0
        added = [0,0]
        while monotonic()<deadline:
            s.conf_budget(8000)
            ok = s.solve_limited()
            if ok is None: continue
            if not ok:
                print("Search UNSAT; fresh proof check needed.",
                      "new rounds",rounds,"new red/blue cuts",added,
                      "total cuts",len(old)+sum(added),flush=True)
                (ROOT/"search_unsat").touch()
                return
            model = s.get_model()
            val = np.zeros(len(model)+1,dtype=np.bool_)
            val[[x for x in model if x>0]] = True
            hits = []
            for t,table in enumerate((red,blue)):
                color = val if t==0 else ~val
                ok_sets = color[table[0]]
                for row in table[1:]:
                    ok_sets &= color[row]
                idx = np.flatnonzero(ok_sets)
                if len(idx)>384:
                    idx = rng.choice(idx,384,replace=False)
                added[t] += len(idx)
                hits.extend(((1 if t else -1)*(idx+1)).tolist())
            if not hits:
                check_witness(E,val)
                return
            for z in hits: s.add_clause(cut(z,red,blue))
            out.write(" ".join(map(str,hits))+"\n")
            out.flush()
            rounds += 1
            if rounds%100==0:
                print("round",rounds,"new red/blue cuts",added,flush=True)
        print("Checkpoint; no decision yet. New rounds:",rounds,
              "new red/blue cuts:",added,"solver stats:",s.accum_stats(),flush=True)

if __name__=="__main__":
    search()
'''
(root/"experiment.py").write_text(src)
import runpy
runpy.run_path(str(root/"experiment.py"), run_name="__main__")
```
