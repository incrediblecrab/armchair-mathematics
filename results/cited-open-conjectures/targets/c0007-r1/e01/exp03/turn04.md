```python
from itertools import combinations as C
from math import comb
from random import Random
from time import monotonic
import numpy as np
from pysat.solvers import Solver

rng = Random(42225)
n = 25
edges = list(C(range(n), 2))
idx = {e:i+1 for i,e in enumerate(edges)}
K = np.array([[idx[e] for e in C(s,2)] for s in C(range(n),5)], dtype=np.int16)
P = np.array([[idx[a,f],idx[b,f],idx[b,e],idx[c,e],idx[c,d]]
              for a,b,c,d,e,f in C(range(n),6)], dtype=np.int16)
seedmask = 0x55295ebbc1a0570
se = list(C(range(12),2))
si = {e:i+1 for i,e in enumerate(se)}
seed0 = frozenset(e for i,e in enumerate(se) if seedmask >> i & 1)
seeds = [seed0]
scnf = [[-si[e] for e in C(t,2)] for t in C(range(12),3)]
scnf += [[si[a,f],si[b,f],si[b,e],si[c,e],si[c,d]]
         for a,b,c,d,e,f in C(range(12),6)]
with Solver(name="g4", bootstrap_with=scnf) as sg:
    for _ in range(90):
        sg.conf_budget(18000)
        if sg.solve_limited() is not True:
            break
        model = sg.get_model()
        red = frozenset(e for e,v in si.items() if model[v-1]>0)
        if red not in seeds:
            seeds.append(red)
        sg.add_clause([-v for v in rng.sample(model,24)])
        sg.set_phases([v if rng.random()<0.65 else -v for v in model])
print("Available exact 12-vertex seeds:",len(seeds),flush=True)

def certificate(red):
    rc = sum(all(e in red for e in C(s,2)) for s in C(range(25),5))
    bp = sum(not any(e in red for e in ((a,f),(b,f),(b,e),(c,e),(c,d)))
             for a,b,c,d,e,f in C(range(25),6))
    mask = sum(1<<t for t,e in enumerate(edges) if e in red)
    print("CERT25 red-mask (lex pairs low bit first)",hex(mask),
          "red edges",len(red),"red K5",rc,"/",comb(25,5),
          "blue AP6",bp,"/",comb(25,6),flush=True)
    assert rc == bp == 0

def positions(na,nb,mode,trial):
    nc = n-na-nb
    if mode == "one":
        p = trial % 25
        return [v for v in range(n) if v!=p][:na], [v for v in range(n) if v!=p][na:]
    if mode == "seam":
        word = [0]*na+[2]*nc+[1]*nb
        for _ in range(rng.randrange(0,20)):
            i = rng.randrange(max(0,na-5), min(24,na+nc+5))
            word[i],word[i+1] = word[i+1],word[i]
    else:
        word = [0]*na+[1]*nb
        swaps = rng.randrange(8) if mode=="loose" else rng.randrange(5,32)
        for _ in range(swaps):
            I = [i for i in range(len(word)-1) if word[i]!=word[i+1]]
            i = rng.choice(I)
            word[i],word[i+1] = word[i+1],word[i]
        for _ in range(nc):
            word.insert(rng.randrange(len(word)+1),2)
    return [i for i,x in enumerate(word) if x==0],[i for i,x in enumerate(word) if x==1]

def attempt(na,nb,mode,trial,drop,budget):
    A,B = positions(na,nb,mode,trial)
    fixed = np.zeros(301,dtype=np.int8)  # 1 red; -1 blue; 0 unassigned.
    hint = np.ones(301,dtype=np.int8)
    for side,verts in enumerate((A,B)):
        seed = seed0 if trial<25 and mode=="one" else rng.choice(seeds)
        inds = sorted(rng.sample(range(12),len(verts)))
        for i,j in C(range(len(verts)),2):
            z = idx[verts[i],verts[j]]
            hint[z] = 1 if (inds[i],inds[j]) in seed else -1
            if rng.random() >= drop:
                fixed[z] = hint[z]
    for v in set(range(25))-set(A)-set(B):
        for w in range(25):
            if w!=v:
                hint[idx[min(v,w),max(v,w)]] = 1 if abs(v-w)>4 else -1

    # Substitute fixed colours in the *original* clauses. An UNSAT here
    # concerns only this induced-subgraph restriction; SAT is unrestricted evidence.
    cnf = []
    for arr,sign in ((K,-1),(P,1)):
        sub = arr[~np.any(fixed[arr]==sign,axis=1)]
        keep = fixed[sub]==0
        widths = keep.sum(axis=1)
        if np.any(widths==0):
            return False,0
        for w in range(1,arr.shape[1]+1):
            sel = widths==w
            if sel.any():
                rows = (sign*sub[sel][keep[sel]].reshape(-1,w)).tolist()
                cnf.extend(rows)
    with Solver(name="m22" if trial%4 else "g4",bootstrap_with=cnf) as s:
        s.set_phases([i*int(hint[i]) for i in range(1,301) if fixed[i]==0])
        s.conf_budget(budget)
        result = s.solve_limited()
        if result is True:
            pos = set(s.get_model())
            certificate({e for e,z in idx.items() if fixed[z]==1 or (fixed[z]==0 and z in pos)})
        return result,s.accum_stats()["conflicts"]

start = monotonic()
for stage,(na,nb,mode,drop,budget,quota,seconds) in enumerate([
    (12,12,"one",0,20000,75,30),
    (12,12,"mixed",0,16000,220,30),
    (12,11,"loose",0,22000,180,35),
    (11,11,"seam",0,30000,120,40),
    (12,12,"one",.15,32000,110,38),
    (10,10,"loose",0,65000,65,41),
    (11,10,"mixed",.12,80000,65,35),
    (9,10,"seam",.08,150000,40,36),
]):
    t = monotonic()
    stats = {False:0,None:0,True:0}
    conflicts = 0
    for j in range(quota):
        if monotonic()-t>seconds or monotonic()-start>282:
            break
        result,c = attempt(na,nb,mode,j,drop,budget)
        conflicts += c
        stats[result] += 1
        if result is True:
            break
    print("seed repair",stage,(na,nb,mode,drop),"restricted UNSAT",stats[False],
          "budget",stats[None],"SAT",stats[True],"conflicts",conflicts,
          "seconds",round(monotonic()-t,1),flush=True)
    if stats[True] or monotonic()-start>282:
        break
```
