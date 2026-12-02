```python
from itertools import combinations as C
from math import comb
from time import monotonic
from multiprocessing import get_context
from pysat.solvers import Solver

ctx = get_context("fork")
n = 25
edges = list(C(range(n), 2))
ksets = [tuple(C(s, 2)) for s in C(range(n), 5)]
paths = [((a,f),(b,f),(b,e),(c,e),(c,d)) for a,b,c,d,e,f in C(range(n),6)]

for m,mask in [(12,0x55295ebbc1a0570),
               (19,0xaf575f7bfbbf3abff9abfff73ff852ff56fe9bafa0)]:
    red = {e for t,e in enumerate(C(range(m),2)) if mask>>t&1}
    blue = set(C(range(m),2))-red
    print("Known model",m,"blue bandwidth",max(j-i for i,j in blue),
          "blue forward-neighbor rows (vertices 1-based):",
          [[j+1 for j in range(i+1,m) if (i,j) in blue] for i in range(m)],flush=True)

def certificate(red):
    rc = sum(all(e in red for e in s) for s in ksets)
    bp = sum(all(e not in red for e in p) for p in paths)
    mask = sum(1<<t for t,e in enumerate(edges) if e in red)
    print("CERT25 red-mask lex pairs low bit first",hex(mask),
          "red edges",len(red),"red K5",rc,"/",comb(n,5),
          "blue AP6",bp,"/",comb(n,6),flush=True)
    assert rc == bp == 0

def trial(b,p,margin,solver,budget):
    # All more distant edges are red. In the interior, edges of equal
    # displacement may share variables under translation by p.
    names = {}
    ids = {}
    for i,j in edges:
        if j-i <= b:
            tag = (i%p,j-i) if margin <= i and j < n-margin else (p+i,j-i)
            ids[i,j] = names.setdefault(tag,len(names)+1)
    neg = set()
    for es in ksets:
        neg.add(tuple(sorted({ids[e] for e in es if e in ids})))
    # Short projected clique clauses often subsume many later clauses.
    short = {a for a in neg if len(a)<=2}
    single = {a[0] for a in short if len(a)==1}
    neg = [a for a in neg if len(a)<=2 or
           (not any(x in single for x in a) and not any(q in short for q in C(a,2)))]
    pos = {tuple(sorted({ids[e] for e in es})) for es in paths if es[0] in ids}
    with Solver(name=solver,bootstrap_with=([-x for x in c] for c in sorted(neg,key=lambda x:(len(x),x)))) as s:
        for c in sorted(pos):
            s.add_clause(c)
        s.set_phases([z if d>=5 else -z for (i,d),z in names.items()])
        s.conf_budget(budget)
        t = monotonic()
        result = s.solve_limited()
        print((b,p,margin,solver),len(names),len(neg),len(pos),
              {True:"SAT",False:"restricted UNSAT",None:"budget"}[result],
              s.accum_stats()["conflicts"],round(monotonic()-t,2),flush=True)
        if result is True:
            positive = set(s.get_model())
            certificate({e for e in edges if e not in ids or ids[e] in positive})
            return True
    return False

def run(args,flag):
    if trial(*args):
        flag.value = 1

start = monotonic()
jobs = [(b,25,0,"cadical195",180000,13) for b in (6,7,8,9,10,12)]
jobs += [(b,p,0,"g4",45000,4) for b in (8,10,13) for p in (6,7,5,8,11,12,13)]
jobs += [(b,p,margin,"cadical195",85000,6) for b,p,margin in
         [(8,6,2),(9,6,3),(10,6,4),(12,6,4),(9,7,2),(11,7,3),
          (9,5,2),(11,5,3),(10,12,2),(13,12,2),(12,8,3),(15,13,1)]]
jobs += [(b,25,0,"g4",400000,24) for b in (8,9,10,11,14,16)]
for *args,secs in jobs:
    remaining = 282-(monotonic()-start)
    if remaining < 1:
        break
    flag = ctx.Value("i",0)
    proc = ctx.Process(target=run,args=(args,flag))
    proc.start()
    proc.join(min(secs,remaining))
    if proc.is_alive():
        proc.terminate()
        proc.join()
        print(tuple(args[:4]),"time limit",flush=True)
    elif proc.exitcode != 0:
        print("worker exit",proc.exitcode,flush=True)
    if flag.value:
        break
```
