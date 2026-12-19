```python
from pathlib import Path
from itertools import product, combinations
from collections import Counter
from time import monotonic
from threading import Timer
import json, hashlib, gzip
from pysat.formula import CNF
from pysat.solvers import Solver

W = Path("/tmp/mc7-ap5-84z9hrz3")

# Enumerate only necessary local structures, not colourings. At a tight
# root the clockwise rank word is ballot: a prefix with more (r+1)'s
# than r's, together with the remaining r's, would force a blue K5.
# Split the word into head H and tail T at the linear-order cut.
# Enumerate in linear order T,H so the AP5 test is incremental.
def enumerate_words():
    started = monotonic()
    stats = Counter()
    profile_stats = Counter()
    buf = bytearray()
    dest = W / "tight-words.gz"
    with gzip.open(dest, "wb", compresslevel=1) as out:
        for h in product(range(5), repeat=5):
            if any(x < y for x,y in zip(h,h[1:])):
                continue
            p = sum(h)
            w = bytearray(20)
            def step(i, c, masks, crossed, bad, nedges, inv):
                if i == 20-p and not crossed:
                    # For a later H vertex of rank r, previously listed T
                    # vertices of rank <= r force blue (clockwise H precedes T).
                    cross = tuple(sum(masks[:r+1]) for r in range(5))
                    step(i, (0,)*5, (0,)*5, cross, bad, nedges, inv)
                    return
                if i == 20:
                    stats[p] += 1
                    profile_stats[p, inv] += 1
                    buf.append(p)
                    buf.extend(w)
                    if len(buf) > 1024*1024:
                        out.write(buf)
                        buf.clear()
                    return
                for r in range(5):
                    if c[r] >= (h[r] if crossed else 4) or (r and c[r] == c[r-1]):
                        continue
                    col = sum(masks[r:]) | (crossed[r] if crossed else 0)
                    # A previously seen bd with a larger left neighbour c
                    # of d and a new be with a smaller left neighbour a of e
                    # give exactly a,e,b,d,c.
                    if bad & (col & (col-1)):
                        continue
                    newbad = bad | (col ^ (1 << (col.bit_length()-1)) if col else 0)
                    cc, mm = list(c), list(masks)
                    cc[r] += 1
                    mm[r] |= 1 << i
                    w[i] = r
                    step(i+1, tuple(cc), tuple(mm), crossed, newbad,
                         nedges+col.bit_count(), inv+col.bit_count()-masks[r].bit_count()
                         - ((crossed[r] ^ (crossed[r-1] if r else 0)).bit_count()
                            if crossed else 0))
            step(0, h, (0,)*5, (), 0, 0, 0)
        out.write(buf)
    print("tight words passing forced-blue AP5 test, by clockwise head length:",
          [stats[p] for p in range(21)], flush=True)
    print("min/max number of forced inter-class blue edges by head length:",
          [(min(q for (s,q) in profile_stats if s==p),
            max(q for (s,q) in profile_stats if s==p)) for p in range(21)],
          "seconds", round(monotonic()-started,2), flush=True)

if W.is_dir():
    enumerate_words()
    F = CNF(from_file=str(W/"compact.cnf"))
    B = json.loads((W/"branches.json").read_text())
    hint = json.loads((W/"phases.json").read_text())
    base = F.clauses + [[x] for x in B["65"]]
    with Solver(name="g4", bootstrap_with=base, with_proof=True) as S:
        S.set_phases(hint)
        timer = Timer(80, S.interrupt)
        timer.start()
        try:
            ans = S.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print("compact m65 status", ans, "stats", S.accum_stats(), flush=True)
        proof = S.get_proof() if ans is False else []
    if proof:
        text = ("\n".join(proof)+"\n").encode()
        with gzip.open(W/"65.drat.gz","wb") as out:
            out.write(text)
        print("m65 raw proof lines", len(proof), "SHA256",
              hashlib.sha256(text).hexdigest(), flush=True)
        with Solver(name="m22", bootstrap_with=base) as C:
            added = 0
            for line in proof:
                if line.startswith("d"):
                    continue
                q = list(map(int,line.split()))
                assert q.pop() == 0
                consistent, _ = C.propagate(assumptions=[-x for x in q])
                if consistent:
                    print("not verified by RUP at addition",added+1, q[:12],flush=True)
                    break
                C.add_clause(q)
                added += 1
                if not q:
                    print("m65 RUP checked to empty clause, additions",added,flush=True)
                    break
else:
    print("prior workspace not persistent")
```
