```python
from itertools import combinations
from pathlib import Path
import tempfile, time, threading, hashlib
from pysat.solvers import Glucose4, Minisat22

work = Path(tempfile.mkdtemp(prefix="mc4ap8_"))
lib = r'''
from itertools import combinations

class Instance:
    def __init__(self, m):
        self.nv = 1
        self.C = [[1]]
        self.V = range(25)
        self.pairs = list(combinations(self.V, 2))
        self.R = {}
        for a,b in self.pairs:
            self.R[a,b] = self.R[b,a] = self.new()
        self.O = {(a,b): self.new() for a in self.V for b in self.V if a != b}
        r, o = self.R, self.O

        # A detour on each side of ANY chord is exactly a red MC4.
        det = {p: self.new() for p in o}
        for a,b in self.pairs:
            self.add(-det[a,b], -det[b,a])
            self.add(-r[a,b], o[a,b], o[b,a])
            self.add(-o[a,b], -o[b,a])
            for u,v in ((a,b),(b,a)):
                self.add(-o[u,v], r[u,v])
                self.add(-o[u,v], -det[u,v])
                for s in range(1,(v-u)%25):
                    w = (u+s)%25
                    self.add(-r[u,w], -r[w,v], det[u,v])
        for a,b,c,d in combinations(self.V,4):
            self.add(-r[a,b], -r[b,c], -r[c,d], -r[a,d])

        # Prefix of incoming plus suffix of outgoing is a blue clique.
        # Its unconditional cap of seven implies the requested ballot
        # condition whenever the outgoing class is saturated.
        deficits = [[], []]
        for v in self.V:
            line = [(v+i)%25 for i in range(1,25)]
            pin = self.scan([o[w,v] for w in line], 7)
            sout = self.scan([o[v,w] for w in reversed(line)], 7)[::-1]
            for i in range(25):
                for h in range(1,8):
                    self.add(-pin[i][h], -sout[i][8-h])
            deficits[0].extend(-x for x in pin[-1][1:])
            deficits[1].extend(-x for x in sout[0][1:])
        # Each orientation separately has total deficit 175 - e_red.
        for ds in deficits:
            self.exact(ds, m-125)

        # Exact alternating peeling. An edge survives iff it was present
        # and a preceding edge in the scanned line was present.
        p = {(a,b):-r[a,b] for a,b in self.pairs}
        misses = []
        for t in range(6):
            q = {}
            rows = t%2 == 1
            for v in self.V:
                line = ([(v,b) for b in reversed(self.V) if (v,b) in p]
                        if rows else [(a,v) for a in self.V if (a,v) in p])
                if not line:
                    continue
                seen = -1
                for e in line:
                    if seen != -1:
                        q[e] = self.both(p[e], seen)
                    seen = self.either(seen, p[e])
                misses.append(-seen)
            p = q
        for survivor in p.values():
            self.add(-survivor)
        assert len(misses) == 129
        # Every blue edge is peeled exactly once, in one occupied slot.
        self.exact(misses, 129-m)

    def new(self):
        self.nv += 1
        return self.nv

    def add(self,*xs):
        if 1 in xs:
            return
        self.C.append([x for x in xs if x != -1])

    def both(self,a,b):
        if -1 in (a,b): return -1
        if a == 1: return b
        if b == 1: return a
        z = self.new()
        self.add(-z,a); self.add(-z,b); self.add(z,-a,-b)
        return z

    def either(self,a,b):
        return -self.both(-a,-b)

    def step(self,prev,x,k):
        # z[h] <=> prev[h] or (x and prev[h-1]); prohibit overflow.
        self.add(-prev[k], -x)
        cur = [1]
        for h in range(1,k+1):
            a,b = prev[h],prev[h-1]
            if a == -1 or b == 1:
                z = self.either(a,self.both(b,x))
            else:
                z = self.new()
                self.add(-a,z); self.add(-b,-x,z)
                self.add(-z,a,b); self.add(-z,a,x)
            cur.append(z)
        return cur

    def scan(self,lits,k):
        levels = [[1]+[-1]*k]
        for x in lits:
            levels.append(self.step(levels[-1],x,k))
        return levels

    def exact(self,lits,k):
        if k == 0:
            for x in lits: self.add(-x)
        else:
            self.add(self.scan(lits,k)[-1][k])

def recount(n,bits):
    pairs = list(combinations(range(n),2))
    assert len(bits) == len(pairs) and set(bits) <= {'0','1'}
    red = {p for p,x in zip(pairs,bits) if x=='1'}
    c4 = sum((a,b) in red and (b,c) in red and (c,d) in red and (a,d) in red
             for a,b,c,d in combinations(range(n),4))
    ap8 = sum((a,h) not in red and (b,h) not in red and (b,g) not in red
              and (c,g) not in red and (c,f) not in red and (d,f) not in red
              and (d,e) not in red for a,b,c,d,e,f,g,h in combinations(range(n),8))
    return len(pairs)-len(red), c4, ap8
'''
(work/"encoding.py").write_text(lib)
exec(lib)
print("workspace", work, flush=True)

hx = "009ffe0dff487ffa402ffcfff489bffffe9007f1afe01fb5fe5fc0b02c3d167cb0000"
bits24 = "".join(f"{int(c,16):04b}" for c in hx)
print("N=24 (blue, MC4, AP8)", recount(24,bits24), flush=True)

for m in range(125,130):
    f = Instance(m)
    with Glucose4(bootstrap_with=f.C, with_proof=True) as s:
        timer = threading.Timer(32, s.interrupt)
        timer.start()
        start = time.monotonic()
        try:
            ans = s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print("blue",m,"vars",f.nv,"clauses",len(f.C),"result",ans,
              "conflicts",s.accum_stats()["conflicts"],
              "sec",round(time.monotonic()-start,2),flush=True)
        if ans is True:
            pos = set(s.get_model())
            bits = "".join("1" if f.R[e] in pos else "0" for e in f.pairs)
            counts = recount(25,bits)
            print("lex red bits",bits,"independent (blue, MC4, AP8)",counts,flush=True)
            assert counts == (m,0,0)
            break
        if ans is False:
            proof = s.get_proof() or []
            data = ("\n".join(proof)+"\n").encode()
            (work/f"{m}.drup").write_bytes(data)
            # Ignore deletions: each accepted addition must follow by unit
            # propagation from the original clauses and earlier checked additions.
            checked = 0
            with Minisat22(bootstrap_with=f.C) as verifier:
                for line in proof + ["0"]:
                    if line.startswith("d "):
                        continue
                    words = list(map(int,line.split()))
                    assert words and words[-1] == 0
                    clause = words[:-1]
                    ok,_ = verifier.propagate(assumptions=[-x for x in clause])
                    if ok:
                        print("RUP check FAILED at",checked+1,flush=True)
                        break
                    checked += 1
                    if not clause:
                        print("RUP VERIFIED",m,"additions",checked,
                              "sha256",hashlib.sha256(data).hexdigest(),flush=True)
                        break
                    verifier.add_clause(clause)
```
