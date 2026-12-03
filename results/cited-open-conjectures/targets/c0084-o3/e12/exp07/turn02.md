```python
import contextlib, ctypes.util, hashlib, importlib.util, io, itertools, json, pathlib, shutil, time
from collections import Counter
import numpy as np

path = pathlib.Path("/tmp/lookup-b3-om5qxj13/automaton.py")
assert hashlib.sha256(path.read_bytes()).hexdigest() == "2477ec4a39e91ab0af0edb7f7885b061dc73472c0a01ed9bd59e1756f5ca7134"
spec = importlib.util.spec_from_file_location("b3",path)
b = importlib.util.module_from_spec(spec)
spec.loader.exec_module(b)
print("Presburger backends:", {s:(bool(importlib.util.find_spec(s)),ctypes.util.find_library(s),shutil.which(s)) for s in ("islpy","isl","z3","cvc5")},flush=True)

# Test whether the weighted subword automaton for successive translation
# blocks stabilizes to a six-transition recurrence. Right concatenation
# would then propagate a single exact equality to all higher powers.
unit = [tuple(s*int(i==j) for i in range(3)) for j in range(3) for s in (-1,1)]
V = [tuple(2*x for x in d) for d in unit]
for v in V:
    u = b.word(v,b.E)
    prev = b.ideal(u)
    checks = []
    for n in range(2,5):
        curr = b.ideal(u*n)
        padded = [0]*48
        for t in V:
            k = int(b.dot(t,b.stride))
            padded = [a|(r<<k if k>=0 else r>>-k) for a,r in zip(padded,prev)]
        checks.append((n,sum((a^r).bit_count() for a,r in zip(padded,curr))))
        prev = curr
    print("translation block",v,"(power, symmetric difference from orbit padding)",checks)

# Find actual old tops by the strong exchange condition, not by guessing
# that all coatoms preserve the parent's translation double coset.
old = set()
for a in range(11):
    for c1 in range(a+1):
        for c2 in range(c1+1):
            if (a+c1+c2)%2: continue
            w = b.dominant_word((a,c1,c2),b.H0)
            old.add(b.product(w))
            for j in range(len(w)):
                p,h = b.product(w[:j]+w[j+1:])
                if b.length[b.ix[h],b.pi[p]]==len(w)-1:
                    old.add((p,h))
print("old parents and coatoms:",len(old),flush=True)

certpath = path.with_name("axial8.jsonl")
stats = {key:Counter() for key in ("fresh","old")}
records = []
start = time.monotonic()
with certpath.open("w") as save:
    for d,h in itertools.product(unit,b.F):
        p = tuple(8*x for x in d)
        w = b.word(p,h)
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            model = b.test(w)
        line = buf.getvalue().strip()
        rec = json.loads(line.split(" ",1)[1])
        rec["old"] = (p,h) in old
        save.write(json.dumps(rec,separators=(",",":"))+"\n")
        records.append(rec)
        if model:
            print(line,flush=True)
            break
        s = stats["old" if rec["old"] else "fresh"]
        for k in ("size","positive","undetected"): s[k] += rec[k]
        s["tops"] += 1
        for rise,count in rec["rise"].items(): s["rise"+rise] += count
        if time.monotonic()-start>190:
            print("time budget reached after",len(records),"tops",flush=True)
            break
print("certificates",certpath,hashlib.sha256(certpath.read_bytes()).hexdigest())
print("axial shell", {k:dict(v) for k,v in stats.items()},flush=True)

if not model:
    fresh = [r for r in records if not r["old"]]
    hard = sorted(fresh,key=lambda r:(sum(n for k,n in r["rise"].items() if int(k)>1),
                                      sum(r["rise"].values())),reverse=True)
    for r in hard[:4]:
        print("top with most non-cover detectors:",{k:r[k] for k in ("top","L","size","rise")})
    p,h = map(tuple,hard[0]["top"])
    d = tuple(x//8 for x in p)
    normals = np.array([s for s in itertools.product((-1,0,1),repeat=3) if any(s)],dtype=np.int16)
    values = b.P@normals.T
    supports = []
    for n in range(1,6):
        w = b.word(tuple(2*n*x for x in d),h)
        m = np.stack([b.unpack(r) for r in b.ideal(w)])
        assert np.all(m.any(axis=1)), "some finite orientations missing at this power"
        H = np.stack([values[row].max(axis=0) for row in m])
        holes = sum(int(np.sum(np.all(values<=hi,axis=1)&~row)) for hi,row in zip(H,m))
        print("candidate unbounded ray",d,h,"power",n,"length",len(w),
              "26-normal hull excess",holes,
              "non-unit support increments",None if not supports else int(np.sum(H-supports[-1]!=2)))
        supports.append(H)
```
