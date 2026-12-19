```python
from pathlib import Path
from importlib.util import find_spec
from ctypes.util import find_library
from collections import Counter, defaultdict
from math import gcd, lcm
import random, shutil, glob, os
import numpy as np

for pkg in ("igraph", "pynauty", "libgap", "sage"):
    print(pkg, bool(find_spec(pkg)))
for exe in ("dreadnaut", "bliss", "sage", "gap", "magma"):
    print(exe, shutil.which(exe))
for lib in ("gap", "nauty", "bliss", "igraph"):
    print("library", lib, find_library(lib))
for pattern in ("/usr/share/gap*/**/ctospora.tbl*", "/usr/local/share/gap*/**/ctospora.tbl*",
                "/opt/sagemath*/**/ctospora.tbl*", "/usr/share/gap*/**/ctomathi.tbl*",
                "/usr/local/share/gap*/**/ctomathi.tbl*"):
    for path in glob.glob(pattern, recursive=True):
        print("CTblLib table", path)

# Smaller faithful auxiliary actions allow us to compute ambient class sizes
# without iterating over a group or assuming that equal-order classes fuse.
file = Path("sporadic_frame_generators.npz")
if not file.is_file():
    print("Prior generator file not retained between runs.")
else:
    data = np.load(file)
    I = np.eye(24, dtype=np.int64)
    one = np.ones(24, dtype=np.int64)
    u, w = one-4*I[23], one+4*I[23]
    def canonical(v):
        return tuple(v if v[np.flatnonzero(v)[0]] > 0 else -v)
    def lines(gens, v):
        pts = [canonical(v)]
        idx = {pts[0]: 0}
        for p in pts:
            for g in gens:
                q = g @ p
                assert not np.any(q % 8)
                q = canonical(q//8)
                if q not in idx:
                    idx[q] = len(pts)
                    pts.append(q)
        return pts, idx
    co3pts = lines(data['Co3'], 8*(I[0]+I[23])-w)
    co2pts = lines(data['Co2'], 8*(I[0]-I[23])-u)
    assert len(co3pts[0]) == 276 and len(co2pts[0]) == 2300
    def induced(g, points):
        pts, idx = points
        images = np.array(pts) @ g.T
        assert not np.any(images % 8)
        return np.array([idx[canonical(q)] for q in images//8], dtype=np.uint16)
    def constituents(perms):
        n = len(perms[0])
        rem = set(range(n))
        ans = []
        while rem:
            seed = min(rem); rem.remove(seed); orb = [seed]
            for t in orb:
                for p in perms:
                    s = int(p[t])
                    if s in rem:
                        rem.remove(s); orb.append(s)
            ans.append(sorted(orb))
        return sorted(ans, key=len)
    def shape(p):
        seen = bytearray(len(p)); cs = []
        for i in range(len(p)):
            if seen[i]: continue
            j=i; c=0
            while not seen[j]:
                seen[j]=1; c+=1; j=p[j]
            cs.append(c)
        return tuple(sorted(Counter(cs).items()))
    def divisors(m):
        return [j for j in range(1, m+1) if m%j == 0]
    def power(x, e, op, unit):
        y = unit
        while e:
            if e&1: y = op(y,x)
            e >>= 1
            if e: x = op(x,x)
        return y
    def pmul(x,y): return x[y]
    def mmul(x,y): return (x@y)//8
    rng = random.Random(890325)
    group_orders = {"HS":44352000,"McL":898128000,"Co3":495766656000,
                    "Co2":42305421312000}
    for name,N in group_orders.items():
        small = name in ("HS","McL")
        points = co2pts if name=="Co2" else co3pts
        mats = data[name]
        hmat = data["gen22"] if small else data["Co3"][:2]
        perms = [induced(g,points) for g in mats]
        orbs = constituents(perms)
        part = next(o for o in orbs if len(o)>1)
        n = len(part)
        relab = np.full(len(points[0]), 65535, dtype=np.uint16)
        relab[part] = np.arange(n)
        def restrict(p):
            ans = relab[p[part]]
            assert np.max(ans)<n
            return ans
        perms = [restrict(p) for p in perms]
        hp = [restrict(induced(g,points)) for g in hmat]
        e = np.arange(n,dtype=np.uint16)
        unit = 8*I
        # A rational-class invariant: permutation cycle shape and all the
        # 24-dimensional traces at divisor powers. Retain the actual element
        # so equal signatures need never be assumed to prove conjugacy.
        signatures = {}
        reps = []
        sigH = set()
        for inH,gens,ms,steps in [(True,hp,hmat,1800),(False,perms,mats,8000)]:
            p,m=e,unit
            for j in range(steps):
                k=rng.randrange(len(gens)); p,m=gens[k][p],mmul(ms[k],m)
                if j%5: continue
                sh=shape(p.tolist())
                ord0=lcm(*(c for c,mult in sh))
                ds=divisors(ord0)
                mp={d:power(m,d,mmul,unit) for d in ds}
                tr={d:int(mp[d].trace())//8 for d in ds}
                for d in ds:
                    newsh=Counter()
                    for c,mult in sh:
                        g=gcd(c,d)
                        newsh[c//g]+=g*mult
                    o=ord0//d
                    sig=(o, tuple(sorted(newsh.items())), tuple(tr[d*b] for b in divisors(o)))
                    if inH: sigH.add(sig)
                    if sig not in signatures:
                        signatures[sig]=len(reps)
                        reps.append(power(p,d,pmul,e))
        sigs=sorted(signatures)
        print(name,"auxiliary orbit lengths",[len(o) for o in orbs],
              "distinct signatures by order",sorted(Counter(s[0] for s in sigs).items()),
              "H-signatures",len(sigH),flush=True)
        # Plain little-endian arrays for a subsequent exact centralizer search.
        path=Path(f"sporadic_{name}.bin")
        with path.open("wb") as f:
            np.array([n,len(perms),len(sigs)],dtype="<u4").tofile(f)
            np.array(perms,dtype="<u2").tofile(f)
            for s in sigs:
                np.array([s[0],s in sigH],dtype="<u4").tofile(f)
                np.array(reps[signatures[s]],dtype="<u2").tofile(f)
        print("saved",path,path.stat().st_size,"bytes",flush=True)
```
