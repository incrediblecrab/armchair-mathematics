```python
from pathlib import Path
import runpy

root = Path("/tmp/lis-slot-buncm1sn")
script = root / "scan.py"
script.write_text(r'''
import ctypes as ct
from ctypes.util import find_library
from functools import lru_cache
from math import factorial
from pathlib import Path
import json, time

root = Path(__file__).parent
P = json.loads((root / "rows.json").read_text())
B = []
for r in range(257):
    acc, row = 0, []
    for i, p in enumerate(P[r]):
        acc += (r+1)*p - P[r+1][i]
        row.append(acc)
    assert row[-1] == P[r+1][-1] and min(row) >= 0
    B.append(row)

gmp = ct.CDLL(find_library("gmp"))
class Z(ct.Structure):
    _fields_ = [("alloc", ct.c_int), ("size", ct.c_int), ("limbs", ct.c_void_p)]
    def __init__(self):
        super().__init__()
        init(ct.byref(self))
    def __del__(self):
        clear(ct.byref(self))

Zp = ct.POINTER(Z)
def bind(name, *args):
    fn = getattr(gmp, "__gmpz_"+name)
    fn.argtypes, fn.restype = args, None
    return fn
init, clear = bind("init", Zp), bind("clear", Zp)
imp = bind("import", Zp, ct.c_size_t, ct.c_int, ct.c_size_t, ct.c_int, ct.c_size_t, ct.c_void_p)
exp = bind("export", ct.c_void_p, ct.c_void_p, ct.c_int, ct.c_size_t, ct.c_int, ct.c_size_t, Zp)
mul = bind("mul", Zp, Zp, Zp)

@lru_cache(None)
def packed(r,w):
    out = []
    for row in (P[r],B[r]):
        raw = b"".join(x.to_bytes(w,"little") for x in row)
        z = Z()
        imp(ct.byref(z),len(raw),-1,1,0,0,raw)
        out.append(z)
    return out

scratch = Z()
def product(a,b,size):
    mul(ct.byref(scratch),ct.byref(a),ct.byref(b))
    raw = bytearray(size)
    exp(ct.addressof(ct.c_char.from_buffer(raw)),None,-1,1,0,0,ct.byref(scratch))
    return memoryview(raw)

def conv(a,b,d):
    return sum(a[i]*b[d-i] for i in range(max(0,d-len(b)+1),min(d+1,len(a))))

fac = [factorial(i) for i in range(258)]
def scan(n0,n1):
    start = time.monotonic()
    stats = []
    for n in range(n0,n1+1):
        if n == n0 or n%16 == 1: packed.cache_clear()
        t = dict(n=n, degrees=0, cneg=0, czero=0, hneg=0, hzero=0,
                 badpairs=0, failures=0, touched=0, touchedzero=0, touchedneg=0,
                 dneg=0, dzero=0, bydegree={}, bygap={}, first=None,
                 maxdegree=None, maxgap=None, least_touched=None, direct_negative=None)
        for s in range(n):
            gap = n-s
            # Every product digit is <= the product of the two row sums,
            # hence strictly below 256**w. No carries between degrees.
            ncap, scap = (n+15)//16*16, (s+15)//16*16
            w = ((fac[ncap]*fac[scap]*(ncap+1)).bit_length()+7)//8
            p,b = packed(s,w)
            q,e = packed(n,w)
            L = s+n+1
            X,Y,V = (product(a,f,L*w) for a,f in ((p,e),(b,q),(p,q)))
            bad = []
            prevc = 0
            Ds = []
            for d in range(L):
                sl = slice(d*w,(d+1)*w)
                c = int.from_bytes(X[sl],"little") - int.from_bytes(Y[sl],"little")
                h = gap*int.from_bytes(V[sl],"little") - c
                Ds.append(h+prevc)
                prevc = c
                t["cneg"] += c<0
                t["hneg"] += h<0
                t["czero"] += c==0
                t["hzero"] += h==0
                if c<0 or h<0:
                    bad.append((d,c,h))
            Ds.append(prevc)
            t["degrees"] += L
            t["dneg"] += sum(z<0 for z in Ds)
            t["dzero"] += Ds.count(0)
            if bad: t["badpairs"] += 1
            for d,c,h in bad:
                D,E = Ds[d:d+2]
                ex = (s,n,d,c,h,D,E)
                if t["first"] is None: t["first"] = ex
                if t["maxdegree"] is None or d>t["maxdegree"][2]: t["maxdegree"] = ex
                if t["maxgap"] is None or gap>n-t["maxgap"][0]: t["maxgap"] = ex
                if t["least_touched"] is None or min(D,E)<min(t["least_touched"][5:]): t["least_touched"] = ex
                t["failures"] += 1
                t["touched"] += 2
                t["touchedzero"] += (D==0)+(E==0)
                t["touchedneg"] += (D<0)+(E<0)
                t["bydegree"][d] = t["bydegree"].get(d,0)+1
                t["bygap"][gap] = t["bygap"].get(gap,0)+1
            if min(Ds)<0:
                d = next(i for i,z in enumerate(Ds) if z<0)
                actual = conv(P[s],P[n+1],d)-conv(P[s+1],P[n],d)
                assert actual == Ds[d]
                t["direct_negative"] = (s+1,n,d,actual)
        for ex in (t["first"],t["maxdegree"],t["maxgap"],t["least_touched"]):
            if ex is not None:
                s,_,d,c,h,D,E = ex
                assert c == conv(P[s],B[n],d)-conv(B[s],P[n],d)
                assert h == (n-s)*conv(P[s],P[n],d)-c
                assert [D,E] == [conv(P[s],P[n+1],i)-conv(P[s+1],P[n],i) for i in (d,d+1)]
        stats.append(t)
    (root/f"scan-{n0}-{n1}.json").write_text(json.dumps(stats))
    print("range",n0,n1,"seconds",round(time.monotonic()-start,2))
    print({k:sum(t[k] for t in stats) for k in ("degrees","cneg","hneg","czero","hzero","badpairs","dneg","touchedneg","touchedzero")})
    print("last n: failures by degree",stats[-1]["bydegree"],"by gap",stats[-1]["bygap"])
    return stats
''')
mod = runpy.run_path(str(script))
out = mod["scan"](1,128)
assert sum(t["cneg"] for t in out[:40]) == 197
assert sum(t["hneg"] for t in out[:40]) == 0
```
