```python
from pathlib import Path
import json, time
from collections import Counter
import numpy as np

work = Path("/tmp/hive8_margin1_ak_gm0qf")
helper = r'''
import ctypes as C
from ctypes.util import find_library
from pathlib import Path
import json
import numpy as np

work = Path(__file__).resolve().parent
lib = C.CDLL(find_library("isl"))
libc = C.CDLL(None)
P, S, U, I = C.c_void_p, C.c_char_p, C.c_ulong, C.c_int
libc.free.argtypes = [P]
libc.free.restype = None

def bind(name, result, *args):
    f = getattr(lib,"isl_"+name)
    f.argtypes, f.restype = args,result
    return f

ctx = bind("ctx_alloc",P)()
bind("options_set_on_error",I,P,I)(ctx,1)
reset = bind("ctx_reset_operations",None,P)
reseterr = bind("ctx_reset_error",None,P)
limit = bind("ctx_set_max_operations",None,P,U)
errmsg = bind("ctx_last_error_msg",S,P)
def budget(ops):
    reseterr(ctx)
    reset(ctx)
    limit(ctx,ops)

readbs = bind("basic_set_read_from_str",P,P,S)
bsstr = bind("basic_set_to_str",P,P)
freebs = bind("basic_set_free",P,P)
copybs = bind("basic_set_copy",P,P)
reducebs = bind("basic_set_remove_redundancies",P,P)
interbs = bind("basic_set_intersect",P,P,P)
emptybs = bind("basic_set_is_empty",I,P)
samplebs = bind("basic_set_sample_point",P,P)
pointstr = bind("point_to_str",P,P)
freepoint = bind("point_free",P,P)
def text(fn,obj):
    buf = fn(obj)
    if not buf:
        raise RuntimeError(errmsg(ctx))
    s = C.string_at(buf).decode()
    libc.free(buf)
    return s
def basic(s):
    obj = readbs(ctx,s.encode())
    if not obj:
        raise RuntimeError(errmsg(ctx))
    return obj

# Integer coordinates: seven lambda gaps, the two nonzero mu gaps,
# and the first seven row differences d_i = nu_i-lambda_i.
names = [f"g{i}" for i in range(1,8)]+["p","q"]+[f"d{i}" for i in range(1,8)]
vars_ = "["+",".join(names)+"]"
e = np.eye(16,dtype=int)
zero = 0*e[0]
lam = [sum(e[i:7],zero) for i in range(8)]
mu = [e[7]+e[8],e[8],e[8]]+[zero]*5
ds = list(e[9:])+[e[7]+3*e[8]-sum(e[9:],zero)]
nu = [a+b for a,b in zip(lam,ds)]
assert np.array_equal(sum(nu,zero),sum(lam+mu,zero))
gaps = list(e[:9])+[nu[i]-nu[i+1] for i in range(7)]
def margin(h):
    return sum((s*w[i] for mask,w,s in zip(h[:3],(lam,mu,nu),(1,1,-1))
                for i in range(8) if mask>>i&1),zero)
def linear(v,ns=names):
    ts = []
    for c,x in zip(v,ns):
        if c:
            ts.append(("-" if c<0 else "+")+
                      (str(abs(int(c)))+"*" if abs(c)!=1 else "")+x)
    return "".join(ts).lstrip("+") or "0"
def spec(conditions):
    return "{ "+vars_+" : "+" and ".join(conditions)+" }"
groups = json.loads((work/"minimal.json").read_text())
forms = []
for v,hs in groups:
    f = margin(hs[0])
    assert np.array_equal(8*f,np.asarray(v)@np.asarray(gaps))
    assert all(np.array_equal(f,margin(h)) for h in hs)
    forms.append(f)
'''
(work/"exact8.py").write_text(helper)
import sys
sys.path.insert(0,str(work))
import exact8 as h

t0 = time.monotonic()
conditions = [h.linear(v)+">=1" for v in h.gaps+h.forms]
full = h.spec(conditions)
h.budget(0)
domain = h.basic(full)
h.budget(25_000_000)
small = h.reducebs(h.copybs(domain))
if small:
    h.freebs(domain)
    domain = small
else:
    print("Redundancy simplification incomplete; retaining original system:",h.errmsg(h.ctx))
h.budget(0)
strict = h.text(h.bsstr,domain)
(work/"strict.isl").write_text(strict)
print("Strict boundary system: original inequalities",len(conditions),
      "reduced string length",len(strict),"seconds",round(time.monotonic()-t0,2),flush=True)

# Exact joint projection for k=1, before separating the unique defect:
# the integral Horn inequalities plus trace characterize existence by saturation.
# A negative result here excludes all k and all defects for this entire margin.
status = {}
samples = {}
for i,(v,hs) in enumerate(h.groups):
    if time.monotonic()-t0 > 240:
        break
    h.budget(750_000)
    face = h.basic(h.spec([h.linear(h.forms[i])+"=1"]))
    cell = h.interbs(h.copybs(domain),face)
    if not cell:
        status[i] = "unknown"
        continue
    ans = h.emptybs(cell)
    status[i] = ("feasible" if ans==0 else "empty" if ans==1 else "unknown")
    if ans==0:
        r = hs[0][0].bit_count()
        if r not in samples:
            h.budget(750_000)
            point = h.samplebs(h.copybs(cell))
            if point:
                samples[r] = (i,hs[0][:3],h.text(h.pointstr,point))
                h.freepoint(point)
    h.freebs(cell)
h.freebs(domain)
(work/"one_margin_status.json").write_text(json.dumps(status))
print("Unmatched orbit, exact margin-one boundary projections:",
      dict(Counter(status.values())),"not attempted",len(h.groups)-len(status))
print("By size (r,status,count):",
      sorted((r,s,k) for (r,s),k in Counter(
          (h.groups[i][1][0][0].bit_count(),s) for i,s in status.items()).items()))
print("Feasible samples (group, actual I/J/K masks, integer boundary):",samples)
print("Elapsed",round(time.monotonic()-t0,2),"seconds")
```
