```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from ctypes.util import find_library
import ctypes as C
import time
import numpy as np

start = time.monotonic()
n = 8
V = [(i,j) for i in range(9) for j in range(i,9)]
vid = {v:k for k,v in enumerate(V)}
opp = defaultdict(list)

def edge(a,b):
    return tuple(sorted((a,b)))

def tri(a,b,c):
    for u,v,w in ((a,b,c),(b,c,a),(c,a,b)):
        opp[edge(u,v)].append(w)

for i in range(8):
    for j in range(i,8):
        tri((i,j),(i,j+1),(i+1,j+1))
        if i<j:
            tri((i,j),(i+1,j+1),(i+1,j))

E = sorted(e for e,ws in opp.items() if len(ws)==2)
eid = {e:k for k,e in enumerate(E)}
sl = np.zeros((84,45),dtype=int)
for k,(a,b) in enumerate(E):
    c,d = opp[a,b]
    for v,s in ((a,1),(b,1),(c,-1),(d,-1)):
        sl[k,vid[v]] += s

allowed = ((0,0,0),(1,1,1),(0,1,2),(1,2,0),(2,0,1))
@cache
def strips(word):
    L = len(word)
    i = 8-L
    out = []
    def walk(s,left,d,top,mask):
        j = i+s
        a,b,c = (i,j),(i,j+1),(i+1,j+1)
        for bot,r,dl in allowed:
            if bot!=word[s] or dl!=d:
                continue
            m = mask
            for z,u,v in ((bot,a,b),(r,b,c),(d,a,c)):
                if z==2:
                    e = edge(u,v)
                    if e not in eid:
                        break
                    m |= 1<<eid[e]
            else:
                if s==L-1:
                    if r<2:
                        out.append((top,r,left,m))
                else:
                    for dn,t,rr in allowed:
                        if rr==r:
                            walk(s+1,left,dn,top+(t,),m)
    for d in (0,1):
        walk(0,d,d,(),0)
    return out

@cache
def puzzles(word):
    if not word:
        return [(0,0,0)]
    return [((J<<1)|r,(K<<1)|d,m|s)
            for top,r,d,m in strips(word) for J,K,s in puzzles(top)]

eye = np.eye(16,dtype=int)
zero = 0*eye[0]
lam = [sum(eye[i:7],zero) for i in range(8)]
mu = [eye[7]+eye[8],eye[8],eye[8]]+[zero]*5
ds = list(eye[9:])+[eye[7]+3*eye[8]-sum(eye[9:],zero)]
nu = [a+b for a,b in zip(lam,ds)]
gaps = list(eye[:9])+[nu[i]-nu[i+1] for i in range(7)]
paths = [[(0,i) for i in range(9)],[(i,8) for i in range(9)],[(i,i) for i in range(9)]]
weights = [lam,mu,nu]
edgeforms = []
weightforms = []
for path,w in zip(paths,weights):
    B = np.zeros((256,45),dtype=int)
    W = np.zeros((256,16),dtype=int)
    for m in range(1,256):
        b = m&-m
        t = b.bit_length()-1
        B[m] = B[m^b]
        B[m,vid[path[t+1]]] += 1
        B[m,vid[path[t]]] -= 1
        W[m] = W[m^b]+w[t]
    edgeforms.append(B)
    weightforms.append(W)

groups = defaultdict(list)
total = 0
for I in range(1,255):
    vals = defaultdict(list)
    for J,K,s in puzzles(tuple((I>>i)&1 for i in range(8))):
        vals[J,K].append(s)
    for (J,K),ss in vals.items():
        lhs = edgeforms[0][I]+edgeforms[1][J]-edgeforms[2][K]
        for s in ss:
            ids = [i for i in range(84) if s>>i&1]
            assert len(ids)==I.bit_count()*(8-I.bit_count())
            assert np.array_equal(lhs,sl[ids].sum(axis=0))
        total += len(ss)
        if len(ss)==1:
            f = weightforms[0][I]+weightforms[1][J]-weightforms[2][K]
            groups[tuple(map(int,f))].append((I,J,K,ss[0]))
assert total==9011 and sum(map(len,groups.values()))==8499

# A strictly dominated margin cannot be one on a strict integral boundary.
# Test domination in the independent gaps (not in the row-difference basis).
def cg(mask,t):
    return 8*(mask&((1<<t)-1)).bit_count()-t*mask.bit_count()
def gapform(h):
    I,J,K,_ = h
    return tuple(cg(I,t) for t in range(1,8))+tuple(cg(J,t) for t in (1,3))+tuple(-cg(K,t) for t in range(1,8))
raw = []
for f,hs in groups.items():
    v = gapform(hs[0])
    assert np.array_equal(np.array(v)@np.array(gaps),8*np.array(f))
    raw.append((sum(v),v,f))
mins = []
array = np.empty((len(raw),16),dtype=int)
for _,v,f in sorted(raw):
    if mins and np.any(np.all(array[:len(mins)]<=v,axis=1)):
        continue
    array[len(mins)] = v
    mins.append(f)
assert len(mins)==1161

lib = C.CDLL(find_library("isl"))
P,S,U,N = C.c_void_p,C.c_char_p,C.c_ulong,C.c_int
def bind(n,r,*a):
    f = getattr(lib,"isl_"+n)
    f.restype,f.argtypes = r,a
    return f
ctx = bind("ctx_alloc",P)()
bind("options_set_on_error",N,P,N)(ctx,1)
reset = bind("ctx_reset_operations",None,P)
errreset = bind("ctx_reset_error",None,P)
lim = bind("ctx_set_max_operations",None,P,U)
err = bind("ctx_last_error_msg",S,P)
read = bind("basic_set_read_from_str",P,P,S)
copy = bind("basic_set_copy",P,P)
release = bind("basic_set_free",P,P)
reduce = bind("basic_set_remove_redundancies",P,P)
inter = bind("basic_set_intersect",P,P,P)
empty = bind("basic_set_is_empty",N,P)
sample = bind("basic_set_sample_point",P,P)
pstr = bind("point_to_str",P,P)
pfree = bind("point_free",P,P)
bstr = bind("basic_set_to_str",P,P)
libc = C.CDLL(None)
libc.free.argtypes = [P]
libc.free.restype = None
def text(fn,obj):
    buf = fn(obj)
    if not buf:
        raise RuntimeError(err(ctx))
    s = C.string_at(buf).decode()
    libc.free(buf)
    return s
def budget(k):
    errreset(ctx)
    reset(ctx)
    lim(ctx,k)

names = [f"g{i}" for i in range(1,8)]+["p","q"]+[f"d{i}" for i in range(1,8)]
def linear(v):
    return "".join(("-" if x<0 else "+")+(str(abs(x))+"*" if abs(x)!=1 else "")+s
                   for x,s in zip(v,names) if x).lstrip("+") or "0"
def basic(conds):
    z = read(ctx,("{ ["+",".join(names)+"] : "+" and ".join(conds)+" }").encode())
    if not z:
        raise RuntimeError(err(ctx))
    return z

# Build the exact domain incrementally: no discarded inequality relies on a
# floating-point redundancy decision, and a failed reduction retains its input.
order = sorted(mins,key=lambda f:(min(h[0].bit_count()*(8-h[0].bit_count()) for h in groups[f]),sum(map(abs,f)),f))
budget(0)
domain = basic([linear(v)+">=1" for v in gaps])
for i in range(0,len(order),45):
    budget(0)
    add = basic([linear(v)+">=1" for v in order[i:i+45]])
    domain = inter(domain,add)
    assert domain
    budget(350_000)
    small = reduce(copy(domain))
    if small:
        release(domain)
        domain = small
budget(0)
domtext = text(bstr,domain)
print("Rebuilt unmatched class (5,127,127); verified identities",total,
      "undominated margins",len(mins),"strict system inequalities",
      domtext.count(" and ")+1,"elapsed",round(time.monotonic()-start,2),flush=True)

# On the union of defect positions, the exact k=1 boundary projection follows
# from saturation. If empty, every individual defect projection is empty for
# k=1,2,3,4. A nonempty k=1 result is not a three-hive exclusion.
status = {}
samples = {}
ordered = sorted(range(len(mins)),key=lambda i:(groups[mins[i]][0][0].bit_count(),i))
for i in ordered:
    if time.monotonic()-start>255:
        break
    f = mins[i]
    budget(2_000_000)
    face = inter(copy(domain),basic([linear(f)+"=1"]))
    if not face:
        status[i] = -1
        continue
    a = empty(face)
    status[i] = a
    r = groups[f][0][0].bit_count()
    if a==0 and r not in samples:
        budget(2_000_000)
        pt = sample(copy(face))
        if pt:
            samples[r] = (groups[f][0][:3],text(pstr,pt))
            pfree(pt)
    release(face)
release(domain)
cnt = Counter((groups[mins[i]][0][0].bit_count(),a) for i,a in status.items())
print("Exact status by rank: (rank, empty, nonempty, unknown/unattempted)",
      [(r,cnt[r,1],cnt[r,0],sum(groups[f][0][0].bit_count()==r for f in mins)-cnt[r,0]-cnt[r,1]) for r in range(1,8)])
feas = [groups[mins[i]][0][:3] for i,a in status.items() if a==0]
print("Feasible representative masks:",feas if len(feas)<=180 else (len(feas),feas[:35]))
print("Sample strict margin-one boundaries [g1..g7,p,q,d1..d7]:",samples)
print("Elapsed seconds:",round(time.monotonic()-start,2))
```
