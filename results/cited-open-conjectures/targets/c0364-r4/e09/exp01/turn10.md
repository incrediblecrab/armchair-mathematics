```python
from collections import Counter
from ctypes import CDLL, c_void_p, c_char_p
from ctypes.util import find_library
from itertools import combinations, islice, permutations, product
from time import monotonic
import re
import numpy as np

# Keep the rank-eight seed, but allow generators with a ninth row. Find
# the primitive directions without a cutoff on conjugate central rank,
# before applying the two diagonal tests to their compatible supports.
start = monotonic()
r = 9
b = ((6,4,4,3,3,3,0,0,0), (6,6,3,3,3,1,1,0,0), (9,7,7,7,7,3,3,3,0))
ij = [(i,j) for i in range(r) for j in range(i+1)]
idx = {p:r+k for k,p in enumerate(ij)}
D = r+len(ij)
I = np.eye(D,dtype=np.int64)
Z = np.zeros(D,dtype=np.int64)

def transpose(B):
    return tuple(tuple(sum(h>i for h in a) for i in range(r)) for a in B)

def add(B,C):
    return tuple(tuple(x+y for x,y in zip(a,c)) for a,c in zip(B,C))

def tableaux(B):
    L,C,N = B
    if sum(L)+sum(C)!=sum(N) or any(max(x,y)>z for x,y,z in zip(*B)):
        return
    gap = tuple(x-y for x,y in zip(L,L[1:]+(0,)))
    u = [0]*r
    T = [0]*len(ij)
    def walk(i):
        if i==r:
            if tuple(u)==C:
                yield np.array(gap+tuple(T),dtype=np.int64)
            return
        need = N[i]-L[i]
        cap = [min(C[j]-u[j],u[j-1]-u[j] if j else need) for j in range(i+1)]
        tail = [0]*(i+2)
        for j in reversed(range(i+1)):
            tail[j] = tail[j+1]+cap[j]
        def fill(j,rem,room):
            if rem>tail[j]:
                return
            if j>i:
                if rem==0:
                    for h in range(i+1): u[h]+=T[idx[i,h]-r]
                    yield from walk(i+1)
                    for h in range(i+1): u[h]-=T[idx[i,h]-r]
                return
            for z in range(max(0,rem-tail[j+1]),min(room,cap[j],rem)+1):
                T[idx[i,j]-r] = z
                yield from fill(j+1,rem-z,room-z+(T[idx[i-1,j]-r] if j<i else 0))
        yield from fill(0,need,gap[i-1] if i else need)
    yield from walk(0)

def cell(i,j):
    return I[idx[i,j]] if (i,j) in idx else Z

normals = list(I)
for i,j in ij:
    if i:
        normals.append(I[i-1]+sum((cell(i-1,h) for h in range(j)),Z)
                       -sum((cell(i,h) for h in range(j+1)),Z))
    if j:
        normals.append(sum((cell(k,j-1) for k in range(i)),Z)
                       -sum((cell(k,j) for k in range(i+1)),Z))
A = np.array(normals)
H = len(A)

def boundary(w):
    l = tuple(sum(map(int,w[i:r])) for i in range(r))
    m = tuple(sum(int(w[idx[i,j]]) for i in range(j,r)) for j in range(r))
    n = tuple(l[i]+sum(int(w[idx[i,j]]) for j in range(i+1)) for i in range(r))
    return l,m,n

def columns(B):
    return tuple(tuple(sum(x>=j for x in a) for j in range(1,a[0]+1)) for a in B)

def tag(B):
    return "/".join("".join(map(str,a)) or "-" for a in B)

def untag(s):
    return tuple(tuple(map(int,a)) if a!="-" else () for a in s.split("/"))

T0 = list(tableaux(b))
assert len(T0)==3
base = {tuple(t) for t in T0}
assert all(boundary(t)==b and min(A@t)>=0 for t in T0)

def mask(v):
    return sum(1<<(j+H*h) for j in np.flatnonzero(v>0).tolist() for h in range(int(v[j])))

def levels(s):
    d = Counter()
    while s:
        x = s & -s
        d[(x.bit_length()-1)%H]+=1
        s-=x
    return d

def minimal(cuts):
    out = []
    for s in sorted(cuts,key=lambda m:(m.bit_count(),m)):
        if not any(s&t==t for t in out):
            out.append(s)
    return out

cuts = set()
def offset(w):
    if tuple(w) not in base:
        assert boundary(w)==b
        s = mask(-(A@w))
        assert s
        cuts.add(s)

for k in (2,3):
    for rr in combinations(range(r),k):
        for cc in combinations(range(r),k):
            pp = [p for p in permutations(cc) if all(j<=i for i,j in zip(rr,p))]
            for p,q in combinations(pp,2):
                if any(x==y for x,y in zip(p,q)):
                    continue
                v = Z.copy()
                for i,x,y in zip(rr,p,q):
                    v[idx[i,x]]+=1
                    v[idx[i,y]]-=1
                for t in T0:
                    offset(t+v)
                    offset(t-v)

def part(*xs):
    return tuple(x for x in xs if x)

pool = {(part(p),part(q),(p+q,)) for p,q in product(range(r+1),repeat=2) if 0<p+q<=r}
for x,y,j in product(range(1,r+1),repeat=3):
    for s in range(r-x-y-j+1):
        for t in range(r-x-y-j-s+1):
            pool.add((part(s+x+j,s),part(t+y+j,t),(s+t+x+y+j,s+t+j)))
pool.update(map(untag,"""
5/72/851 6/62/851 6/72/861 611/52/852 63/5/851 631/53/855 641/52/855
62/52/8511 63/42/8511 63/522/85311 66311/552/88553 63/752/88511
""".split()))
known = set()
for g in sorted(pool):
    G = transpose(g)
    ts = list(islice(tableaux(G),2))
    assert len(ts)==1
    z = ts[0]
    ws = list(islice(tableaux(add(b,G)),16))
    assert len(ws)>=3
    if len(ws)==3:
        known.add(g)
        cuts.add(mask(A@z))
    else:
        for w in ws: offset(w-z)

old = {g for g in known if max(g[2])<=8}
assert len(old)==37
initial = minimal(cuts)
print("ninth-row extension: seed count",len(T0),"initial primitives by central rank",
      dict(sorted(Counter(len(g[2]) for g in known).items())),
      "initial cuts",len(cuts),"undominated",len(initial),flush=True)

lib = CDLL(find_library("z3"))
ptr = c_void_p
def fn(name,rest,*args):
    f = getattr(lib,"Z3_"+name)
    f.restype,f.argtypes = rest,list(args)
    return f
mkcfg = fn("mk_config",ptr)
mkctx = fn("mk_context",ptr,ptr)
delcfg = fn("del_config",None,ptr)
delctx = fn("del_context",None,ptr)
ev = fn("eval_smtlib2_string",c_char_p,ptr,c_char_p)

def linear(a):
    t = []
    for i in np.flatnonzero(a).tolist():
        c = int(a[i])
        t.append("x%d"%i if c==1 else "(- x%d)"%i if c==-1 else "(* %d x%d)"%(c,i))
    return t[0] if len(t)==1 else "(+ %s)"%" ".join(t) if t else "0"

def solver():
    cfg = mkcfg()
    ctx = mkctx(cfg)
    delcfg(cfg)
    def cmd(s):
        v = ev(ctx,s.encode()).decode().strip()
        assert "error" not in v,v
        return v
    cmd("(set-logic QF_LIA)(set-option :timeout 10000)")
    cmd("".join("(declare-const x%d Int)"%i for i in range(D))+
        "".join("(define-fun s%d () Int %s)"%(j,linear(a)) for j,a in enumerate(A)))
    return ctx,cmd

def clause(s):
    return "(assert (or %s))"%" ".join("(< s%d %d)"%(j,c) for j,c in levels(s).items())

def values(cmd):
    s = cmd("(get-value (%s))"%" ".join("x%d"%i for i in range(D)))
    v = {int(i):(-int(n) if n else int(p)) for i,n,p in
         re.findall(r"\(x(\d+)\s+(?:\(-\s+(\d+)\)|(\d+))\)",s)}
    assert len(v)==D and max(map(abs,v.values()))<10**8
    return np.array([v[i] for i in range(D)],dtype=np.int64)

cg,gen = solver()
ce,ext = solver()
gen("".join("(assert (>= s%d 0))"%j for j in range(H))+
    "(define-fun n () Int (+ %s))(assert (> n 0))"%
    " ".join("x%d"%i for i in (*range(r),idx[0,0]))+"".join(map(clause,initial)))
for i in range(r):
    ext("(assert (= x%d %d))"%(i,T0[0][i]))
    ext("(assert (= %s %d))"%(linear(sum((cell(i,j) for j in range(i+1)),Z)),b[2][i]-b[0][i]))
    ext("(assert (= %s %d))"%(linear(sum((cell(j,i) for j in range(i,r)),Z)),b[1][i]))
for w in T0:
    ext("(assert (or %s))"%" ".join("(distinct x%d %d)"%(k,w[k]) for k in range(r,D)))

def get_cuts(g):
    sl = A@g
    assert min(sl)>=0
    learned = set()
    for limit in sorted({min(1,int(max(sl))),min(2,int(max(sl))),int(max(sl))}):
        ext("(push)"+"".join("(assert (>= s%d %d))"%(j,-min(int(u),limit)) for j,u in enumerate(sl)))
        status = None
        for _ in range(6):
            status = ext("(check-sat)")
            if status!="sat":
                break
            w = values(ext)
            assert boundary(w)==b and tuple(w) not in base and min(A@w+sl)>=0
            m = mask(-(A@w))
            assert m
            learned.add(m)
            ext("(assert (or %s))"%" ".join("(> s%d %d)"%(j,-z) for j,z in levels(m).items()))
        ext("(pop)")
        if learned:
            return "fourth",minimal(learned)
    return status,[]

def primitive_divisor(g):
    # Every divisor of a base-three translation is again base-three.
    # Minimize central rank among nonzero integral tableau divisors.
    sl = A@g
    gen("(push)"+"".join("(assert (<= s%d %d))"%(j,z) for j,z in enumerate(sl)))
    lo,hi = 1,boundary(g)[2][0]
    best = g
    while lo<hi:
        mid = (lo+hi)//2
        gen("(push)(assert (<= n %d))"%mid)
        status = gen("(check-sat)")
        if status=="sat":
            best = values(gen)
            hi = boundary(best)[2][0]
        elif status=="unsat":
            lo = mid+1
        gen("(pop)")
        if status not in ("sat","unsat"):
            gen("(pop)")
            return None
    gen("(pop)")
    assert boundary(best)[2][0]==lo and min(A@(g-best))>=0
    return best

complete = False
for step in range(1000):
    if monotonic()-start>252:
        print("budget reached; no exhaustion claim",flush=True)
        break
    ans = gen("(check-sat)")
    if ans!="sat":
        complete = ans=="unsat"
        print("unbounded-rank residual generator search",ans,"after",step,"rounds",flush=True)
        break
    g = values(gen)
    ans,new = get_cuts(g)
    if new:
        gen("".join(map(clause,new)))
    elif ans=="unsat":
        z = primitive_divisor(g)
        if z is None:
            print("primitive-divisor minimization timed out",flush=True)
            break
        B = boundary(z)
        G = columns(B)
        assert G not in known and G[2][0]==9 and transpose(G)==B
        assert len(list(islice(tableaux(B),2)))==1
        assert len(list(islice(tableaux(add(b,B)),4)))==3
        known.add(G)
        gen(clause(mask(A@z)))
        print("new primitive",tag(G),"central rank",len(G[2]),flush=True)
    else:
        print("fourth-tableau query",ans,"at",tag(columns(boundary(g))),flush=True)
        break
    if (step+1)%30==0:
        print("round",step+1,"primitive types",len(known),"seconds",round(monotonic()-start,1),flush=True)

print("complete",complete,"total primitives",len(known),"by central rank",
      dict(sorted(Counter(len(g[2]) for g in known).items())),
      "all ninth-row additions:",[tag(g) for g in sorted(known-old)],
      "seconds",round(monotonic()-start,1),flush=True)
delctx(ce)
delctx(cg)
```
