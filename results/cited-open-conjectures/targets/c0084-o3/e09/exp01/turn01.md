```python
from pathlib import Path
import ctypes.util, hashlib, importlib.util, runpy, shutil, tempfile

work = Path(tempfile.mkdtemp(prefix="folded-c2-", dir=".")).resolve()
print("Reproduction directory:", work, flush=True)
print("Solver interfaces:", {s: importlib.util.find_spec(s) is not None
      for s in ("islpy", "z3", "pysmt", "pysat")})
print("Solver libraries:", {s: ctypes.util.find_library(s) for s in ("isl", "z3")})
print("Solver executables:", {s: shutil.which(s) for s in ("z3", "cvc5", "isl")}, flush=True)

src = r'''
from itertools import combinations, product
from collections import Counter
from pathlib import Path
import hashlib, json
import numpy as np

ROOT = Path(__file__).resolve().parent
# Window [4a+r,4b+s,5-(4b+s),5-(4a+r)].
O = [(r,s) for r,s in product(range(1,5), repeat=2) if s not in (r,5-r)]
OI = {o:i for i,o in enumerate(O)}
N = [(1,0),(-1,0),(0,1),(0,-1),(1,1),(-1,-1),(1,-1),(-1,1),(0,0)]
V = [(1,0),(0,1),(0,-1),(-1,0)]
E = (1,2,0,0)

def step(v,i):
    r,s,a,b = v
    return ((5-r,s,-1-a,b),(s,r,b,a),(r,5-s,a,-b))[i]

def residues(r,s):
    return (r,s,5-s,5-r)

# For q=q0+4u the rank is sum_i max(0,h_i-u), with
# h_i=translation_i + [i<=p] - [residue_i<q0].
# Comparing these sums at every integer u is equivalent to comparing
# the sums of the j largest h_i for j=1,2,3 (totals agree for j=4).
def signature(v):
    r,s,a,b = v
    R = residues(r,s)
    A = (a,b,-b,-a)
    out = []
    for p,q in product(range(1,5),repeat=2):
        h = sorted((A[i]+int(i+1<=p)-int(R[i]<q) for i in range(4)),reverse=True)
        out.extend((h[0],h[0]+h[1],sum(h[:3])))
    return out

def rules(r,s):
    R = residues(r,s)
    out = [[] for _ in N]
    for slot,(p,q) in enumerate(product(range(1,5),repeat=2)):
        c = [int(i+1<=p)-int(R[i]<q) for i in range(4)]
        for j in (1,2,3):
            by_normal = {}
            for I in combinations(range(4),j):
                n = tuple(sum(V[i][t] for i in I) for t in (0,1))
                h = sum(c[i] for i in I)
                by_normal[n] = max(by_normal.get(n,h),h)
            for n,h in by_normal.items():
                out[N.index(n)].append((3*slot+j-1,h))
    return out

RULE = [rules(*o) for o in O]
def bounds(w):
    sig = signature(w)
    return [[min(sig[j]-h for j,h in row) for row in rs] for rs in RULE]

# Right reflections enumerate exactly the same neighbors as left reflections
# by conjugation at the base. Each row gives orientation, intercept, slope in k.
def mirrors(v):
    r,s,a,b = v
    return [((5-r,s),(-a,b),(1,0)),
            ((r,5-s),(a,-b),(0,1)),
            ((s,r),(b,a),(1,-1)),
            ((5-s,5-r),(-b,-a),(1,1))]

def top(o,swap,sa,sb,d,b):
    A,B = (b,b+d) if swap else (b+d,b)
    return (*O[o],sa*A,sb*B)

def offsets(H,d,b):
    return [[v-(d+b if i<4 else d+2*b) for i,v in enumerate(row)] for row in H]

def make_templates():
    # d = larger absolute translation minus smaller; b = smaller.
    # Split into d=0,1,>=2 and b=0,>=1. Adjacent gaps in the sorted
    # translations are d,2b,d. Rank offsets change each entry by at most
    # one, so across a variable gap of at least two the order cannot reverse.
    # Singleton/triple subset bounds therefore have common variable part
    # d+b; pair subset bounds (including normal zero) have part d+2b.
    templates = {}
    for o,swap,sa,sb,d,b in product(range(8),range(2),(-1,1),(-1,1),range(3),range(2)):
        def at(D,B):
            return offsets(bounds(top(o,swap,sa,sb,D,B)),D,B)
        h = at(d,b)
        assert h == at(d+13*(d==2),b+17*(b==1))
        templates[o,swap,sa,sb,d,b] = h
    data = {"orientations":O,"normals":N,
            "templates":[[list(k),h] for k,h in templates.items()]}
    raw = json.dumps(data,separators=(",",":")).encode()
    (ROOT/"rank-templates.json").write_bytes(raw)
    print("Unbounded rank templates:",len(templates),"SHA256:",hashlib.sha256(raw).hexdigest(),
          flush=True)
    return templates

def bits(m):
    while m:
        v = m & -m
        yield v.bit_length()-1
        m -= v

def run(L,templates):
    vs,ids,words,parent = [E],{E:0},[""],[None]
    for i,v in enumerate(vs):
        if len(words[i])==L:
            break
        for g in range(3):
            y = step(v,g)
            if y not in ids:
                ids[y] = len(vs)
                vs.append(y)
                words.append(words[i]+str(g))
                parent.append((i,g))
    size = len(vs)
    I = [1]
    down = [set()]
    up = [0]*size
    allnbr = [0]*size
    # Independent reference: subword intervals and all single-letter
    # deletions of one reduced word, not just length-one descents.
    for i in range(1,size):
        p,g = parent[i]
        m = I[p]
        for j in bits(I[p]):
            m |= 1 << ids[step(vs[j],g)]
        I.append(m)
        low = {p} | {ids[step(vs[j],g)] for j in down[p]}
        assert len(low)==len(words[i])
        down.append(low)
        for j in low:
            up[j] |= 1<<i
            allnbr[j] |= 1<<i
            allnbr[i] |= 1<<j

    def dots(points):
        return np.array(points,dtype=np.int64) @ np.array(N,dtype=np.int64).T
    ori = np.array([OI[v[:2]] for v in vs])
    vals = dots([v[2:] for v in vs])
    mir = [mirrors(v) for v in vs]
    directions = []
    for j in range(4):
        o = np.array([OI[m[j][0]] for m in mir])
        c = dots([m[j][1] for m in mir])
        slope = dots([mir[0][j][2]])[0]
        directions.append((o,c,slope))
    stats,rises = Counter(),Counter()
    first = None
    for i,w in enumerate(vs):
        r,s,A,B = w
        swap = int(abs(A)<abs(B))
        b,d = min(abs(A),abs(B)),abs(abs(A)-abs(B))
        key = (OI[r,s],swap,1 if A>=0 else -1,1 if B>=0 else -1,min(d,2),min(b,1))
        H = np.array(templates[key])+np.array([d+b]*4+[d+2*b]*5)
        inside = (vals<=H[ori]).all(axis=1)
        ix = np.flatnonzero(inside).tolist()
        assert ix == list(bits(I[i])), ("rank/subword",w)
        deg = np.zeros(size,dtype=np.int64)
        for o,c,slope in directions:
            G = H[o]-c
            pos,neg,static = slope>0,slope<0,slope==0
            hi = (G[:,pos]//slope[pos]).min(axis=1)
            lo = (-(G[:,neg]//(-slope[neg]))).max(axis=1)
            deg += (G[:,static]>=0).all(axis=1)*np.maximum(0,hi-lo+1)
        ell = int(deg[i])
        assert ell == len(words[i]), ("folded length",w,ell)
        P,below = 0,0
        for j in ix:
            assert deg[j]==(allnbr[j]&I[i]).bit_count(), ("mirror/deletion",w,vs[j])
            assert deg[j]>=ell
            if deg[j]>ell:
                P |= 1<<j
                below |= I[j]
        stats["tops"] += 1
        stats["interval_pairs"] += len(ix)
        stats["zero_pairs"] += len(ix)-P.bit_count()
        Z = below & ~P
        stats["tops_with_zero_below_positive"] += bool(Z)
        for j in bits(Z):
            stats["zero_below_positive"] += 1
            targets = up[j]&P
            if targets:
                rise = min(len(words[t])-len(words[j]) for t in bits(targets))
                rises[rise] += 1
            else:
                z = next(t for t in bits(P) if I[t]&(1<<j))
                stats["failures"] += 1
                if first is None:
                    first = dict(w=words[i],x=words[j],z=words[z],length=ell,
                                 degrees=[int(deg[t]) for t in (j,z)],
                                 upward=[(words[t],int(deg[t])) for t in bits(up[j]&I[i])])
    print("Complete length ball:",L,dict(stats),"minimum positive rise:",dict(sorted(rises.items())),
          "counterexample:",first,flush=True)

if __name__=="__main__":
    run(30,make_templates())
'''
path = work/"folded.py"
path.write_text(src)
print("Generator SHA256:", hashlib.sha256(path.read_bytes()).hexdigest(), flush=True)
runpy.run_path(str(path), run_name="__main__")
```
