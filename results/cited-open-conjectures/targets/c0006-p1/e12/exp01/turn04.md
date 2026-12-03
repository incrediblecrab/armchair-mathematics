```python
from itertools import combinations
from collections import Counter
from functools import lru_cache
from time import monotonic
import numpy as np
from pysat.formula import IDPool
from pysat.solvers import Solver

start = monotonic()
# Join the three stars on the SAME seven attachment-type counts in
# EACH of the four physical gaps. Never rotate the blue path.
seven = list(combinations(range(15), 7))
paths = []
requirements = []
for slot in range(16):
    pp, rr = [], []
    for q in seven:
        h = sum(z < slot for z in q)
        hq = q[:h] + (15,) + q[h:]
        path = tuple(hq[t] for t in (0,7,1,6,2,5,3,4))
        ix = path.index(15)
        rr.append(sum(1 << path[j] for j in (ix-1,ix+1) if 0 <= j < 8))
        pp.append(path)
    paths.append(np.array(pp, dtype=np.intp))
    requirements.append(np.array(rr, dtype=np.int32))

p14 = np.array([tuple(q[t] for t in (0,7,1,6,2,5,3,4))
                for q in combinations(range(14),8)], dtype=np.intp)
profiles = [set() for _ in range(3)]
nwc = 0
for xx in combinations(range(14),7):
    X = set(xx)
    if any(2*sum(j in X for j in range(i)) < i for i in range(1,15)):
        continue
    for cut in range(15):
        physical = list(range(cut,14)) + list(range(cut))
        blue14 = np.array([[not (min(i,j) in X and max(i,j) not in X)
                            for j in physical] for i in physical], dtype=bool)
        if blue14[p14[:,:-1],p14[:,1:]].all(axis=1).any():
            continue
        nwc += 1
        core = list(range(cut,14)) + [14] + list(range(cut))
        pos = {z:i for i,z in enumerate(core)}
        vpos = pos[14]
        B = np.ones((16,16), dtype=bool)
        for i,j in combinations(range(15),2):
            u,v = sorted((core[i],core[j]))
            B[i,j] = B[j,i] = v != 14 and not (u in X and v not in X)

        # For a non-neighbour x of the star centre, ALL its red
        # links to the 14 neighbours lie on just one side of x in
        # cyclic scan order (otherwise x and the centre are the
        # diagonally opposite vertices of a red MC4).
        # For each possible side, extract the 1- and 2-edge clauses
        # on x that prevent a standard AP8 in the 16-vertex projection.
        choices = []
        for slot,p in enumerate(paths):
            active = B[p[:,:-1],p[:,1:]].all(axis=1)
            req = [int(x) for x in np.unique(requirements[slot][active])]
            k = cut + slot if slot <= vpos else slot-vpos-1
            for side in (range(k),range(k,14)):
                mask = sum(1 << pos[z] for z in side)
                hits = {m & mask for m in req}
                if 0 in hits:
                    continue
                must = 0
                pairs = set()
                for h in hits:
                    if h & (h-1):
                        pairs.add(h)
                    else:
                        must |= h
                choices.append((slot,mask,must,pairs))

        for u,w in combinations(range(14),2):
            if u not in X or w in X:
                continue
            marks = sorted((vpos,pos[u],pos[w]))
            role = marks.index(vpos)
            U,W = 1 << pos[u], 1 << pos[w]
            # Descriptor for a gap: red neighbours of v; how many of
            # those could also meet U or W; which of the four U/W
            # masks a NON-neighbour of v could have in this gap.
            desc = [[0,0,0,0] for _ in range(4)]
            for z in range(14):
                if z == u or z == w:
                    continue
                t = sum(m < pos[z] for m in marks)
                desc[t][0] += 1
                desc[t][1] += int(z not in X and u < z)
                desc[t][2] += int(z in X and z < w)
            for slot,mask,must,forbid2 in choices:
                t = sum(m < slot for m in marks)
                for typ,need in enumerate((0,U,W,U|W)):
                    if need & ~mask:
                        continue
                    clear = (U|W) & mask & ~need
                    if not (clear & must) and clear not in forbid2:
                        desc[t][3] |= 1 << typ
            profiles[role].add(tuple(map(tuple,desc)))

assert nwc == 188
print("word/cuts",nwc,"marked-star tables",list(map(len,profiles)),
      "seconds",round(monotonic()-start,1),flush=True)

P = IDPool()
S = Solver(name="m22")
add = S.add_clause

# Unary integers are exact, including the reverse implications at
# each merge. counts[g,m] counts outsiders meeting exactly mask m.
def unary(k):
    z = [P.id() for _ in range(k)]
    for a,b in zip(z,z[1:]):
        add([-b,a])
    return tuple(z)

@lru_cache(None)
def merge(a,b,cap):
    if not a: return b[:cap]
    if not b: return a[:cap]
    c = unary(min(cap,len(a)+len(b)))
    for i in range(len(a)+1):
        for j in range(len(b)+1):
            t = i+j
            if 0 < t <= len(c):
                add(([-a[i-1]] if i else []) + ([-b[j-1]] if j else []) + [c[t-1]])
            if t < len(c):
                add(([a[i]] if i<len(a) else []) + ([b[j]] if j<len(b) else []) + [-c[t]])
    return c

def total(parts,cap):
    parts = list(parts)
    if not parts: return ()
    while len(parts)>1:
        parts = [merge(parts[i],parts[i+1],cap) if i+1<len(parts) else parts[i]
                 for i in range(0,len(parts),2)]
    return parts[0][:cap]

def eq(z,n):
    if not 0 <= n <= len(z):
        raise ValueError((len(z),n))
    return ([z[n-1]] if n else []) + ([-z[n]] if n<len(z) else [])

cnt = {(g,m):unary(4 if m==0 else 8 if m.bit_count()==1 else 6)
       for g in range(4) for m in range(7)}
size = [total([cnt[g,m] for m in range(7)],23) for g in range(4)]
for m in (3,5,6):
    add([-total([cnt[g,m] for g in range(4)],7)[6]])
double = total([cnt[g,m] for g in range(4) for m in (3,5,6)],19)
add([double[13]])
for r in range(3):
    R,U,W = (1<<r, 1<<((r+1)%3), 1<<((r+2)%3))
    part = {}
    def partvar(g,d):
        key = (g,d)
        if key in part:
            return part[key]
        z = part[key] = P.id()
        nr,cu,cw,allowed = d
        red = total([cnt[g,m] for m in range(7) if m&R],13)
        for lit in eq(red,nr):
            add([-z,lit])
        for mark,cap in ((U,cu),(W,cw)):
            q = cnt[g,R|mark]
            if cap < len(q):
                add([-z,-q[cap]])
        for i,typ in enumerate((0,U,W,U|W)):
            if not ((allowed>>i)&1):
                add([-z,-cnt[g,typ][0]])
        return z

    pats = []
    for pat in sorted(profiles[r]):
        z = P.id()
        pats.append(z)
        for g,d in enumerate(pat):
            add([-z,partvar(g,d)])
    add(pats)

print("projection join variables",P.top,"clauses",S.nof_clauses(),flush=True)
closed, opened, unknown = [], [], []
cores = set()
example = None
Ts = list(combinations(range(25),3))
Ts.sort(key=lambda t:(-max(t[1]-t[0]-1,t[2]-t[1]-1,24-t[2]+t[0]),t))
for a,b,c in Ts:
    gaps = (a,b-a-1,c-b-1,24-c)
    asm = sum((eq(z,n) for z,n in zip(size,gaps)),[])
    if any(co.issubset(asm) for co in cores):
        closed.append((a,b,c))
        continue
    if monotonic()-start > 268:
        unknown.append((a,b,c))
        continue
    S.conf_budget(1800)
    ans = S.solve_limited(assumptions=asm)
    if ans is False:
        core = frozenset(S.get_core() or [])
        cores.add(core)
        add([-x for x in core])
        closed.append((a,b,c))
    elif ans is True:
        opened.append((a,b,c))
        if example is None:
            pos = {x for x in S.get_model() if x>0}
            counts = [[sum(x in pos for x in cnt[g,m]) for m in range(7)] for g in range(4)]
            assert list(map(sum,counts)) == list(gaps)
            assert all(sum(counts[g][m] for g in range(4) for m in range(7) if m & (1<<r))==12
                       for r in range(3))
            example = (tuple(x+1 for x in (a,b,c)),counts)
    else:
        unknown.append((a,b,c))
print("joint four-gap projection: UNSAT",len(closed),"compatible",len(opened),
      "UNKNOWN",len(unknown),"cores",len(cores),"seconds",round(monotonic()-start,1))
def largest(t):
    a,b,c=t
    return max(b-a-1,c-b-1,24-c+a)
print("UNSAT by largest gap",sorted(Counter(map(largest,closed)).items()))
print("compatible by largest gap",sorted(Counter(map(largest,opened)).items()))
print("example projection only (not a colouring); columns masks 0..6",example)
S.delete()
```
