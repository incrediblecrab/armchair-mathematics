```python
from itertools import combinations
from collections import defaultdict, Counter
from array import array
from time import monotonic
import numpy as np
from pysat.solvers import Minisat22

# Allow every legal original interior edge, not just the ten cell diagonals.
# Simultaneous flips may share vertices, but not a triangle or a new diagonal.
start = monotonic()
outer = (5,4,3,2,1,0)
holes, base = [], []
for k in (0,6):
    for i in range(6):
        j = (i+1)%6
        a,b,c,d = k+i,k+j,k+6+j,k+6+i
        if k == 6 and i in (0,3):
            holes.append((a,b,c,d))
        else:
            base.extend(((a,b,c),(a,c,d)))
base += [(12+i,12+(i+1)%6,18) for i in range(6)]
off = sorted(set(range(19)).difference(*holes))
def edge(u,v):
    return (u,v) if u<v else (v,u)
def arcs(f):
    return zip(f,f[1:]+f[:1])
owners = defaultdict(list)
for j,f in enumerate(base):
    for a,b in arcs(f):
        owners[edge(a,b)].append(j)
E = set(owners)
ops = []
for (a,b),ids in sorted(owners.items()):
    if len(ids) != 2:
        continue
    f,g = (base[j] for j in ids)
    if (a,b) not in arcs(f):
        f,g = g,f
    c, = set(f)-{a,b}
    d, = set(g)-{a,b}
    if c!=d and edge(c,d) not in E:
        ops.append(((a,b),edge(c,d),tuple(ids),((c,a,d),(d,b,c))))
old,new,ids,replace = map(list,zip(*ops))
frozen = sorted(E-set(old))
nops = len(ops)
assert nops < 64
print("flips in bit order (old,new)",list(zip(old,new)),flush=True)
conf = [sum(1<<j for j in range(i+1,nops)
            if set(ids[i]) & set(ids[j]) or new[i]==new[j])
        for i in range(nops)]
ranks = defaultdict(lambda:array('Q'))
def gen(mask,opts,k):
    ranks[k].append(mask)
    while opts:
        lo = opts & -opts
        opts ^= lo
        gen(mask|lo,opts & ~conf[lo.bit_length()-1],k+1)
gen(0,(1<<nops)-1,0)
active = np.concatenate([np.frombuffer(ranks[k],dtype=np.uint64) for k in sorted(ranks)])
print("legal simultaneous sets by size",{k:len(v) for k,v in sorted(ranks.items())},
      "total",len(active),flush=True)
del ranks
for v in off:
    assert sum(v in e for e in E)-sum(v in f for f in base)//2 >= 3

def layout(z):
    bits = [i for i in range(nops) if z>>i&1]
    gone = {j for i in bits for j in ids[i]}
    tri = [f for j,f in enumerate(base) if j not in gone]+[f for i in bits for f in replace[i]]
    A = Counter(pair for f in [outer,*holes,*tri] for pair in arcs(f))
    assert len(tri)==26 and len(A)==92 and all(u!=v and n==A[v,u]==1 for (u,v),n in A.items())
    N = [sorted(v for u,v in A if u==w) for w in range(19)]
    return tri,N

def X(v,c):
    return 4*v+c+1
fixed = []
for v in range(19):
    xs = [X(v,c) for c in range(4)]
    fixed += [xs]+[[-a,-b] for a,b in combinations(xs,2)]
for a,x,b,y in holes:
    # Not (a != b and x != y). Proper rim edges follow from rainbow faces.
    for p,q in combinations(range(4),2):
        for s,t in combinations(range(4),2):
            for i,j in ((p,q),(q,p)):
                for k,l in ((s,t),(t,s)):
                    fixed.append([-X(a,i),-X(b,j),-X(x,k),-X(y,l)])
# Global color renaming only; never fix chosen outer colors.
a,x,_,_ = holes[0]
fixed += [[X(a,0)],[X(x,1)]]
def universal(z):
    tri,N = layout(z)
    cs = list(fixed)
    for u in range(19):
        for v in N[u]:
            if u<v:
                cs.extend([ -X(u,c),-X(v,c)] for c in range(4))
    for v in off:
        for i,j in combinations(range(4),2):
            cs.append([X(u,c) for u in N[v] for c in (i,j)])
    with Minisat22(bootstrap_with=cs) as sat:
        if not sat.solve():
            return None
        pos = set(sat.get_model())
    w = tuple(next(c for c in range(4) if X(v,c) in pos) for v in range(19))
    assert all(len({w[u] for u in f})==3 for f in tri)
    assert all(len({w[u] for u in N[v]})>=3 for v in off)
    assert all(w[a]==w[b] or w[x]==w[y] for a,x,b,y in holes)
    return w

def coverage(Z,w):
    # For every candidate layout check properness of all its surviving/added
    # edges, then derive each bare neighbor-color mask from those same edges.
    assert all(w[u]!=w[v] for u,v in frozen)
    need = np.uint64(sum(1<<i for i,(u,v) in enumerate(old) if w[u]==w[v]))
    ban = np.uint64(sum(1<<i for i,(u,v) in enumerate(new) if w[u]==w[v]))
    idx = np.flatnonzero(((Z & need)==need) & ((Z & ban)==0))
    sub = Z[idx]
    for v in off:
        always = {w[u^b^v] for u,b in frozen if v in (u,b)}
        if len(always)>=3:
            continue
        count = np.full(len(sub),len(always),dtype=np.uint8)
        for c in set(range(4))-always:
            rm = np.uint64(sum(1<<j for j,(u,b) in enumerate(old)
                               if v in (u,b) and w[u^b^v]==c))
            add = np.uint64(sum(1<<j for j,(u,b) in enumerate(new)
                                if v in (u,b) and w[u^b^v]==c))
            count += ((sub & rm)!=rm) | ((sub & add)!=0)
        good = count>=3
        idx,sub = idx[good],sub[good]
    return idx

initial = len(active)
failed = Counter()
examples = []
nword = covered = 0
last = 0
while len(active) and monotonic()-start<225:
    z = int(active[0])
    w = universal(z)
    if w is None:
        failed[z.bit_count()] += 1
        if len(examples)<8:
            examples.append((z,[old[i] for i in range(nops) if z>>i&1]))
        active = active[1:]
        if sum(failed.values())>=2000:
            break
    else:
        idx = coverage(active,w)
        assert len(idx) and idx[0]==0
        keep = np.ones(len(active),dtype=bool)
        keep[idx] = False
        active = active[keep]
        nword += 1
        covered += len(idx)
        if nword==1:
            print("first witness","".join(map(str,w)),"covers",len(idx),"layouts",flush=True)
    if monotonic()-start-last>45:
        last = monotonic()-start
        print("progress",nword,covered,dict(failed),"not classified",len(active),flush=True)
assert initial==covered+sum(failed.values())+len(active)
print("single-map sweep: layouts certified",covered,"guarded designs certified",covered*2**26,
      "distinct maps used",nword,"no single universal map by rank",dict(sorted(failed.items())),
      "not classified",len(active),"first nonuniversal examples",examples,
      "elapsed",round(monotonic()-start,2),flush=True)
```
