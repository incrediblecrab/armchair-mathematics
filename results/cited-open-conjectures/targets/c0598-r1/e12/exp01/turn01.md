```python
import tempfile, pathlib, sys, time
work = pathlib.Path(tempfile.mkdtemp(prefix="p8joint-"))
src = r'''
from itertools import permutations, combinations, product
from functools import lru_cache
import numpy as np
from collections import defaultdict, Counter

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def seed(m):
    g = [0]*12
    def add(i,j):
        g[i] |= 1<<j
        g[j] |= 1<<i
    for i in range(6): add(i,i+1)
    for i in range(5): add(i,i+7); add(6,i+7)
    for h,(i,j) in enumerate(combinations(range(7,12),2)):
        if m>>h&1: add(i,j)
    return tuple(g)

states0 = ((tuple(range(5)),6),) + tuple(
    (tuple(j for j in range(6) if j!=i),7+i) for i in range(5))

def extend(g,a):
    n=len(g)
    return tuple(x|(((a>>i)&1)<<n) for i,x in enumerate(g))+(a,)

def pos(i,j):
    i,j=sorted((i,j))
    return j*(j-1)//2+i

# Local obstruction tables. Keys encode all edges, including all nonedge
# information, on the labels 0,...,7. Each entry retains an ordered path.
paths={}
one=defaultdict(set)
two=defaultdict(lambda:defaultdict(lambda:[set(),set()]))
for p in permutations(range(8)):
    if p[0]>p[-1]: continue
    c=sum(1<<pos(i,j) for i,j in zip(p,p[1:]))
    assert c not in paths
    paths[c]=p
    one[c%2**21].add(c>>21)
    two[c%2**15][(c>>15)&63][c>>27].add((c>>21)&63)
assert len(paths)==20160
one={k:tuple(sorted(s)) for k,s in one.items()}
two={k:{a:tuple(tuple(sorted(s)) for s in v) for a,v in d.items()}
     for k,d in two.items()}

@lru_cache(None)
def subsets(n,j):
    V=tuple(combinations(range(n),j))
    return V,np.array(V,dtype=np.intp)
def codes(g,j):
    V,X=subsets(len(g),j)
    A=np.array(g,dtype=np.int64)
    c=np.zeros(len(V),dtype=np.int32)
    for b in range(1,j):
        adj=A[X[:,b]]
        for a in range(b):
            c |= (((adj>>X[:,a])&1) << (b*(b-1)//2+a)).astype(np.int32)
    return zip(V,map(int,c))
def firstpath(g):
    for V,c in codes(g,8):
        if c in paths: return tuple(V[i] for i in paths[c])
    return None

@lru_cache(maxsize=40000)
def lift(V):
    t=[0]
    for v in V: t += [a+(1<<v) for a in t]
    return tuple(t)

@lru_cache(maxsize=20000)
def zero(n,S):
    z=1
    for i in bits(((1<<n)-1)^S): z |= z<<(1<<i)
    return z

def good(g):
    n=len(g); bad=0
    for V,c in codes(g,7):
        ps=one.get(c)
        if ps:
            L=lift(V); z=zero(n,L[-1])
            for p in ps: bad |= z<<L[p]
    return ((1<<(1<<n))-1)^bad

def forced(g,states):
    N=[a|1<<v for v,a in enumerate(g)]
    out=[]
    for C,r in states:
        assert all(not (N[v]>>r&1) for v in C)
        # Keep every distinct destination multiset, including repetitions.
        Ds={tuple(sorted(d)) for d in product(*(tuple(bits(N[v])) for v in C))}
        for D in sorted(Ds):
            escape=N[r]
            for d in D: escape &= ~N[d]
            if not escape:
                s=0
                for d in D: s |= 1<<d
                out.append((r,s,C,D))
    return out

def domains(g,states):
    n=len(g)
    goodset=good(g)
    M=forced(g,states)
    dom={}
    for r,s,C,D in M:
        key=(r,s)
        if key not in dom:
            assert not (s>>r&1)
            dom[key]=goodset & (zero(n,s|1<<r)<<(1<<r))
    return M,dom

class Relation:
    def __init__(self,g,U):
        self.U=U
        self.cache={}
        self.blocks=[]
        n=len(g)
        for V,c in codes(g,6):
            cases=two.get(c)
            if not cases: continue
            L=lift(V); S=L[-1]; z=zero(n,S)
            classes={p:(z<<L[p])&U for p in cases}
            # Swapping the two fresh labels preserves the obstruction table.
            maps={}
            for a,(q0,q1) in cases.items():
                if not classes[a]: continue
                x=y=0
                for q in q0: x |= classes[q]
                for q in q1: y |= classes[q]
                if x or y: maps[L[a]]=(x,y)
            if maps: self.blocks.append((S,maps))
    def row(self,a):
        if a not in self.cache:
            x=y=0
            for S,d in self.blocks:
                pair=d.get(a&S)
                if pair:
                    x |= pair[0]; y |= pair[1]
            # x,y are forbidden partners for two DISTINCT witnesses with
            # xy=0,1. Coincidence is independently allowed for identical types.
            self.cache[a]=(self.U & ~(x&y)) | (1<<a)
        return self.cache[a]

def propagate(g,dom):
    if not dom or min(x.bit_count() for x in dom.values())==0:
        return dom,[]
    unique=sorted(set(dom.values()),key=lambda x:(x.bit_count(),x))
    U=0
    for x in unique: U |= x
    # A superset needs no separate support check: its subset suffices.
    minimal=[]
    for x in unique:
        if not any((d&x)==d for d in minimal): minimal.append(x)
    R=Relation(g,U)
    live=U; trace=[]
    while True:
        targets=sorted({d&live for d in minimal},key=lambda x:(x.bit_count(),x))
        deleted=0
        for a in bits(live):
            row=R.row(a)
            if any(not (row&d) for d in targets): deleted |= 1<<a
        if not deleted: break
        live ^= deleted
        trace.append(deleted.bit_count())
        if any(not (d&live) for d in minimal): break
    return {k:x&live for k,x in dom.items()},trace

def root(m):
    g=seed(m)
    if firstpath(g): return ('path',)
    M,d=domains(g,states0)
    pre=min(x.bit_count() for x in d.values())
    if not pre: return ('single',)
    post,trace=propagate(g,d)
    size=min(x.bit_count() for x in post.values())
    return ('open' if size else 'joint',pre,size,len(M),len(d),trace)
'''
(work/"joint.py").write_text(src)
sys.path.insert(0,str(work))
import joint
print("WORK",work,flush=True)
start=time.monotonic()
for m in (0,5,31,55,63,904,1023):
    print(m,joint.root(m),"elapsed",round(time.monotonic()-start,2),flush=True)
```
