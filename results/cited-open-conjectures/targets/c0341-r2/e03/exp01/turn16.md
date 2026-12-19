```python
import itertools as it
from collections import defaultdict, deque
from functools import cache

# All chain lengths. Tag an optimum prefix by the triple on its first
# marked heptagon; propagate both the tags and the actual vertex overlap.
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def vmask(p):
    return sum(1 << i for i in set(p))

trip = {vmask((j+k)%7 for k in (0,2,4)):1 << j for j in range(7)}

def square(y):
    paths = {}
    n = 4
    for i,j in it.product(range(2),repeat=2):
        mid = ()
        if y and (i^j)==y-1:
            mid = (n,n+1)
            n += 2
        paths[i,j] = (i,)+mid+(2+j,)
    edges = [(a,b) for p in paths.values() for a,b in zip(p,p[1:])]
    ms = [s for s in range(1<<n) if all(not (s>>a & s>>b & 1) for a,b in edges)]
    l = [paths[0,j]+paths[1,j][::-1][1:] for j in range(2)]
    r = [paths[i,0][::-1]+paths[i,1][1:] for i in range(2)]
    mirror = {}
    for (i,j),p in paths.items():
        mirror.update(zip(p,paths[j,i][::-1]))
    mi = [ms.index(vmask(mirror[i] for i in bits(s))) for s in ms]
    assert all(mi[mi[i]]==i for i in range(len(ms)))
    return ms,l,r,mi
S = list(map(square,range(3)))

def tag(m,f):
    return trip.get(sum(((m>>v)&1)<<i for i,v in enumerate(f)),0)

def linkopts(m,path):
    for s in range(1<<(len(path)-2)):
        x = m | (s<<16)
        if all(not (x>>u & x>>v & 1) for u,v in zip(path,path[1:])):
            yield x,s.bit_count()

def other(i):
    return 2 if not i else 8+i

def cycle(paths):
    # Concatenate oriented paths, counting each shared endpoint exactly once.
    assert all(p[-1]==paths[(i+1)%len(paths)][0] for i,p in enumerate(paths))
    f = tuple(u for p in paths for u in p[:-1])
    assert len(f)==len(set(f))==7,(paths,f)
    return f

@cache
def cap(y,side):
    ms,l,r,_ = S[y]
    rr = (l,r)[side]
    path = (rr[0][-1],)+tuple(range(16,16+(2 if y else 4)))+(rr[0][0],)
    fs = tuple(cycle((p,path)) for p in rr)
    opts = [(i,w,tuple(tag(x,f) for f in fs)) for i,m in enumerate(ms)
            for x,w in linkopts(m,path)]
    return fs,opts

@cache
def join(y,z):
    m0,_,r,_ = S[y]
    m1,l,_,_ = S[z]
    rr = [tuple(map(other,p)) for p in l]
    path = (3,)+(() if y or z else (16,17))+(other(1),)
    fs = tuple(cycle((a,path,b[::-1])) for a,b in it.product(r,rr))
    opts = []
    for i,a in enumerate(m0):
        for j,b in enumerate(m1):
            if (a>>2 & 1)!=(b & 1):
                continue
            m = a | vmask(other(k) for k in bits(b))
            for x,w in linkopts(m,path):
                opts.append((i,j,w-(b&1),tuple(tag(x,f) for f in fs)))
    return fs,opts

NEG = -1000000
def init(y):
    _,opts = cap(y,0)
    A = [NEG]*len(S[y][0])
    for i,w,_ in opts:
        A[i] = max(A[i],S[y][0][i].bit_count()+w-2)
    return y,tuple(A)

@cache
def advance(state,z):
    y,A = state
    _,opts = join(y,z)
    B = [NEG]*len(S[z][0])
    available = []
    for i,j,g,labels in opts:
        if A[i]!=NEG:
            v = A[i]+g+S[z][0][j].bit_count()-2
            B[j] = max(B[j],v)
            available.append((i,j,v,labels))
    return (z,tuple(B)),tuple((i,j,labels) for i,j,v,labels in available if v==B[j])

plain = set(init(y) for y in range(3))
q = deque(plain)
while q:
    s = q.popleft()
    for z in range(3):
        if not (s[0] and z):
            ns,_ = advance(s,z)
            if ns not in plain:
                plain.add(ns)
                q.append(ns)
print("reachable unmarked prefix states:",len(plain),flush=True)

@cache
def finishes(st):
    y,A = st
    out = []
    fs,opts = cap(y,1)
    assert max(A[i]+g for i,g,_ in opts)==3
    out.append((fs,tuple((i,labels) for i,g,labels in opts if A[i]+g==3)))
    for z,C in plain:
        if y and z:
            continue
        fs,opts = join(y,z)
        suffix = [C[k] for k in S[z][3]]
        assert max(A[i]+suffix[j]+g for i,j,g,_ in opts)==3
        out.append((fs,tuple((i,labels) for i,j,g,labels in opts
                             if A[i]+suffix[j]+g==3)))
    return tuple(out)

def paint(T,a,b):
    for i in bits(a):
        T[i] |= b
def packed(T):
    return sum(x<<(7*i) for i,x in enumerate(T))

raw = defaultdict(set)
for st in plain:
    for fs,opts in finishes(st):
        for i,j in it.product(range(len(fs)),repeat=2):
            T = [0]*7
            for _,labels in opts:
                paint(T,labels[i],labels[j])
            raw[len(set(fs[i])&set(fs[j]))].add(packed(T))

seeds = set()
for y in range(3):
    st = init(y)
    fs,opts = cap(y,0)
    for k,f in enumerate(fs):
        T = [0]*len(st[1])
        for i,w,labels in opts:
            if S[y][0][i].bit_count()+w-2==st[1][i]:
                T[i] |= labels[k]
        seeds.add((st,tuple(T),vmask(v for v in f if v<8)))
for st in plain:
    for z in range(3):
        if not (st[0] and z):
            ns,opts = advance(st,z)
            fs,_ = join(st[0],z)
            for k,f in enumerate(fs):
                T = [0]*len(ns[1])
                for i,j,labels in opts:
                    T[j] |= labels[k]
                seeds.add((ns,tuple(T),vmask(i for i in range(8) if other(i) in f)))

seen = set(seeds)
q = deque(seeds)
nt = 0
while q:
    st,tags,vertices = q.popleft()
    y = st[0]
    for fs,opts in finishes(st):
        for k,f in enumerate(fs):
            T = [0]*7
            for i,labels in opts:
                paint(T,tags[i],labels[k])
            raw[(vertices&vmask(f)).bit_count()].add(packed(T))
    for z in range(3):
        if not (y and z):
            ns,opts = advance(st,z)
            T = [0]*len(ns[1])
            for i,j,_ in opts:
                T[j] |= tags[i]
            nst = (ns,tuple(T),(vertices>>2)&1)
            nt += 1
            if nst not in seen:
                seen.add(nst)
                q.append(nst)
    assert len(seen)<15000
print("distinct initial marked states, reachable marked states, transitions:",
      len(seeds),len(seen),nt,flush=True)

D = [tuple((a+s*j)%7 for j in range(7)) for s in (1,-1) for a in range(7)]
perm = [[sum(((m>>v)&1)<<i for i,v in enumerate(p)) for m in range(128)] for p in D]
def rows(m):
    return [(m>>(7*i))&127 for i in range(7)]
@cache
def orbit(m):
    r = rows(m)
    return frozenset(packed([v[j] for j in p]) for col in perm
                     for v in [[col[x] for x in r]] for p in D)
def tr(m):
    return sum(1<<(7*j+i) for i,x in enumerate(rows(m)) for j in bits(x))
def minimum(seq):
    ks = []
    os = set()
    for m in sorted(set(seq),key=lambda m:(m.bit_count(),m)):
        if not any((o&m)==o for o in os):
            ks.append(m)
            os.update(orbit(m))
    return ks,os
def product(a,b):
    unions = [0]
    for x in rows(b):
        unions += [s|x for s in unions]
    return packed([unions[x] for x in rows(a)])

for d,ms in sorted(raw.items()):
    print("rim overlap, dihedral transfer classes, least support:",
          d,len({min(orbit(m)) for m in ms}),min(m.bit_count() for m in ms),flush=True)
for d in (0,1,2):
    seq = [w for o,ms in raw.items() if o<=d for m in ms for w in (m,tr(m))]
    A,O = minimum(seq)
    B,Q = minimum(product(a,b) for a in A for b in O)
    ring = lambda X,Y:min((x&y).bit_count() for x in X for y in Y)
    assert all(tr(m) in O for m in A) and all(tr(m) in Q for m in B)
    print("maximum overlap, primitive/half minimal classes, least signature pairs for "
          "2-,3-,4-block rings:",d,len(A),len(B),(ring(A,O),ring(A,Q),ring(B,Q)),flush=True)
    if d<=1:
        K,Z = A,O
        while True:
            K2,Z2 = minimum(list(K)+[product(a,b) for a in K for b in O])
            if Z2==Z:
                break
            K,Z = K2,Z2
            assert len(K)<100
        assert all(tr(m) in Z for m in K)
        least = ring(K,Z)
        print("all finite path lengths, minimal classes/orientations, least common "
              "cut-signature pairs for any ring of at least two blocks:",
              len(K),len(Z),least,flush=True)
```
