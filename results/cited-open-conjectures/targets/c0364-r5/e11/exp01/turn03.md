```python
from collections import Counter
from functools import lru_cache
from heapq import heappush, heappop
from itertools import combinations

# Rebuild from definitions, without relying on files from another run.
# Compute generators in ALL output degrees, not merely through degree 16.
# x consists of the five gaps of lambda and x[r,j] = number of letters
# r in row j of the skew LR tableau (zero-based r <= j).
n = 5
ij = [(r,j) for r in range(n) for j in range(r,n)]
ix = {p:n+i for i,p in enumerate(ij)}
d = n+len(ij)
def cell(x,r,j):
    return x[ix[r,j]] if r<=j else 0

def straight(x):
    # The companion tableau has shape mu, with x[r,j] entries j in
    # row r. Its column-strictness is precisely the skew-word ballot rule.
    return [sum(cell(x,r,k) for k in range(j)) -
            sum(cell(x,r+1,k) for k in range(j+1))
            for r in range(n-1) for j in range(r+1,n)]

def skew_cut(x,j,r):
    # Horizontal-strip interlacing after inserting skew letters 0,...,r.
    return (x[j]+sum(cell(x,p,j) for p in range(r)) -
            sum(cell(x,p,j+1) for p in range(r+1)))

# Before the skew cuts, every straight tableau is the sum of its columns
# in row-count coordinates. Lambda gaps are independent unit generators.
initial = []
for i in range(n):
    x = [0]*d
    x[i] = 1
    initial.append(x)
for h in range(1,n+1):
    for col in combinations(range(n),h):
        x = [0]*d
        for r,j in enumerate(col):
            x[ix[r,j]] = 1
        initial.append(x)

W = 16
guardbit = 1 << (W-1)
def pack(seq):
    assert all(0<=a<guardbit for a in seq)
    return sum(a << (W*i) for i,a in enumerate(seq))

def coords(k):
    return [(k >> (W*i)) & (guardbit-1) for i in range(d)]

gens = [pack(x+straight(x)) for x in initial]
nf = d+len(straight(initial[0]))
steps = []
for j in range(n-1):
    for r in range(j+2):
        # Dual Hilbert-basis update. For opposite-side generators generate
        # their sum unless dominated on its side. Domination means that the
        # difference satisfies EVERY old inequality and the signed new cut.
        guard = sum(guardbit << (W*i) for i in range(nf))
        def leq(a,b):
            return (((b | guard)-a) & guard) == guard
        side = {-1:[],0:[],1:[]}
        queue = []
        seen = set(gens)
        def pair(u,v):
            a,f,w = u
            b,g,z = v
            k = a+b
            assert not (k & guard)
            if k not in seen:
                seen.add(k)
                heappush(queue,(w+z,k,f+g))
        for k in gens:
            x = coords(k)
            f = skew_cut(x,j,r)
            side[(f>0)-(f<0)].append((k,f,sum(x)))
        for u in side[1]:
            for v in side[-1]:
                pair(u,v)
        while queue:
            w,k,f = heappop(queue)
            sg = (f>0)-(f<0)
            if any(leq(a,k) for a,_,_ in side[0]):
                continue
            if sg and any(abs(g)<=abs(f) and leq(a,k) for a,g,_ in side[sg]):
                continue
            u = (k,f,w)
            side[sg].append(u)
            if sg:
                for v in side[-sg]:
                    pair(u,v)
        # Exact completion check. In a least-degree missing indecomposable,
        # choose a decomposition minimizing the sum of absolute cut values.
        # An opposite pair can now be replaced on one side, decreasing
        # that sum; if it was the whole element it is retained or reducible.
        for a,f,_ in side[1]:
            for b,g,_ in side[-1]:
                s = f+g
                sg = (s>0)-(s<0)
                assert any(leq(h,a+b) for h,_,_ in side[0]) or (
                    sg and any(abs(v)<=abs(s) and leq(h,a+b)
                               for h,v,_ in side[sg]))
        positive = side[0]+side[1]
        assert all(0<=f<guardbit for k,f,w in positive)
        gens = [k+(f << (W*nf)) for k,f,w in positive]
        nf += 1
        steps.append(len(gens))
print("Integer tableau-cone generators after each cut:",steps,flush=True)

def project(k):
    x = coords(k)
    a = tuple(sum(x[i:n]) for i in range(n))
    m = tuple(sum(cell(x,r,j) for j in range(r,n)) for r in range(n))
    v = tuple(a[j]+sum(cell(x,r,j) for r in range(j+1)) for j in range(n))
    return a+m+v

@lru_cache(None)
def lr(p,cap):
    a,m,v = p[:5],p[5:10],p[10:]
    if (min(p)<0 or any(z!=tuple(sorted(z,reverse=True)) for z in (a,m,v))
            or any(t>s for t,s in zip(a,v)) or sum(a)+sum(m)!=sum(v)):
        return 0
    cells = [(r,j) for r in range(n) for j in range(v[r]-1,a[r]-1,-1)]
    idx = {c:i for i,c in enumerate(cells)}
    spec = [(r,idx.get((r,j+1),-1),idx.get((r-1,j),-1)) for r,j in cells]
    val, cnt = [0]*len(spec),[0]*n
    found = 0
    def rec(i):
        nonlocal found
        if i==len(spec):
            found += 1
            return
        r,right,up = spec[i]
        for x in range(val[up]+1 if up>=0 else 0,
                       1+(min(r,val[right]) if right>=0 else r)):
            if cnt[x]>=m[x] or (x and cnt[x]==cnt[x-1]):
                continue
            cnt[x] += 1
            val[i] = x
            rec(i+1)
            cnt[x] -= 1
            if found>=cap:
                return
    rec(0)
    return found

proj = sorted(set(map(project,gens)),key=lambda p:(sum(p[10:]),p))
atoms = []
for p in proj:
    assert lr(p,1)==1
    if not any(lr(tuple(x-y for x,y in zip(p,q)),1) for q in atoms):
        atoms.append(p)
print("Projected boundaries:",len(proj),"indecomposable positive boundaries:",
      len(atoms),"by output size:",sorted(Counter(sum(p[10:]) for p in atoms).items()))
print("Complete atom catalog, packed as 15 little-endian 7-bit fields:",
      [sum(z << (7*i) for i,z in enumerate(p)) for p in atoms],flush=True)

def flag(p):
    q = p[10]
    return q,(p[:5],p[5:10],tuple(q-z for z in reversed(p[10:])))
def euler(f,g):
    p,A = f
    q,B = g
    return p*q+sum(x*(y-z) for a,b in zip(A,B)
                   for x,y,z in zip(a,b,(q,)+b[:-1]))
F = list(map(flag,atoms))
E = [[int(i==j)-euler(f,g) for j,g in enumerate(F)] for i,f in enumerate(F)]
assert all(a>=0 for row in E for a in row)
print("Atom (c capped at 4, Ext loops) histogram:",
      sorted(Counter((lr(p,4),E[i][i]) for i,p in enumerate(atoms)).items()))
print("Nonzero Ext arrow multiplicities:",
      sorted(Counter(a for row in E for a in row if a).items()),flush=True)
assert all(E[i][i]==0 for i in range(len(E)))

# Enumerate induced chordless cycles just once, from their least vertex.
# A directed multiedge is kept as ONE adjacency for chord detection,
# but all its arrows count for the scalar-multiplicity quotient dimension.
N = len(E)
out = [sum(1<<j for j,a in enumerate(row) if a) for row in E]
inc = [sum(1<<i for i in range(N) if E[i][j]) for j in range(N)]
def vertices(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b
cyc = Counter()
for s in range(N):
    root = 1<<s
    larger = ((1<<N)-1) ^ ((root<<1)-1)
    def walk(v,S):
        if out[v] & root:
            V = list(vertices(S))
            dim = 1-len(V)+sum(E[i][j] for i in V for j in V)
            cyc[len(V),dim] += 1
            return
        for w in vertices(out[v] & larger & ~S):
            if (inc[w] & (S ^ (1<<v))) or (out[w] & (S ^ root)):
                continue
            walk(w,S | (1<<w))
    walk(s,root)
print("Chordless stable-atom cycles (size,dimension):",sorted(cyc.items()))
```
