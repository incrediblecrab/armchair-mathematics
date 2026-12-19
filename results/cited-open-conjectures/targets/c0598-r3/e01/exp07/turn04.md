```python
from itertools import combinations, product
from collections import defaultdict

def distances(rows):
    return [(i, j, sum(x != y for x,y in zip(rows[i],rows[j])))
            for i,j in combinations(range(len(rows)),2)]

def check(rows,D):
    assert all(h > 0 and ((h in D) == (j == i+1)) for i,j,h in distances(rows))

def down(k,a):
    # All pairs differ in all a+1 columns, except that consecutive pairs
    # agree once, in the first or the second column according to parity.
    return [(i//2,(i+1)//2)+(i,)*(a-1) for i in range(k)]

def far(k):
    if k==5:
        return [(0,0),(1,1),(0,2),(1,0),(0,1)]
    if k==6:
        return [tuple(map(int,s)) for s in ("000","111","002","110","021","100")]
    # First column covers same-parity nonedges. Odd vertices form the
    # smaller parity class. Their columns cover all opposite-parity nonedges.
    odd = range(1,k,2)
    return [(i%2,) + tuple(0 if i==j or (i%2==0 and abs(i-j)>1)
                            else (1 if i%2 else 2) for j in odd)
            for i in range(k)]

for k in range(5,41):
    R=far(k)
    t0=len(R[0])
    assert t0<=k-3 and max(map(max,R))<=2
    for t in (t0,t0+1,t0+9):
        S=[r+(r[0],)*(t-t0)+(0,0) for r in R]
        check(S,set(range(t,t+3)))
    for a in range(1,21):
        R=down(k,a)
        assert max(map(max,R))<k
        assert all(h==a+(j>i+1) for i,j,h in distances(R))
print("Verified universal down-step and first-distance templates, k=5..40.")
for d in range(1,6):
    for t in range(1,d+1):
        # t+1 distinct constant prefixes: a word has at most t distinct
        # letters among its first t coordinates, hence misses one prefix.
        assert all(any(all(x!=a for x in w) for a in range(t+1))
                   for w in product(range(t+2),repeat=t))
print("Suffix dominating certificate verified; bound t+1 independent of d.")

# Minimal-length ternary TWO-distance witnesses found using a cycle's
# column orbits, plus explicit equidistant padding blocks, on 8 path labels.
k=8
def cyclic_blocks(n):
    types={}
    for w in product(range(3),repeat=n):
        if w[0]!=0: continue
        orb={w[i:]+w[:i] for i in range(n)}
        cols=sorted(orb)
        ds=tuple(sum(col[0]!=col[i] for col in cols) for i in range(1,n//2+1))
        if not any(ds): continue
        if ds not in types or len(cols)<len(types[ds]):
            types[ds]=cols
    return types

templates={}
def record(cols):
    rows=list(zip(*cols))[:k]
    ds=distances(rows)
    b=next(h for i,j,h in ds if j>i+1)
    if all(h==b-(j==i+1) for i,j,h in ds) and (b not in templates or len(cols)<len(templates[b])):
        assert len(rows)==k and all(max(c)<3 for c in cols)
        templates[b]=cols

# One column per index of the length-2 support of a path vertex.
record([tuple(1 if i==j else 2 if i+1==j else 0 for i in range(k)) for j in range(k+1)])
for n in (9,10):
    T=cyclic_blocks(n)
    # A cycle minus its last vertex (or two) induces the required path.
    for a,A in T.items():
        record([c[:k] for c in A])
        for b,B in T.items():
            ds=tuple(x+y for x,y in zip(a,b))
            if all(v==ds[0]+1 for v in ds[1:]):
                record([c[:k] for c in A+B])
print("cyclic/sparse primitive witnesses (b,dimension)",sorted((b,len(C)) for b,C in templates.items()))

aff=[tuple((i//3+m*(i%3))%3 for i in range(k)) for m in range(3)]+[tuple(i%3 for i in range(k))]
binary=[tuple((i&j).bit_count()%2 for i in range(k)) for j in range(1,8)]
private=[tuple(int(i==j) for i in range(k)) for j in range(k)]
for B,inc in ((aff,3),(binary,4),(private,2)):
    assert all(h==inc for i,j,h in distances(list(zip(*B))))
for b in range(1,100):
    if b in templates:
        for B in (aff,binary,private):
            record(templates[b]+B)
for b in range(4,17):
    if b in templates:
        print("b",b,"length",len(templates[b]),"rows",["".join(map(str,r)) for r in zip(*templates[b])])
assert all(b in templates for b in range(6,100))

# For all d at and beyond cutoff, force D to contain [5,h] if it is
# P8-free and D intersects [6]. The six-dimensional path screen implies
# 5 in D, then each two-distance certificate forces the next distance.
# Dominate by three constant words and one balanced word: if the closest
# constant is within 4 moves in Hamming distance, use the balanced word.
base={r:min((len(templates[b])-4*(b//3),b) for b in range(6,25) if b%3==r)
      for r in range(3)}
def length(b):
    B=base[b%3][1]
    if b<B: return len(templates[b])
    return len(templates[B])+4*((b-B)//3)
def works(d):
    h=(2*d+2)//3+4
    return ((2*d)//3-4>=5 and all(length(b)<=d for b in range(6,h+1)))
print("best affine seeds by residue",base)
bad=[d for d in range(6,601) if not works(d)]
bound=max(bad)+1
# Raising d by 12 raises h by 8; raising it by 36 raises h by 24,
# whose cost is 32 columns. New b below the seed threshold are covered.
assert all(works(d) and (2*d+2)//3+4>=24+max(b for _,b in base.values())
           for d in range(max(bound,100),max(bound,100)+36))
print("large-d ternary domination starts at",bound,
      "finite failures",bad,flush=True)
```
