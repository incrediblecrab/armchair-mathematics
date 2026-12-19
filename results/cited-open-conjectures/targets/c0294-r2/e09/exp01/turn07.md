```python
from collections import Counter
from itertools import combinations, permutations, product
import numpy as np

# Test whether the order-three certificate needs an automorphism. In five
# triples, let every 3x3 cross block have constant row and column sums 1 or 2.
# Its minority arcs form an arbitrary permutation, not necessarily a cyclic
# shift. A splice in these five triples is already a 3-balanced host cycle.
E = list(combinations(range(5), 2))
ei = {e:k for k,e in enumerate(E)}
S = list(permutations(range(3)))
S5 = list(permutations(range(5)))
orders = list(permutations(range(4)))
tuples = list(product(range(3), repeat=4))
cols = list(product(S, repeat=4))
align = [tuple(sum(x*3**(3-k) for k,x in enumerate(row)) for row in zip(*z)) for z in cols]

# Bit (i,j) says the forward block has weight 2, not 1. Reduce these
# majority tournaments under class relabeling; do not identify global reversal.
def wt(b,i,j):
    return ((b >> ei[i,j]) & 1) if i<j else 1-wt(b,j,i)
todo = set(range(1024))
types = []
while todo:
    b = min(todo)
    orbit = {sum(wt(b,p[i],p[j]) << k for k,(i,j) in enumerate(E)) for p in S5}
    types.append((b,len(orbit)))
    todo -= orbit

# Independently relabel classes 1..4 to make all minority permutations on
# 0j the identity. The six remaining permutations range freely over S3.
N = 6**6
U = (1 << N)-1
nums = np.arange(N,dtype=np.int64)
perm = np.asarray(S,dtype=np.uint8)
def pack(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
special = {}
f = 0
for i,j in E:
    indices = ((nums//(6**f))%6) if i else None
    for a,c in product(range(3),repeat=2):
        m = (pack(perm[indices,a]==c) if i else U*int(a==c))
        special[3*i+a,3*j+c] = special[3*j+c,3*i+a] = m
    f += bool(i)
assert f == 6

def splice_mask(A,pc,needed):
    other = [i for i in range(5) if i!=pc]
    piv = [3*pc+i for i in range(3)]
    avail = [[],[],[]]
    for t in tuples:
        V = [3*i+j for i,j in zip(other,t)]
        acc = [0,0,0]
        for a,b,c,d in orders:
            x,y,z,w = V[a],V[b],V[c],V[d]
            path = A[x,y] & A[y,z] & A[z,w] & needed
            if not path:
                continue
            h = [path & A[u,x] & A[w,u] for u in piv]
            acc[0] |= h[0] & h[1]
            acc[1] |= h[1] & h[2]
            acc[2] |= h[2] & h[0]
        for v,m in zip(avail,acc):
            v.append(m)
    good = 0
    a,b,c = avail
    for i,j,k in align:
        good |= a[i] & b[j] & c[k]
        if good == needed:
            break
    return good

def direct(b,g,pc):
    mat = [[False]*15 for _ in range(15)]
    for i,j in E:
        p = S[(g//6**(ei[i,j]-4))%6] if i else S[0]
        for a,c in product(range(3),repeat=2):
            u,v = 3*i+a,3*j+c
            forward = (p[a]==c) ^ bool(wt(b,i,j))
            mat[u][v],mat[v][u] = forward,not forward
    pivot = [3*pc+i for i in range(3)]
    other = [i for i in range(5) if i!=pc]
    paths = [{},{},{}]
    for k,t in enumerate(tuples):
        V = [3*i+j for i,j in zip(other,t)]
        for p in permutations(V):
            if all(mat[u][v] for u,v in zip(p,p[1:])):
                for z in range(3):
                    if all(mat[u][p[0]] and mat[p[-1]][u] for u in (pivot[z],pivot[(z+1)%3])):
                        paths[z][k] = p
    for ix in align:
        if all(k in paths[z] for z,k in enumerate(ix)):
            cyc = [v for z,k in enumerate(ix) for v in (pivot[z],*paths[z][k])]
            assert len(set(cyc))==len(cyc)==15
            assert Counter(v//3 for v in cyc)==dict.fromkeys(range(5),3)
            assert all(mat[a][c] for a,c in zip(cyc,cyc[1:]+cyc[:1]))
            return cyc
    return None

stats = []
minbad = None
regularbad = 0
for b,mult in types:
    A = {(u,v): ((U ^ m) if wt(b,u//3,v//3) else m) for (u,v),m in special.items()}
    # A reverse arc is special for the same matched copies, but its majority
    # bit is complemented, so A is an orientation for every configuration.
    assert all((A[u,v]^A[v,u])==U for u,v in A)
    left = U
    for pc in range(5):
        left ^= splice_mask(A,pc,left)
        if not left:
            break
    deg = sorted(sum(wt(b,i,j) for j in range(5) if i!=j) for i in range(5))
    source_num = sum(2**d + 2**(4-d) for d in deg)
    count = left.bit_count()
    if count:
        g = (left & -left).bit_length()-1
        assert all(direct(b,g,pc) is None for pc in range(5))
        if minbad is None or minbad[0]>source_num:
            minbad = (source_num,b,g)
        if deg == [2]*5:
            regularbad += mult*count
    good = U ^ left
    if good:
        g = (good & -good).bit_length()-1
        assert any(direct(b,g,pc) is not None for pc in range(5))
    stats.append((b,mult,tuple(deg),source_num,count))
    print("base, multiplicity, majority degrees, source+sink numerator /81,",
          "splice-free normalized configurations /46656:",*stats[-1],flush=True)

total = 1024*N
bad = sum(m*z for b,m,d,s,z in stats)
print("All normalized 1-or-2 block hosts:",total,"no pivot splice:",bad,
      "regular among splice-free:",regularbad)
print("All labeled hosts before normalization:",total*6**4,
      "splice-free labeled hosts:",bad*6**4)
print("Minimum bad source+sink numerator /81, base, base-6 permutation code:",minbad)
```

