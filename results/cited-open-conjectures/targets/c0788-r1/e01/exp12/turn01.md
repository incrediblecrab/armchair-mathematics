```python
from itertools import product
from functools import lru_cache
from math import gcd

# Exhaust the smallest parameter, allowing even the three step pairs to differ.
b, n = 3, 10
h = 2*b + 1
q = n*n
def pt(x, y):
    return (x % n)*n + y % n
neg = [pt(-(z//n), -(z % n)) for z in range(q)]
add = [[pt(x//n + y//n, x % n + y % n) for y in range(q)] for x in range(q)]

GL = []
for r, s, u, v in product(range(n), repeat=4):
    if gcd(r*v-s*u, n) == 1:
        GL.append(((r,s,u,v), [pt(r*(z//n)+s*(z%n), u*(z//n)+v*(z%n)) for z in range(q)]))

def contributions(L, k):
    lo = k*(k-1)//2
    return range(lo, lo+k*(L-k)+1)

def base_sums(d, e):
    S = d*b*(b+1)//2 + e*b*(b-1)//2
    out = []
    for k in range(4):
        vals = set()
        for i in range(min(k,b+1)+1):
            j = k-i
            if j <= b:
                for t in contributions(b+1,i):
                    for w in contributions(b,j):
                        vals.add(pt(d*t + 3*S*j + e*w, i+2*j))
        out.append(tuple(sorted(vals)))
    return tuple(out)

atoms, meta, index, reps = [], [], {}, []
for d,e in product(range(n), repeat=2):
    if n//gcd(n,d) < b+1 or n//gcd(n,e) < b:
        continue
    base = base_sums(d,e)
    if base[1] in index:
        continue
    assert len(base[1]) == h and sum(z//n for z in base[1])%n == sum(z%n for z in base[1])%n == 0
    for M,perm in GL:
        key = tuple(sorted(perm[z] for z in base[1]))
        if key not in index:
            index[key] = len(atoms)
            atoms.append((base[0], key, tuple(perm[z] for z in base[2]), tuple(perm[z] for z in base[3])))
            meta.append((d,e,M))
    reps.append(index[base[1]])

N = len(atoms)
print("n, |GL|, distinct image sets, first-atom orbits:", n,len(GL),N,len(reps),flush=True)
# I[k][z] encodes all atoms attaining sum z with k elements.
raw = [[bytearray((N+7)//8) for z in range(q)] for k in range(4)]
for i,A in enumerate(atoms):
    byt, bit = i//8, 1 << (i%8)
    for k in (1,2,3):
        for z in A[k]:
            raw[k][z][byt] |= bit
I = [[int.from_bytes(bs,"little") for bs in row] for row in raw]
del raw
univ = (1<<N)-1
# A pair with a zero sum of size b can add the whole third atom.
# A pair with a zero sum of size b+1 has a zero-sum complement of size n
# within the pair. Also reject point intersections.
ban = [None,
       [I[1][z] | I[2][neg[z]] | I[3][neg[z]] for z in range(q)],
       [I[1][neg[z]] | I[2][neg[z]] for z in range(q)],
       [I[1][neg[z]] for z in range(q)]]
@lru_cache(maxsize=512)
def neighbors(i):
    bad = 0
    for k in (1,2,3):
        row = ban[k]
        for z in atoms[i][k]:
            bad |= row[z]
    return univ ^ bad

def sums(i,k):
    return atoms[i][k] if k <= 3 else tuple(neg[z] for z in atoms[i][h-k])

splits = [(3,3,4)] + [(k,l,n-k-l) for k in range(1,h) for l in range(1,h)
                      if 1 <= n-k-l < h and (k,l)!=(3,3)]
def remove_witnesses(c, i, j, k, l, m):
    # For each attainable pair sum z, the third atom must attain -z at
    # size m, equivalently z at size h-m since its total is zero.
    row = I[min(m,h-m)]
    target = {add[x][y] for x in sums(i,k) for y in sums(j,l)}
    for z in target:
        c &= ~row[neg[z] if m <= 3 else z]
        if not c:
            break
    return c

def check_count(points):
    dp = [[0]*q for _ in range(n+1)]
    dp[0][0] = 1
    for a,z in enumerate(points):
        for k in range(min(n,a+1),0,-1):
            for x,c in enumerate(dp[k-1]):
                dp[k][add[x][z]] += c
    return dp[n][0]

totals = [0,0,0,0]
example = None
for i in reps:
    good = neighbors(i)
    js = good
    stat = [good.bit_count(),0,0,0]
    while js:
        bit = js & -js
        j = bit.bit_length()-1
        js ^= bit
        c = js & neighbors(j)  # all remaining indices are greater than j
        if not c:
            continue
        stat[1] += c.bit_count()
        if example is None:
            v = (c & -c).bit_length()-1
            points = atoms[i][1] + atoms[j][1] + atoms[v][1]
            assert len(set(points)) == 2*n+1
            example = ([meta[t] for t in (i,j,v)], check_count(points))
        c = remove_witnesses(c,i,j,*splits[0])
        stat[2] += c.bit_count()
        for split in splits[1:]:
            if not c:
                break
            c = remove_witnesses(c,i,j,*split)
        stat[3] += c.bit_count()
        if c:
            v = (c & -c).bit_length()-1
            points = atoms[i][1]+atoms[j][1]+atoms[v][1]
            print("SURVIVOR", [meta[t] for t in (i,j,v)], [divmod(z,n) for z in points],
                  "distinct",len(set(points)),"exact n-subset count",check_count(points),flush=True)
            raise SystemExit
    totals = [x+y for x,y in zip(totals,stat)]
    print("first",meta[i][:2],"compatible mates / triangles / after (3,3,4) / after all:",*stat,flush=True)
print("TOTAL normalized counts",totals,"example parameters and exact zero-sum count",example)
```
