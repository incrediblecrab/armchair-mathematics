```python
from itertools import combinations, permutations
from collections import Counter
from math import gcd

L = bytes(range(11))
def tab(p):
    return bytes.maketrans(bytes(range(len(p))), bytes(p))

def mul(x, y):
    r = 0
    while y:
        if y & 1:
            r ^= x
        x = (x << 1) ^ (11 if x & 4 else 0)
        y >>= 1
    return r

inv = {x: next(y for y in range(1,8) if mul(x,y)==1) for x in range(1,8)}
inv.update({0:8, 8:0})
gens = [tab([0,1]+[2+f(x) for x in range(9)]) for f in (
    lambda x: x^1 if x<8 else 8,
    lambda x: mul(x,2) if x<8 else 8,
    inv.__getitem__,
    lambda x: mul(x,x) if x<8 else 8)]
H, stack = {L}, [L]
while stack:
    p = stack.pop()
    for tr in gens:
        q = p.translate(tr)
        if q not in H:
            H.add(q)
            stack.append(q)
K = [bytes((3**i*x+b)%11 for x in L) for i in range(5) for b in L]
D = len(H)*len(K)
assert D == 83160 and gcd(len(H),len(K)) == 1

tails, tid = [], {}
ht = [bytes(x-2 for x in h[2:]) for h in H]
for t in permutations(range(9)):
    t = bytes(t)
    if t not in tid:
        i = len(tails)
        tails.append(t)
        tr = tab(t)
        tid.update((h.translate(tr),i) for h in ht)
assert len(tails)==240 and len(tid)==362880

# H and K fix every extra letter. H also fixes 0,1. Normalize the
# first two free outputs on H-fixed inputs using the unique appropriate k.
norm = {}
for k in K:
    for v in (1,2):
        norm[k.index(0),k.index(v)] = tab(k)
assert len(norm)==110
def key(p):
    ext = bytes(range(11,len(p)))
    special = bytes([p[0],p[1]]) + p[11:]
    a,b = [x for x in special if x<11][:2]
    q = p.translate(norm[a,b])
    mark = q[:2]+q[11:]
    rest = sorted(q[2:11])
    ranks = bytes.maketrans(bytes(rest), bytes(range(9)))
    return mark, tid[q[2:11].translate(ranks)]

def even(p):
    return sum(a>b for a,b in combinations(p,2))%2==0
def rowkeys(p):
    out = []
    for a,b in combinations(range(len(p)),2):
        q = bytearray(p)
        q[a],q[b] = q[b],q[a]
        out.append(key(bytes(q)))
    return out

reps = []
for v in (1,2):
    tr = tab([x for x in L if x not in (0,v)])
    reps.extend(bytes([0,v])+t.translate(tr) for t in tails)
assert len(set(map(key,reps)))==480
singles = {}
for i,p in enumerate(reps):
    if even(p) and len(r := set(rowkeys(p)))==55:
        singles[i] = r
pairs = [(i,j) for i,j in combinations(singles,2) if singles[i].isdisjoint(singles[j])]
assert len(pairs)==8 and (26,410) in pairs
print("eight Fourier-admissible packet IDs:", pairs)

# Four shared pins: 12->12,...,15->15. First fifth pin 11->11;
# second fifth pin 0->11. The even input cycle b=(0 11 1) commutes
# with H, so both packets have literally the same embedded H and K.
def lift(p,n,second):
    q = bytearray(p+bytes(range(11,n)))
    if second:
        q[0],q[11],q[1] = q[11],q[1],q[0]
    assert even(q) and q[0 if second else 11]==11
    return bytes(q)

def packetrows(pair,n,second):
    rows = [r for i in pair for r in rowkeys(lift(reps[i],n,second))]
    assert len(set(rows))==len(rows)==n*(n-1)
    return set(rows)

# Each row key is one full H,K double coset of exactly D elements:
# the action is free by coprimality, and the transposition class is normal.
for n in (12,16):
    left = [packetrows(P,n,False) for P in pairs]
    right = [packetrows(P,n,True) for P in pairs]
    overlaps = [[len(x & y) for y in right] for x in left]
    good = [(i,j) for i in range(8) for j in range(8) if overlaps[i][j]==0]
    print("S",n,"common row-coset count histogram:", sorted(Counter(v for row in overlaps for v in row).items()))
    print("compatible index pairs (zero-based):",good)
    if n==12:
        first_overlaps = overlaps
    else:
        assert overlaps==first_overlaps
    if good:
        s = pairs.index((26,410))
        i,j = min(good, key=lambda ij:(ij[0]!=s,ij[1]!=s,ij))
        print("chosen packets:", pairs[i],pairs[j])
        for P,second in [(pairs[i],False),(pairs[j],True)]:
            print("embedded seeds:", [tuple(lift(reps[k],n,second)) for k in P])
        print("centers, distinct left transposition products, overlaps:",
              4*D,len(left[i]|right[j])*D,len(left[i]&right[j])*D)
    else:
        print("minimum common rows:",min(map(min,overlaps))*D,flush=True)
```
