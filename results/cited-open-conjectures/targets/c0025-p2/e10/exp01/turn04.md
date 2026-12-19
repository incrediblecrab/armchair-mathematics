```python
from collections import deque
from fractions import Fraction
from math import lcm
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

N = 495766656000
I = np.arange(276, dtype=np.uint16)
poly = sum(1 << i for i in (0, 1, 5, 6, 7, 9, 11))
code = [0]
for j in range(12):
    code += [x ^ (poly << j) for x in code]
blocks = sorted(x for x in code if x.bit_count() == 7)
P = np.array([[1 - 2*((x >> j) & 1) for j in range(23)] for x in blocks],
             dtype=np.int16)
Q = np.ones((276, 276), dtype=np.int16)
Q[:23, 23:], Q[23:, :23], Q[23:, 23:] = P.T, P, (P @ P.T - 3)//4
np.fill_diagonal(Q, 5)

def extend(b):
    b = np.array(b)
    v = np.sign(Q[b[0], b])[:, None] * Q[b]
    lookup = {tuple(col*np.sign(col[0])): i for i, col in enumerate(v.T)}
    assert len(lookup) == 276
    return np.array([lookup[tuple(col*np.sign(col[0]))] for col in Q[:23].T],
                    dtype=np.uint16)

gs = [extend(b) for b in (
    [(i+1) % 23 for i in range(23)],
    [2*i % 23 for i in range(23)],
    [0,1,3,18,21,4,12,11,14,17,7,10,22,13,15,8,16,19,2,9,20,5,6],
    [23,0,180,26,258,35,27,47,242,52,128,45,269,44,189,91,184,141,225,82,168,218,253]
)]
letter = dict(zip("abcd", gs))
letter.update({k.upper(): np.argsort(v).astype(np.uint16) for k,v in list(letter.items())})
def word(w):
    a = I
    for ch in w:
        a = a[letter[ch]]
    return a
def powp(a, k):
    p = I
    while k:
        if k & 1: p = p[a]
        a = a[a]
        k //= 2
    return p
def order(a):
    s = set(range(276))
    o = 1
    while s:
        j = next(iter(s)); n = 0
        while j in s:
            s.remove(j); n += 1; j = int(a[j])
        o = lcm(o,n)
    return o

# IDs are exactly the order of the certified, disjoint classes in turn 3.
data = """
30 30 bdcadbbbaccddcaadcbadadd 1
24 24 cabdacbacadabbabdaa 1
24 24 acdbaccabdbcbcccbbcadbdabadbda 1
23 23 bccdababcabbbabadccaa 1
23 23 bacadda 1
22 22 ccbbccbcdc 1
22 22 abcdcdabadccdaabccbdcabaaaaca 1
21 21 cadabcdcbddbbbbaaadacdadbcadaa 1
20 20 dbadddcdabbaaabbbacca 1
20 20 cccdaaac 1
18 18 abcada 1
15 15 ccddbdbbbcabbc 1
15 30 ccbabddbdacbbbbdccdaad 1
14 14 adbdbbadcbacaadcbbadbbbbbbdda 1
12 36 bcddbbcbbbdcacaba 1
12 144 cabbbdcadcdaaacbbccaad 1
12 48 acdbaccabdbcbcccbbcadbdabadbda 2
11 22 dbaaaadabdaa 1
11 22 ddcdbdabbabdcccbccddccaa 1
10 60 dbadddcdabbaaabbbacca 2
10 20 daddcaaddddbdbdaba 1
9 81 ccbcbaaaacbaccddcdcdccaabaadcab 1
9 162 abcada 2
8 192 cabdacbacadabbabdaa 3
8 192 acdbaccabdbcbcccbbcadbdabadbda 3
8 32 cdcbdbadd 1
7 42 cadabcdcbddbbbbaaadacdadbcadaa 3
6 216 bcddbbcbbbdcacaba 2
6 1296 abcada 3
6 4320 acdbaccabdbcbcccbbcadbdabadbda 4
6 108 acbaddbdacdcadbcccbaccddda 1
6 72 cbadbacbbbbcbacbabcb 1
5 300 ccddbdbbbcabbc 3
5 1500 ccbabddbdacbbbbdccdaad 3
4 23040 dbadddcdabbaaabbbacca 5
4 1536 acdbaccabdbcbcccbbcadbdabadbda 6
3 29160 ccddbdbbbcabbc 5
3 349920 acdbaccabdbcbcccbbcadbdabadbda 8
3 4536 cadabcdcbddbbbbaaadacdadbcadaa 7
2 2903040 acdbaccabdbcbcccbbcadbdabadbda 12
2 190080 daddcaaddddbdbdaba 5
1 495766656000 a 23
"""
reps = []; cent = []
for row in data.strip().splitlines():
    o,c,w,k = row.split()
    r = powp(word(w),int(k))
    assert order(r) == int(o) and N % int(c) == 0
    reps.append(r); cent.append(int(c))
assert len(reps) == 42 and sum(N//c for c in cent) == N

# Permute a 276-bit subset in 35 small table lookups.
def tables(p):
    t = []
    for i in range(35):
        row = [0]*256
        for b in range(1,256):
            v = b & -b
            j = 8*i + v.bit_length()-1
            row[b] = row[b^v] | ((1 << int(p[j])) if j<276 else 0)
        t.append(row)
    return t
def image(x,t):
    return sum(row[b] for row,b in zip(t,x.to_bytes(35,"little")))
tabs = [tables(p) for p in gs]
def inverse(w):
    return w[::-1].swapcase()
def reduced(w):
    s = []
    for ch in w:
        if s and s[-1] == ch.swapcase(): s.pop()
        else: s.append(ch)
    return "".join(s)

def action(label, seed, expected_index):
    orb = [seed]
    ix = {seed:0}
    paths = [""]
    schreier = []
    for i,x in enumerate(orb):
        for ch,t in zip("abcd",tabs):
            y = image(x,t)
            j = ix.get(y)
            if j is None:
                j = len(orb); ix[y] = j; orb.append(y)
                paths.append(ch+paths[i])
                assert len(orb) <= expected_index, (label, "wrong seed", len(orb))
            elif len(schreier) < 600:
                w = reduced(inverse(paths[j])+ch+paths[i])
                if w and w not in schreier: schreier.append(w)
    assert len(orb) == expected_index, (label,len(orb))
    # Verify a short list of stabilizer generator words independently of the
    # class counts, using orbit-stabilizer as a stopping certificate.
    H = PermutationGroup([Permutation(list(range(276)))])
    chosen = []
    for w in sorted(schreier,key=lambda s:(len(s),s)):
        a = word(w)
        assert image(seed,tables(a)) == seed
        h = Permutation(a.tolist())
        if not H.contains(h):
            H = PermutationGroup(H.generators+[h]); chosen.append(w)
            if H.order()*len(orb) == N: break
    assert H.order()*len(orb) == N, (label,H.order(),len(orb))
    # Row j has one bit per coset, set iff its subset contains point j.
    raw = np.frombuffer(b"".join(x.to_bytes(35,"little") for x in orb),
                        dtype=np.uint8).reshape(len(orb),35)
    bitrows = np.unpackbits(raw,axis=1,bitorder="little")[:,:276].T
    packed = np.packbits(bitrows,axis=1,bitorder="little")
    lastmask = (1 << (len(orb)%8))-1 if len(orb)%8 else 255
    fix = []
    for g in reps:
        equal = np.bitwise_and.reduce(np.bitwise_not(packed ^ packed[g]),axis=0)
        equal[-1] &= lastmask
        fix.append(int(np.unpackbits(equal).sum()))
    assert fix[-1] == len(orb) and sum((N//c)*f for c,f in zip(cent,fix)) == N
    mass = [divmod(int(H.order())*f,c) for f,c in zip(fix,cent)]
    assert all(r == 0 for q,r in mass) and sum(q for q,r in mass) == H.order()
    omitted = [i+1 for i,f in enumerate(fix) if not f]
    D = sum(N//cent[i-1] for i in omitted)
    print(label, "index",len(orb),"H order",H.order(),"generator words",chosen,
          "\nomitted class IDs",omitted,"\nD",D,"delta",Fraction(D,N),
          "325D-89N",325*D-89*N,flush=True)

first = (1 << 23)-1
action("McL:2",1,276)
action("HS", first | sum(1 << (23+j) for j,x in enumerate(blocks) if x & 1),11178)
action("U4(3).2^2",3,37950)
action("M23",first,48600)
```
