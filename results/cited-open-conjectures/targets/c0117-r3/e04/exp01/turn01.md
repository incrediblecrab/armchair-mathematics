```python
from math import comb, factorial, prod
from fractions import Fraction

R = 128

def G(v, a):
    return sum((-1)**(a-h) * comb(v, h)**2 * factorial(h)
               * comb(2*v-2*h-1, a-h) for h in range(a+1))

# Published rows, in descending degree, through the stable boundary.
paper = [
    [1], [1,1], [1,4], [1,9,13], [1,16,61], [1,25,181,381],
    [1,36,421,1821], [1,49,841,6105,17557], [1,64,1513,16465,83029],
    [1,81,2521,38281,296326,1100902], [1,100,3961,79861,874886,5122877],
    [1,121,5941,153341,2250887,18943343,87116283],
    [1,144,8581,275705,5213287,59367101,399080475],
    [1,169,12013,469925,11110464,164060352,1508071384,8312317976],
    [1,196,16381,766221,22128576,410474625,4927007100,37558353900],
    [1,225,21841,1203441,41662441,947236425,14353045401,143938455225,927716186325],
    [1,256,28561,1830561,74797417,2043822961,38094121561,484748595081,4142947526101],
    [1,289,36721,2708305,128922442,4166173834,93574631242,1470147102730,16029615164446,118504614869214],
]
for v, row in enumerate(paper, 1):
    for a, expected in enumerate(row):
        assert G(v, a) == expected, (v, a, G(v, a), expected)
print("Published stable entries matched:", sum(map(len, paper)), flush=True)

def partitions(n, cap):
    if not n:
        yield ()
    for k in range(min(n, cap), 0, -1):
        for tail in partitions(n-k, k):
            yield (k,) + tail

def hook_dimension(shape, fact):
    heights = [sum(w > j for w in shape) for j in range(shape[0])]
    hooks = prod(w-j + heights[j]-i-1
                 for i, w in enumerate(shape) for j in range(w))
    return fact // hooks

shapes = 0
for a in range(1, 37):
    fact = factorial(2*a)
    total = 0
    for mu in partitions(a, a):
        shapes += 1
        total += hook_dimension((a,) + mu, fact)**2
    assert total == G(2*a, a), (a, total, G(2*a, a))
print("Hook checks at v=2a: a=1..36; shapes:", shapes, "G_36(72):", total, flush=True)

# B_v=(1-z)^(2v-1) H_v(z/(1-z)^2). The recurrence of H_v gives
# B_(v+1)=p_v B_v-q_v B_(v-1), p_v=1+(2v-1)z+z^2, q_v=v^2 z^2.
def p(v, F):
    b = 2*v-1
    return [F[0], F[1]+b*F[0]] + [
        F[i]+b*F[i-1]+F[i-2] for i in range(2, R+1)]

def q(v, F):
    return [0, 0] + [v*v*x for x in F[:-2]]

def sub(A, B):
    return [x-y for x, y in zip(A, B)]

def conv(A, B, r):
    return sum(A[i]*B[r-i] for i in range(r+1))

B0, B1 = [1]*(R+1), [1, 0]+[1]*(R-1)
prevsq, cross, sq = (
    [conv(A, B, r) for r in range(R+1)]
    for A, B in ((B0,B0), (B0,B1), (B1,B1))
)
counts = [[0, 0, 0] for _ in range(2)]  # negative, zero, positive
boundary = [[0, 0, 0] for _ in range(2)]
smallest = [None, None]
relative = [None, None]
negatives = []
overlap = 0

for m in range(1, 2001):
    # At entry: prevsq=B_(m-1)^2, cross=B_(m-1)B_m, sq=B_m^2.
    wide = sub(p(m, cross), q(m, prevsq))           # B_(m-1) B_(m+1)
    nxtcross = sub(p(m, sq), q(m, cross))          # B_m B_(m+1)
    wider = sub(p(m+1, wide), q(m+1, cross))      # B_(m-1) B_(m+2)
    nxtsq = sub(p(m, nxtcross), q(m, wide))        # B_(m+1)^2
    hi = min(R, (m-1)//2)
    for gap, (pos, loss) in enumerate(((wide, sq), (wider, nxtcross))):
        n = m+gap
        if n <= 200:
            for r in range(1, hi+1):
                assert pos[r] > loss[r], ("census overlap", m, n, r)
                overlap += 1
        if m < 201:
            continue
        for r in range(17, hi+1):
            D = pos[r]-loss[r]
            sign = 1 + (D > 0) - (D < 0)
            counts[gap][sign] += 1
            if m == 2*r+1:
                boundary[gap][sign] += 1
            if D < 0 and len(negatives) < 5:
                negatives.append((m,n,m+n-r,r,D))
            if smallest[gap] is None or D < smallest[gap][0]:
                smallest[gap] = (D,m,n,r)
            old = relative[gap]
            assert loss[r] > 0
            if old is None or D*old[1] < old[0]*loss[r]:
                relative[gap] = (D,loss[r],m,n,r)
        if m in (201,257,2000):
            rows = {v: [G(v,a) for a in range(hi+1)]
                    for v in {m-1,m,n,n+1}}
            for r in (17, hi):
                assert conv(rows[m-1], rows[n+1], r) == pos[r]
                assert conv(rows[m], rows[n], r) == loss[r]
            if m == 257 and gap == 0:
                print("Boundary sample (m,n,r,D):", m,n,hi,pos[hi]-loss[hi], flush=True)
    prevsq, cross, sq = sq, nxtcross, nxtsq

print("Stable near-diagonal overlap with census, strictly positive:", overlap)
for gap in range(2):
    D, loss, m, n, r = relative[gap]
    print("gap",gap,"counts [-,0,+]",counts[gap],"boundary counts",boundary[gap])
    print("minimum absolute coefficient (signed D,m,n,r):",smallest[gap])
    print("minimum relative margin (m,n,r,D/loss):",m,n,r,Fraction(D,loss))
print("Negative full coefficients requiring independent verification:", negatives)
```
