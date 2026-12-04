```python
from functools import lru_cache
from hashlib import sha256
from itertools import groupby
from base64 import b85encode
from zlib import compress
from fractions import Fraction

D, F, B = 2**32, 2**48, 2**28
children, order, match, deleted, levels = [()], [0], [1], [1], {}

def forest(n, first=1):
    if not n:
        yield ()
        return
    for s in range(order[first] if first < len(order) else 1, n+1):
        if 0 < n-s < s:
            continue
        for i in range(max(first, levels[s].start), levels[s].stop):
            for tail in forest(n-s, i):
                yield (i,) + tail

def node(kids):
    p, e = 1, 0
    for a, b in kids:
        p, e = p*a, e*a + p*b
    return p+B*e, p

for s in range(1,17):
    start = len(order)
    for ch in forest(s-1):
        a,b = node((match[i], deleted[i]) for i in ch)
        order.append(s); children.append(ch); match.append(a); deleted.append(b)
    levels[s] = range(start,len(order))

@lru_cache(32768)
def coeff(m, scale):
    a, f = [], 1
    while m:
        a.append((m % B)*f)
        m //= B
        f *= -scale**2
    return tuple(a)

def evalat(c, y):
    p = 0
    for v in c:
        p = p*y+v
    return p

def above(m, t, scale):
    # Taylor coefficients at (t/scale)^2, from constant to leading.
    y, row = t*t, list(coeff(m, scale))
    prev = changes = 0
    while row:
        v = 0
        for k,a in enumerate(row):
            v = v*y+a
            row[k] = v
        row.pop()
        if v:
            s = (v>0)-(v<0)
            changes += prev*s < 0
            prev = s
    return changes

@lru_cache(None)
def perron(m):
    if not above(m,2,1):
        return None
    # Return floor(D*rho); the only possible rational roots are integers.
    lo, hi = 2*D, 4*D
    while hi-lo>1:
        t = (lo+hi)//2
        if above(m,t,D) or (t%D == 0 and evalat(coeff(m,D),t*t)==0):
            lo = t
        else:
            hi = t
    return lo

def varint(x):
    out = bytearray()
    while x >= 128:
        out.append(128+(x%128)); x //= 128
    out.append(x)
    return out

packed, records = bytearray(), []
for n,d,w in ((25,7,368641),(25,6,368641),(26,7,184321),(26,6,184321)):
    rg = levels[n-d-4]
    bits = bytearray()
    for i in rg:
        b = perron(match[i])
        if b is None:
            bits.append(0)
            continue
        c = coeff(match[i]+B*deleted[i], D)
        t = b+w
        sig = evalat(c,t*t) >= 0
        assert sig or evalat(c,(t+1)**2) < 0
        bits.append(sig)
    runs, end = 0, 0
    for flag, xs in groupby(enumerate(bits),key=lambda p:p[1]):
        if not flag:
            continue
        a = next(xs)[0]
        length = 1+sum(1 for _ in xs)
        packed.extend(varint(a-end))
        packed.extend(varint(length))
        end = a+length
        runs += 1
    records.append((n,d,len(bits),sum(bits),runs,sha256(bits).hexdigest()))
print("Survivor records (n,d,number of IDs,number surviving,number of runs,hash):",records)
encoded = b85encode(compress(bytes(packed),9)).decode()
print("Zero-based within-order survivor runs, concatenated in record order.",
      "Each run encodes (number skipped since previous run, length) as unsigned LEB128.",
      "Reset position to zero at each new record. zlib + Base85 length:",len(encoded))
print(encoded)

leaf = (1,1)
cherry = node([leaf,leaf])
arm3 = node([node([leaf])])
def join_ends(left,right,dist,side_leaf_at_first=False):
    for pos in range(dist-1,0,-1):
        right = node([right,leaf] if pos==1 and side_leaf_at_first else [right])
    return left[0]*right[0]+B*left[1]*right[1]

for n,d,L,left,right,extra,floors,cupper in [
    (25,6,8,[leaf]*3+[cherry]*2,[leaf]*6,True,(755933174822523,755002740436896),24159197104),
    (26,6,9,[leaf]*3+[arm3]*2,[leaf]*4+[cherry],False,(726394757356202,725900794508434),12079596389),
    (25,7,6,[leaf]*4+[arm3]*2,[leaf]*5+[cherry],False,(774802474147049,771675128352286),24159197104),
    (26,7,7,[leaf]*4+[arm3]*2,[leaf]*5+[cherry],False,(773936386014260,772586197505718),12079596389)
]:
    m = join_ends(node(left),node(right),L,extra)
    a,b = floors
    counts = [above(m,t,F) for t in (a,a+1,b,b+1)]
    assert counts == [1,0,2,1]
    assert all(evalat(coeff(m,F),t*t) for t in (a,a+1,b,b+1))
    ratio = Fraction(a-b-1,cupper)
    print("Explicit winner n,d,side-to-side path length,positive-root polynomial",
          n,d,L,coeff(m,1),"counts",counts,
          "gap/comet strictly above",ratio.numerator*1000//ratio.denominator,"/1000")
```
