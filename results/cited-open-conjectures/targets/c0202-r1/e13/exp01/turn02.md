```python
import numpy as np

def gray(r):
    return r ^ (r >> 1)

def rank(x):
    s = 1
    while s < x.bit_length():
        x ^= x >> s
        s <<= 1
    return x

def rotate_rank(r, d):
    # Prefix parities shift left, complemented if the deleted bit was 1.
    # The last parity, being the total weight parity, is unchanged.
    m = (1 << d) - 1
    return (((r << 1) & m) ^ ((r >> (d-1)) * (m-1))) | (r & 1)

# Exact open-interval test specialized to the observed flip.
# Let V be U with bit d-1 flipped, X=UU, Y=UV, a=Y U^(k-2), b=U^k.
# When rk(V)=rk(U)+1, the 2d-bit prefix ranks of Y and X are consecutive,
# in that order. Write H=Y U^infinity and G=U^infinity. If a canonical c
# lies strictly between a and b, every rotation of c^infinity exceeds H,
# while c^infinity itself is below G (both comparisons decided within n).
# Any rotation in (H,G) must start with X or Y. Removing X keeps the tail
# below G by even parity; removing Y does so by odd parity and comparison
# with H. Thus every stride-2d rotation is in (H,G) and starts with U.
# Since k is odd, this forces every aligned d-block to be U: contradiction.
#
# It remains to check the endpoints. Every unaligned d-window of a is a
# nontrivial rotation of U or V, according as it misses or includes the
# unique flip. If all such windows exceed U, they cannot beat a. At aligned
# starts the prefixes V and UU also beat UV; only a itself starts with UV.

def endpoints(r,d,k):
    n = d*k
    u = gray(r)
    v = gray(r+1)
    b = u * (((1 << n)-1) // ((1 << d)-1))
    a = b ^ (1 << (n-(2*d-1)))
    assert (u^v) == 2 and a >> (n-2*d) == (u << d | v)
    assert rank((u << d) | v)+1 == rank((u << d) | u)
    return a,b,rank(a),rank(b)

primitive_odd = {}
for d in range(1,25):
    primitive_odd[d] = (1 << (d-1)) - sum(
        primitive_odd[e] for e in range(1,d) if d%e == 0 and (d//e)%2)

widest = None
total = 0
for d in range(8,25):
    nr = 0
    largest_r = -1
    for start in range(1,1 << (d-1),1 << 18):
        rs = np.arange(start,min(start+(1 << 18),1 << (d-1)),2,dtype=np.uint32)
        z = rs.copy()
        ok = np.ones(rs.shape,dtype=bool)
        for j in range(1,d):
            z = rotate_rank(z,d)
            ok &= z > rs
        us = rs[ok]
        if not len(us):
            continue
        assert np.all((us & 3) == 1)
        vs = us+1
        z = vs.copy()
        for j in range(1,d):
            z = rotate_rank(z,d)
            bad = np.flatnonzero(z <= us)
            if len(bad):
                i = int(bad[0])
                print("ENDPOINT OBSTRUCTION",d,int(us[i]),j,int(z[i]),flush=True)
                raise SystemExit
        nr += len(us)
        largest_r = int(us[-1])
    assert nr*d == primitive_odd[d]
    ks = [k for k in (3,5,7) if d*k >= 40]
    total += nr*len(ks)
    for k in ks:
        # B-A=1+2*rk(U^(k-2)), increasing in rk(U) at fixed d,k.
        a,b,A,B = endpoints(largest_r,d,k)
        item = (B-A,d,k,largest_r,a,b,A,B)
        if widest is None or item[0] > widest[0]:
            widest = item
    print("d, primitive roots, exponents, empty open intervals:",d,nr,ks,nr*len(ks),flush=True)

gap,d,k,r,a,b,A,B = widest
n = d*k
print("TOTAL",total)
print("WIDEST",dict(d=d,k=k,U=format(gray(r),f"0{d}b"),n=n,
                    A=A,B=B,gap=gap,flip=2*d-1,
                    a=format(a,f"0{n}b"),b=format(b,f"0{n}b")))
```
