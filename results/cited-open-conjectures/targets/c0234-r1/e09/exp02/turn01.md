```python
# F_8 = F_2[t]/(t^3+t+1). Pack the coefficient of s^j in bits 3j..3j+2.
def fm(x, y):
    p = 0
    while y:
        if y & 1:
            p ^= x
        y >>= 1
        x <<= 1
        if x & 8:
            x ^= 11
    return p

M = [[fm(x, y) for y in range(8)] for x in range(8)]
inv = [0] + [M[x].index(1) for x in range(1, 8)]
S = []
for c in range(8):
    row = [0] * 4096
    for p in range(1, 4096):
        row[p] = M[c][p & 7] ^ (row[p >> 3] << 3)
    S.append(row)

def scale(c, p):
    row = S[c]
    return row[p & 4095] ^ (row[p >> 12] << 12)

def peel(a, b, e, d):
    # Matrix [[a,zb],[ze,d]], s=z^2. Undo the rightmost shear.
    rev = []
    for n in range(13, 0, -1):
        m = n // 2
        if n & 1:
            x, y = b >> (3*m), a >> (3*m)
        else:
            x, y = a >> (3*m), b >> (3*m-3)
        if not (x and y):
            return None
        h = M[x][inv[y]]
        rev.append(h)
        if n & 1:
            b ^= scale(h, a)
            d ^= scale(h, e) << 3
        else:
            a ^= scale(h, b) << 3
            e ^= scale(h, d)
    return rev[::-1] if (a, b, e, d) == (1, 0, 0, 1) else None

def replay(h):
    l, r = [0]*23, [0]*23
    vertices = []
    for t, delta in enumerate(h+h):
        moving, fixed = (l, r) if t % 2 == 0 else (r, l)
        moving[0] ^= delta
        for i in range(2, 23):
            rhs = M[r[0]][l[i-2]] if i % 4 >= 2 else M[l[0]][r[i-2]]
            moving[i] = fixed[i] ^ rhs
            if moving is l and i == 2:
                l[1] = l[2]
        vertices.append(tuple(moving))
    assert not any(l+r)
    distinct = len({(i % 2, v) for i, v in enumerate(vertices)})
    zeros = 0
    for i, v in enumerate(vertices):
        w = vertices[(i+1) % 26]
        L, R = (v, w) if i % 2 == 0 else (w, v)
        assert L[1] == L[2] and R[1] == 0
        for j in range(2, 23):
            rhs = M[R[0]][L[j-2]] if j % 4 >= 2 else M[L[0]][R[j-2]]
            zeros += (L[j] ^ R[j] ^ rhs) == 0
    assert distinct == 26 and zeros == 546
    return {"final_edge": "both zero", "distinct": distinct, "zero_residuals": zeros}

def coeffs(p, n):
    return [(p >> (3*i)) & 7 for i in range(n)]

def search():
    N = 1 << 18
    totals = [0, 0, 0, 0]  # moduli, solvable moduli, solution classes, full peels
    by_lead = []
    first = None
    for lead in range(1, 8):
        counts = [0, 0, 0, 0]
        for interior in range(1 << 15):
            a = (lead << 18) | (interior << 3) | 1
            counts[0] += 1
            sa = [scale(c, a) for c in range(8)]
            red = [sa[M[c][inv[lead]]] for c in range(8)]

            # Invert s thirteen times: adding v(0)*a makes v divisible by s.
            target = 1
            for _ in range(13):
                target = (target ^ sa[target & 7]) >> 3

            # Binary column elimination for y -> y^2+y mod a.
            # High 18 bits: image. Low 18 bits: a corresponding preimage.
            piv = [0]*36
            kernel = []
            p = 1
            for j in range(6):
                for k, c in enumerate((1, 2, 4)):
                    bit = 1 << (3*j+k)
                    image = scale(M[c][c], p) ^ bit
                    w = (image << 18) | bit
                    while w >= N:
                        pos = w.bit_length()-1
                        if not piv[pos]:
                            piv[pos] = w
                            break
                        w ^= piv[pos]
                    else:
                        kernel.append(w)
                for _ in range(2):
                    p = (p << 3) ^ red[p >> 15]

            w = target << 18
            while w >= N and piv[w.bit_length()-1]:
                w ^= piv[w.bit_length()-1]
            if w >= N:
                continue
            counts[1] += 1
            ys = [w]
            for u in kernel:
                ys += [v ^ u for v in ys]
            counts[2] += len(ys)

            for y in ys:
                e = y
                for _ in range(6):
                    e = (e << 3) ^ red[e >> 15]
                b = N ^ e
                rem, shift, v = 1, 3, e
                while v:
                    rem ^= scale(v & 7, b) << shift
                    v >>= 3
                    shift += 3
                d = 0
                for j in range(6, -1, -1):
                    c = M[rem >> (18+3*j)][inv[lead]]
                    rem ^= sa[c] << (3*j)
                    d |= c << (3*j)
                assert rem == 0
                h = peel(a, b, e, d)
                if h is not None:
                    counts[3] += 1
                    if first is None:
                        first = {"a": coeffs(a, 7), "y": coeffs(y, 6),
                                 "e": coeffs(e, 6), "b": coeffs(b, 7),
                                 "d": coeffs(d, 7), "half": h, "replay": replay(h)}
                        print("first witness (coefficients low to high):", first, flush=True)
        by_lead.append(counts)
        totals = [x+y for x, y in zip(totals, counts)]
    print("counts by leading coefficient 1..7:", by_lead)
    print("moduli, solvable, classes, complete peelings:", totals)
    assert totals[:3] == [229376, 50714, 186466]

search()
```
