```python
import numpy as np

def minr(r, n):
    # Rotate the word through its rank digits: remove its initial parity
    # from the next n-1 digits and preserve the final (weight) parity.
    r = np.asarray(r, dtype=np.uint64)
    best = r.copy()
    mask = (1 << n) - 2
    for _ in range(1, n):
        r = (((r << 1) & mask) ^ ((r >> (n-1)) * mask)) | (r & 1)
        best = np.minimum(best, r)
    return best

def ungray(x, n):
    x = x.copy()
    k = 1
    while k < n:
        x ^= x >> k
        k *= 2
    return x

def upper_counts(R, n):
    # Nonconstant necklaces with minimum >= R, for canonical R and prime n.
    # States are proper prefixes of g(R); reject a smaller rank mismatch at
    # any active suffix. For a cyclic word the accepting state at each position
    # is uniquely determined by the last n-1 bits, so trace(A^n) counts words.
    B = len(R)
    ids = np.arange(B)
    w = R ^ (R >> 1)
    trans = np.empty((n, B, 2), dtype=np.intp)
    border = np.zeros(B, dtype=np.intp)
    P = np.zeros((n+1, B, n+1), dtype=np.uint64)
    P[0, :, 0] = 1
    for i in range(n):
        b = ((w >> (n-1-i)) & 1).astype(np.intp)
        rb = (R >> (n-1-i)) & 1
        same = trans[border, ids, b] if i else np.zeros(B, dtype=np.intp)
        opp = trans[border, ids, 1-b] if i else np.zeros(B, dtype=np.intp)
        assert np.all(same >= 0)  # a proper suffix cannot reject a canonical prefix
        opp = np.where(rb == 1, -1, opp)
        trans[i, ids, b] = same if i == n-1 else i+1
        trans[i, ids, 1-b] = opp
        border = same

        # P[k] = det(X I - leading k-by-k submatrix of A), ascending powers.
        # A is upper Hessenberg, with ones on its superdiagonal. Expanding
        # along row i gives P[i+1] = X P[i] - sum_{j<=i} A[i,j] P[j].
        row = P[i+1]
        row[:, 1:i+2] = P[i, :, :i+1]
        ok = ids[opp >= 0]
        row[ok, :i+1] -= P[opp[ok], ok, :i+1]
        if i == n-1:
            row[:, :i+1] -= P[same, ids, :i+1]

    # Newton identities modulo 2^64 suffice: the exact trace is <= 2^n.
    d = P[n, :, ::-1].T.copy()
    T = np.zeros_like(d)
    for k in range(1, n+1):
        T[k] = -(np.uint64(k)*d[k] +
                 (d[1:k] * T[k-1:0:-1]).sum(axis=0, dtype=np.uint64))
    tr = T[n]
    c = np.uint64(1) + (R == 0).astype(np.uint64)
    assert np.all(tr >= c) and np.all(tr <= (1 << n))
    assert np.all((tr-c) % n == 0)
    return (tr-c) // n

# Independent direct rotation and inverse-rank control.
def directmin(x, n):
    out = 1 << n
    for _ in range(n):
        t, y = 0, x
        while y:
            t ^= y
            y >>= 1
        out = min(out, t)
        x = ((x << 1) & ((1 << n)-1)) | (x >> (n-1))
    return out

for n in (7, 11):
    direct = [directmin(x, n) for x in range(1 << n)]
    X = np.arange(1 << n, dtype=np.uint64)
    assert np.array_equal(minr(ungray(X,n),n), direct)
    can = np.array(sorted(set(direct)), dtype=np.uint64)
    target = np.array([sum(int(z >= t) for z in can[1:-1]) for t in can])
    assert np.array_equal(upper_counts(can, n), target)
    print("prime control", n, "all", len(can), "canonical thresholds passed", flush=True)

for m in (17, 19):
    n = 3*m + 2
    t = np.arange(1 << m, dtype=np.uint64)
    base = t[minr(t, m) == t]
    a, b = base[:-1], base[1:]
    keep = b-a > 1
    a, b = a[keep], b[keep]
    U, V = a ^ (a >> 1), b ^ (b >> 1)
    flip = U ^ V
    assert np.all(flip > 0) and np.all((flip & (flip-1)) == 0)
    s = np.tile(np.arange(4, dtype=np.uint64), len(a))
    def anchor(Y):
        triple = ((((U << m) | Y) << m) | Y)
        x = (np.repeat(triple, 4) << 2) | s
        return minr(ungray(x, n), n)
    A, B = anchor(U), anchor(V)
    R, inv = np.unique(np.concatenate((A,B)), return_inverse=True)
    H = np.concatenate([upper_counts(R[i:i+384], n) for i in range(0,len(R),384)])
    ha, hb = np.split(H[inv].astype(np.int64), 2)
    gap = np.abs(ha-hb)
    odd = np.flatnonzero(gap & 1)
    print("m,p,base minima,nonunit pairs,pairs touching constants,intervals,distinct anchors:",
          m,n,len(base),len(a),int(np.sum((a==0)|(b==base[-1]))),len(gap),len(R))
    print("odd separations:", len(odd), "min/max separation:", int(gap.min()), int(gap.max()),
          "sum of separations:", sum(map(int,gap)),
          "counts by separation mod 4:", np.bincount(gap%4,minlength=4).tolist())
    for i in ([int(odd[0])] if len(odd) else []) + [int(gap.argmax())]:
        j = i//4
        print("U,V,s:", format(int(U[j]),f"0{m}b"), format(int(V[j]),f"0{m}b"), format(i%4,"02b"),
              "base ranks:", int(a[j]), int(b[j]), "anchor ranks:", int(A[i]), int(B[i]),
              "nonconstant upper counts:", int(ha[i]), int(hb[i]), "separation:", int(gap[i]))
    print(flush=True)
```
