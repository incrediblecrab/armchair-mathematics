```python
from math import factorial, prod
from time import monotonic

try:
    from flint import fmpz_mat
except ImportError:
    fmpz_mat = None
try:
    from gmpy2 import mpz
except ImportError:
    mpz = int

def det(A):
    if fmpz_mat is not None:
        return int(fmpz_mat(A).det())
    A = [list(map(mpz, row)) for row in A]
    prev, sign = 1, 1
    while len(A) > 1:
        if not A[0][0]:
            j = next((j for j in range(1, len(A)) if A[j][0]), None)
            if j is None:
                return 0
            A[0], A[j] = A[j], A[0]
            sign = -sign
        pivot, *top = A[0]
        A = [[(pivot*y - row[0]*z)//prev for y, z in zip(row[1:], top)]
             for row in A[1:]]
        prev = pivot
    return int(sign*A[0][0])

def newton(values):
    f = 1
    while values:
        c, rem = divmod(values[0], f)
        assert rem == 0
        yield c
        values = [b-a for a, b in zip(values, values[1:])]
        f *= 1 + (getattr_dummy := 0) if False else 1
        # The next forward difference is divided by the next factorial.
        if f == 1 and 'order' not in locals():
            order = 0
        order += 1
        f *= order

def at_power_of_two(coeff, bits):
    v = 0
    for j in reversed(range(len(coeff))):
        v = (v << bits) - j*v + coeff[j]
    return v

start = monotonic()

def test(r, m, alternating):
    J = [m]
    for j in range(r-1):
        J.append(J[-1] + 2 + (j % 2 if alternating else 0))
    I = list(range(r))
    S = sum(I) + sum(J)
    N = I[-1] + J[-1]
    T = S-r
    bound = factorial(r)*(N+1)**S
    w = 8*(( (2*bound).bit_length()+7)//8)
    B = 1 << w
    xb = w*(S+1)
    ns = sorted({i+j for i in I for j in J})
    idx = [[ns.index(i+j) for j in J] for i in I]

    # Every entry has a factor x. G = det(P)/x^r at a=1 has total
    # (x,b)-degree <= T. Its i-th Newton coefficient in x therefore
    # has b-degree <= T-i; the triangular grid below suffices.
    columns = [[] for _ in range(T+1)]
    for b in range(T+1):
        if monotonic()-start > 265:
            print("TIME BUDGET: unfinished", (r, m, alternating), "b =", b, flush=True)
            return None
        values = []
        for x in range(T-b+1):
            if b == 0:
                q = [prod(range(x+1, x+n)) for n in ns]
            elif b == 1:
                q = [(x+n)**(n-1) for n in ns]
            else:
                q = [prod(range(x+n-1+b, x+n*b, b-1)) for n in ns]
            values.append(det([[q[h] for h in row] for row in idx]))
        for i, c in enumerate(newton(values)):
            columns[i].append(c)
    gx = [at_power_of_two(list(newton(col)), w) for col in columns]
    packed = at_power_of_two(gx, xb) << (r*xb)

    width = w//8
    slots = (S+1)**2
    raw = memoryview(packed.to_bytes(slots*width+1, "little", signed=True))
    carry = offset = pos = zero = neg = holes = checksum = 0
    active = []
    first_negative = None
    smallest = None
    sample_k = (r+sum(J))//2
    delta = prod(v-u for i,u in enumerate(J) for v in J[i+1:])

    # At b=0, factor (x) rising j out of column j. The remaining
    # determinant of monic polynomials (x+j) rising i is Delta(J).
    edge = [delta]
    for j in J:
        for h in range(j):
            edge = [h*c + d for c,d in zip(edge+[0], [0]+edge)]

    for k in range(S+1):
        layer = []
        for p in range(S+1):
            c = int.from_bytes(raw[offset:offset+width], "little") + carry
            offset += width
            carry = int(c >= B//2)
            c -= carry*B
            assert abs(c) <= bound
            if p > S-k:
                assert c == 0
                continue
            layer.append(c)
            if c > 0:
                pos += 1
                if smallest is None or c < smallest[0]:
                    smallest = (c, k, S-k-p, p)
            elif c == 0:
                zero += 1
            else:
                neg += 1
                if first_negative is None:
                    first_negative = (k, S-k-p, p, c)
        assert layer == layer[::-1]
        assert layer[0] == (edge[k] if k < len(edge) else 0)
        if any(layer):
            active.append(k)
            holes += layer.count(0)
        if k == sample_k:
            p = (S-k)//2
            sample = (k, S-k-p, p, layer[p])
        v = 0
        for c in reversed(layer):
            v = 3*v+c
        checksum += v << k
    assert int.from_bytes(raw[-1:], "little", signed=True) + carry == 0
    direct = {n: 2*prod(2+h+3*(n-h) for h in range(1,n)) for n in ns}
    assert checksum == det([[direct[i+j] for j in J] for i in I])
    assert pos+zero+neg == (S+1)*(S+2)//2
    print(dict(r=r, J=J, N=N, S=S, radix_bits=w, positive=pos, zero=zero,
               negative=neg, first_negative=first_negative, smallest_positive=smallest,
               active_k=(min(active), max(active)), missing_k=max(active)-min(active)+1-len(active),
               zeros_in_active_layers=holes, interior_k_a_b_value=sample), flush=True)
    return neg == 0

def run():
    for alternating in (False, True):
        for r in (8, 10):
            for m in (9, 17):
                if test(r, m, alternating) is not True:
                    return
    print("ALL EIGHT COMPLETE", flush=True)

run()
```
