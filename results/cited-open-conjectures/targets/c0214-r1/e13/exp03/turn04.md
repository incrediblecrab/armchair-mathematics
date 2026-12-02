```python
from functools import cache
from fractions import Fraction
from math import comb, lcm

@cache
def C(n, r):
    if r < 0:
        return 0
    return (-1)**r * comb(r-n-1, r) if n < 0 else comb(n, r)

def bernoulli(vals):
    den = lcm(*range(1, len(vals)+1))
    num = 0
    for j in range(len(vals)):
        num += (-1)**j * vals[0] * (den//(j+1))
        vals = [b-a for a,b in zip(vals, vals[1:])]
    return Fraction(num, den)

def grouped(k, r, z):
    # r is the number of consecutive odd choices in mu, starting at {1,2}.
    # At t=0, fixed column j has only a unit in row j+1 and possibly
    # a 2 in row j+2 (exactly when mu[j] is odd), in zero-based indices.
    def columns(i, x):
        a = x+i-k-1
        return C(a,x)-C(a-z,x), C(a-1-z,x)-C(a-1,x)
    u, v = columns(0, 2*k+2)
    total = 0
    for h in range(r+1):
        x = 2*h+2 if h < r else 2*h+1
        w, y = columns(k+1-h, x)
        total += (-2)**h * (u*y-v*w)
    return (-1)**k * total

def intermediates(lam, mu):
    lo = mu+(1,)
    def visit(prefix, cap):
        i = len(prefix)
        if i == len(lo):
            yield prefix
        else:
            for v in range(lo[i], min(cap,lam[i])+1):
                yield from visit(prefix+(v,), v-1)
    return list(visit((),lam[0]))

def all_dets(seqs, fixed, t, lower):
    # For F reverse both rows and columns; for G take the transpose.
    # This leaves each determinant unchanged and makes its first rows sparse.
    n = len(fixed)
    rows = []
    for i, parts in enumerate(zip(*seqs)):
        table = {}
        for v in set(parts):
            diffs = [(v-f if lower else f-v) for f in fixed]
            a = [C(t-1+d+j-i, d) for j,d in enumerate(diffs)]
            table[v] = (sum(1<<j for j,b in enumerate(a) if b), a)
        rows.append(table)

    @cache
    def minor(seq, mask):
        if not seq:
            return 1
        nz, a = rows[n-len(seq)][seq[0]]
        avail = mask & nz
        tail = seq[1:]
        s = 0
        while avail:
            b = avail & -avail
            avail -= b
            term = a[b.bit_length()-1] * minor(tail, mask^b)
            s += -term if (mask & (b-1)).bit_count() & 1 else term
        return s

    values = [minor(seq, (1<<n)-1) for seq in seqs]
    minor.cache_clear()
    return values

# Literal per-nu product sum for the unique closest width-18 cut.
# Agreement at m+1 points is a polynomial identity, not a spot check.
k = 8
mu = tuple(range(15,0,-2))
lam = (18,17)+tuple(range(16,0,-2))
m = sum(lam)-sum(mu)
nus = intermediates(lam,mu)
assert len(nus) == 31520
fseqs = [nu[::-1] for nu in nus]
gseqs = [nu+(0,) for nu in nus]
vals = []
for z in range(m+1):
    f = all_dets(fseqs, (mu+(0,))[::-1], z, True)
    g = all_dets(gseqs, lam, -z, False)
    vals.append(sum(a*b for a,b in zip(f,g)))
    assert vals[-1] == grouped(k,k,z)
print("literal determinant products:",len(nus),"intermediates;",len(vals),
      "nodes; Bernoulli subtotal:",bernoulli(vals),flush=True)

for k in (8,9):
    target = Fraction(1,(2*k+3)*comb(2*k+2,k+1))
    ratios = [bernoulli([grouped(k,r,z) for z in range(5*k+4)])/target
              for r in range(k+1)]
    weights = [1<<(k-r-1) if r<k else 1 for r in range(k+1)]
    print("k",k,"subtotal / target by initial run length 0..k:",ratios,
          "class sizes:",weights,"strictly increasing:",
          all(a<b for a,b in zip(ratios,ratios[1:])),flush=True)
```
