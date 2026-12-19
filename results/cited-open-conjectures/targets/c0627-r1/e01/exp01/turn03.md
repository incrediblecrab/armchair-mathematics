```python
from math import comb
from random import Random

# Remove the two-axis-class restriction. Construct actual lower and upper
# multiplicities, then verify the length and every group coordinate directly.
def witness(q, r, deficits):
    A = [q-1-v for v in deficits[::2]]
    B = [q-1-v for v in deficits[1::2]]
    e = [2*(q-1)-a-b for a,b in zip(A,B)]
    assert sum(e) == 2*q-r-2
    coef = (r-2, 1) + (-1,)*(r-1)  # origin, all-ones point, axes
    i = max(range(r+1), key=e.__getitem__)
    j = min((h for h in range(r+1) if h != i), key=e.__getitem__)

    # Only i can have any missing difference residues. Find x feasible at
    # i and admitting both lifts at j; both coefficient maps are bijective.
    for x in range(1,q):
        u, v = coef[i]*x % q, coef[j]*x % q
        if (u <= A[i] or q-u <= B[i]) and q-B[j] <= v <= A[j]:
            break
    else:
        raise AssertionError(("no shared residue", q,r,A,B))
    d = []
    for c,a,b in zip(coef,A,B):
        u = c*x % q
        lifts = [v for v in (u,u-q) if -b <= v <= a]
        d.append(min(lifts, key=lambda v: abs(2*v-(a-b))))
    flip = (r*q-sum(d)) % (2*q) != 0
    if flip:
        d[j] += -q if d[j] >= 0 else q
    assert (r*q-sum(d)) % (2*q) == 0

    lo = [max(0,v) for v in d]
    hi = [max(0,-v) for v in d]
    need, parity = divmod(r*q-sum(lo)-sum(hi),2)
    assert parity == 0 and need >= 0
    for h in range(r+1):
        extra = min(need, A[h]-lo[h], B[h]-hi[h])
        assert extra >= 0
        lo[h] += extra
        hi[h] += extra
        need -= extra
    assert need == 0
    assert all(0 <= l <= a and 0 <= u <= b for l,u,a,b in zip(lo,hi,A,B))
    assert sum(lo)+sum(hi) == r*q and sum(hi) % q == 0
    assert all((lo[h]-hi[h]+lo[1]-hi[1]) % q == 0 for h in range(2,r+1))
    return int(e[i] >= q), int(flip), x

def compositions(t, n, cap, prefix=()):
    if n == 1:
        if t <= cap:
            yield prefix+(t,)
        return
    for a in range(max(0,t-(n-1)*cap), min(t,cap)+1):
        yield from compositions(t-a,n-1,cap,prefix+(a,))

for r in (5,7):
    q = 8
    E = 2*q-r-2
    n = 2*(r+1)
    count = narrow = flips = xmax = 0
    for v in compositions(E,n,q-1):
        a,b,x = witness(q,r,v)
        count += 1
        narrow += a
        flips += b
        xmax = max(x,xmax)
    expected = sum((-1)**j*comb(n,j)*comb(E-j*q+n-1,n-1)
                   for j in range(E//q+1))
    assert count == expected
    print(dict(q=q,r=r,all_labelled_cap_vectors=count,with_missing_residues=narrow,
               parity_flips=flips,largest_first_x=xmax,verified_witnesses=count),flush=True)

rng = Random(20261202)
for q in (16,32,64,128,256):
    count = narrow = flips = xmax = 0
    for r in sorted({5,7,q//2-1,q-1}):
        E, n = 2*q-r-2, 2*(r+1)
        for rep in range(200):
            v = [0]*n
            i = rng.randrange(r+1)
            e = rng.randint(q,E) if E >= q and rep % 2 == 0 else rng.randint(0,E)
            a = rng.randint(max(0,e-q+1), min(q-1,e))
            v[2*i:2*i+2] = [a,e-a]
            left = E-e
            slots = [j for j in range(n) if j//2 != i]
            rng.shuffle(slots)
            for k,j in enumerate(slots):
                a = rng.randint(max(0,left-(len(slots)-1-k)*(q-1)), min(q-1,left))
                v[j] = a
                left -= a
                if not left:
                    break
            assert left == 0
            a,b,x = witness(q,r,v)
            count += 1
            narrow += a
            flips += b
            xmax = max(x,xmax)
    print(dict(q=q,stress_cases=count,with_missing_residues=narrow,
               parity_flips=flips,largest_first_x=xmax,verified_witnesses=count),flush=True)
```
