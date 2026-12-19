```python
from functools import lru_cache
from random import Random
from time import monotonic

# F4: prioritize half-words consisting of runs of ones with selected
# boundary increments. Test many choices of boundary increments exactly
# in parallel; this sieve is only used to find positive intersections.
mul = ((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))

def certify(w):
    n = len(w)
    k = 2*n-4
    zero = ([0]*(k+1),[0]*(k+1))
    def step(e,left,d):
        l,r = e
        if left:
            x = l[0]^d
            l = [x,mul[r[0]][x]^r[2]]+[0]*(k-1)
        else:
            r = [r[0]^d,0]+[0]*(k-1)
        for i in range(2,k+1):
            rhs = mul[r[0]][l[i-2]] if i%4>=2 else mul[l[0]][r[i-2]]
            if left:
                l[i] = rhs^r[i]
            else:
                r[i] = rhs^l[i]
            assert l[i]^r[i]==rhs
        assert l[1]==l[2] and r[1]==0
        return l,r
    # In characteristic two, the joined word for w and reverse(w) is ww.
    a = b = zero
    for j in range(n):
        a = step(a,j%2==0,w[j])
        b = step(b,j%2!=0,w[n-1-j])
    assert a==b
    e,vertices = zero,set()
    for j in range(2*n):
        d = w[j%n]
        assert d in (1,2,3)
        vertices.add((j%2,bytes(e[1-j%2])))
        e = step(e,j%2==0,d)
    assert e==zero and len(vertices)==2*n
    return len(vertices)

# Let S(a)=[[aX,1],[1,0]], X=z+1/z, y=z^-2. Each boundary digit a
# contributes r=(a-1)/a; in F4, (a,r)=(1,0),(2,2),(3,3).
# In z^(-n)*tr(product S(w_i))/prod(w_i), the coefficient at y^j sums
# over subsets of runs of total length j. Each term is the product of r
# at transitions into and out of the subset. This follows by expanding
# S(a)=S(1)+(a-1)*X*E11 and X*(S(1)^(d-1))[0,0]=z^d+z^-d.
# Compare with (1+y)^n. A hit is always checked on both walks using (1).
@lru_cache(None)
def tables(m):
    num = 3**(m-1)
    allbits = (1<<num)-1
    factors = [(0,allbits)]
    for i in range(m-1):
        block = 3**i
        segment = (1<<block)-1
        repeat = allbits//((1<<(3*block))-1)
        factors.append(((segment<<(2*block))*repeat,
                        ((segment<<block)|(segment<<(2*block)))*repeat))
    lo,hi = [allbits],[0]
    for b,c in factors:
        ll,hh = [],[]
        for x,y in zip(lo,hi):
            ll.append((x&b)^(y&c))
            hh.append((x&c)^(y&b)^(y&c))
        lo.extend(ll)
        hi.extend(hh)
    mask = (1<<m)-1
    switch = [a^(((a<<1)&mask)|(a>>(m-1))) for a in range(1<<m)]
    return allbits,[lo[a] for a in switch],[hi[a] for a in switch]

def lookup(gaps):
    n,m = sum(gaps),len(gaps)
    allbits,lo,hi = tables(m)
    groups = [[] for _ in range(n//2+1)]
    sums = [0]
    for d in gaps:
        sums += [a+d for a in sums]
    for i,j in enumerate(sums):
        if 0<j<len(groups):
            groups[j].append(i)
    tests = []
    for j,inds in enumerate(groups[1:],1):
        expected = (j&n)==j
        if not inds:
            if expected:
                return None
        else:
            tests.append((len(inds),expected,inds))
    valid = allbits
    for _,expected,inds in sorted(tests):
        x = allbits if expected else 0
        y = 0
        for i in inds:
            x ^= lo[i]
            y ^= hi[i]
        valid &= ~(x|y)
        if not valid:
            return None
    digit = (valid&-valid).bit_length()-1
    a = [2]
    for _ in range(m-1):
        digit,j = divmod(digit,3)
        a.append((1,2,3)[j])
    return a

def test(n,gaps):
    a = lookup(gaps)
    if a is None:
        return False
    w = []
    for b,d in zip(a,gaps):
        w += [b]+[1]*(d-1)
    assert len(w)==n
    count = certify(w)
    print(f"HIT q=4 n={n} k={2*n-4} vertices={count} final=zero "
          f"half_run_lengths={gaps} initial_digits={a} circuit=half_twice",flush=True)
    return True

def dyadic_search(n,until):
    rng = Random(n+488100)
    initial = [1<<j for j in range(n.bit_length()) if n>>j&1]
    seen = set()
    for trial in range(500000):
        if monotonic()>=until:
            break
        ds = initial[:]
        m = rng.randrange(len(ds),11)
        while len(ds)<m:
            idx = [j for j,x in enumerate(ds) if x>1]
            if not idx:
                break
            j = rng.choice(idx)
            d = ds.pop(j)//2
            ds.extend([d,d])
        rng.shuffle(ds)
        # Occasionally shift one boundary by a small signed distance.
        if trial%3==2:
            i,j = rng.sample(range(len(ds)),2)
            v = rng.choice((1,2,3,4,8))
            if ds[i]>v:
                ds[i] -= v
                ds[j] += v
        key = tuple(ds)
        if key in seen:
            continue
        seen.add(key)
        if test(n,ds):
            return
    print(f"PARTIAL q=4 n={n} layouts={len(seen)}; not a disjointness count",flush=True)

start = monotonic()
# At two gaps that are powers of two, choose (2,3). The two switch
# factors multiply to 1, so the exact trace is X^n times the digit product.
for gaps in ([1,128],[4,256],[16,512],[1,1024]):
    assert test(sum(gaps),gaps)
for n in [69,71,73,79,89,103,115,141,147,151,161,167,181,183,185,
          187,189,191,193,195,197,199,201,203,205,207,209,211,213]:
    if monotonic()>=start+260:
        break
    dyadic_search(n,min(start+260,monotonic()+9))
```
