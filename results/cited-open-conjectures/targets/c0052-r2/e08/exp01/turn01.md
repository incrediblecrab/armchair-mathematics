```python
from functools import cache
from itertools import permutations
from math import comb

# At prefix size p, (k,h) denotes x^(p+1-2k) (y²+z²)^(k-h) (yz)^h.
# Store numerators as {(power of a, power of yz): coefficient}, setting y²+z²=1.
def mul(A, B):
    C = {}
    for (a,h), v in A.items():
        for (b,i), w in B.items():
            key = a+b, h+i
            C[key] = C.get(key, 0) + v*w
    return C

U = {(0,0):1, (2,0):1, (1,1):4}
V = {(0,1):1, (2,1):1, (1,0):1}

@cache
def num(k,h):
    if not k:
        return {(0,0):1}
    return mul(num(k-1,h-1), V) if h else mul(num(k-1,0), U)

def extract(A, den, q):
    out = {}
    for (b,h), c in A.items():
        if b <= q and (q-b)%2 == 0:
            t = (q-b)//2
            w = comb(den+t-1,t) if den else int(t == 0)
            out[h] = out.get(h,0) + c*w
    return out

@cache
def kernels(k,h,j,q):
    # f = U(a)^(k-h) V(a)^h, each letter having denominator (1-a²)^2.
    # Return [a^q] f V(a)^j and [a^q] a f' V(a)^j.
    f = num(k,h)
    d = {}
    for (b,i), c in f.items():
        d[b,i] = d.get((b,i),0) + b*c
        d[b+2,i] = d.get((b+2,i),0) + (4*k-b)*c
    A = extract(mul(f,num(j,j)), 2*(k+j), q)
    B = extract(mul(d,num(j,j)), 2*(k+j)+1, q)
    return tuple((i,A.get(i,0),B.get(i,0)) for i in sorted(A.keys() | B.keys()))

@cache
def col(p,r,k,h,K):
    e = p+1-2*k
    assert e >= 0
    out = []
    for j in range(min(r,K-k)+1):
        q = r-j
        for i,A,B in kernels(k,h,j,q):
            if j == 0:
                v = A
            elif e+q < j:
                v = 0
            else:
                z = comb(e+q-1,j-1)*(e*A+B)
                v, rem = divmod(z,j)
                assert not rem
            if v:
                assert i%2 == (p+r)%2
                out.append(((k+j,i),v))
    return tuple(out)

def step(F,p,r):
    out = {}
    for (k,h),v in F.items():
        for b,w in col(p,r,k,h,5):
            out[b] = out.get(b,0) + v*w
    return out

def gamma(F,N):
    s = N%2
    return tuple(F.get((4+s,s+2*j),0) for j in range(3))

def run(profile):
    F,p = {(0,0):1},0
    for r in profile:
        F = step(F,p,r)
        p += r
    return gamma(F,p)

assert run((5,3)) == (1,174,286)
assert run((3,3,2)) == (1,291,582)
assert run((4,1,4)) == (1,139,182)

def L(g):
    a,b,c = g
    return 4*b-16*a-c

stats = {}
bad = []
def record(tag,profile,g):
    if not any(g):
        return
    a,b,c = g
    ell = L(g)
    rec = stats.setdefault(tag,[0,0,0,None])
    rec[0] += 1
    rec[1] += ell == 0
    rec[2] += ell < 0
    witness = ell,profile,g
    if rec[3] is None or witness < rec[3]:
        rec[3] = witness
    if ell < 0:
        disc = b*b-4*a*c
        if disc < 0 or len(bad)<5:
            bad.append((profile,sum(profile)//2-4,g,ell,disc,(a,4*a+b,6*a+2*b+c,4*a+b,a)))

def visit(F,p,profile):
    if p >= 8:
        record("all profiles, 8<=N<=15",profile,gamma(F,p))
    for r in range(1,16-p):
        visit(step(F,p,r),p+r,profile+(r,))
visit({(0,0):1},0,())

for pair in ((2,3),(3,2)):
    F,p = {(0,0):1},0
    for n in range(1,121):
        for r in pair:
            F,p = step(F,p,r),p+r
        if n>=2:
            record("alternating",pair*n,gamma(F,p))

for r in range(5,41):
    for head in ((1,2),(2,1)):
        pr = head+(r,)
        record("three blocks",pr,run(pr))
for tail in (7,8):
    for pr in permutations((2,3,4,6,tail)):
        record("five-block permutations",pr,run(pr))

def deficits(m,left):
    if m == 1:
        yield (left,)
    else:
        for i in range(left+1):
            for rest in deficits(m-1,left-i):
                yield (i,)+rest
for ds in deficits(5,6):
    blocks = tuple(25-i for i in ds)
    for pos in range(6):
        pr = blocks[:pos]+(1,)+blocks[pos:]
        record("N=120",pr,run(pr))

for tag,v in stats.items():
    print(tag,"(tested, L=0, L<0, minimum with witness):",v)
print("Actual negative-L witnesses (profile,i,gamma,L,disc,row):",bad[:10])

# One-block pullbacks on nonempty prefixes. k=0 is impossible there:
# a tree with a child cannot consist entirely of even-level even-outdegree nodes.
# Each coordinate is a polynomial in p (on its parity grid) of degree <= K-k.
# Check one extra difference to catch implementation errors.
def diffs(seq):
    ans = []
    while seq:
        ans.append(seq[0])
        seq = [b-a for a,b in zip(seq,seq[1:])]
    return ans

for s in (0,1):
    K = 4+s
    unresolved = []
    for r in range(1,33):
        failures = []
        u = (s-r)%2
        for k in range(1,K+1):
            lo = max(1,2*k-1,8+s-r)
            lo += (u-lo)%2
            for h in range(u,k+1,2):
                seq = []
                for p in range(lo,lo+2*(K-k+2),2):
                    g = dict(col(p,r,k,h,K))
                    seq.append(L(tuple(g.get((K,s+2*i),0) for i in range(3))))
                ds = diffs(seq)
                assert ds[-1] == 0
                if min(ds)<0:
                    failures.append((k,h,lo,ds))
        if failures:
            unresolved.append(r)
            if r in (1,2,3,max(1,15+8*s)):
                print("sample failed coordinate: final parity,r,(k,h,anchor,differences)",
                      s,r,failures[0])
    print("Final parity",s,"one-block sizes unresolved by anchor Newton test:",unresolved)
```
