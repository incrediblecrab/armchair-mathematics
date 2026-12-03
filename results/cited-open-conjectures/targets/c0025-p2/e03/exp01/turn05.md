```python
from collections import Counter
from fractions import Fraction as F
from math import factorial, prod, lcm

# H=C_Th(t) has shape 2_+^(1+8).A9; write E=O_2(H), Z=<t>.
# For h uniform in H and f(h) the number of involutions commuting with h,
# delta = 1 - E_H[1/f(h)]. Count commuting involutions within E first.
# Test all three triality embeddings A9 < Omega_8^+(2), not just the
# deleted permutation module. The calculation does not assume H splits.

def parity(x):
    return x.bit_count() & 1

def polar9(x, y):
    return parity(x & y)

def q9(x):
    return (x.bit_count() // 2) & 1

V9 = [x for x in range(512) if not parity(x)]
remaining = V9
ea, fa = [], []
for _ in range(4):
    e = next(x for x in remaining if x and not q9(x))
    f = next(x for x in remaining if not q9(x) and polar9(e, x))
    ea.append(e)
    fa.append(f)
    remaining = [x for x in remaining if not polar9(e, x) and not polar9(f, x)]
assert remaining == [0]

def tab(cols):
    out = [0]
    for v in cols:
        out += [x ^ v for x in out]
    return out

nat = tab(ea + fa)
coord = {w:i for i,w in enumerate(nat)}
def beta(x,y):
    return parity((x >> 4) & (y & 15))
Q = [beta(x,x) for x in range(256)]
assert len(coord) == 256 and Q == [q9(x) for x in nat]

def halfbasis(epsilon):
    left = [s for s in range(16) if parity(s)==epsilon and s < (15^s)]
    return left + [15^s for s in left]

half = [halfbasis(eps) for eps in range(2)]
def clifford(root, form):
    ans = 0
    for s in range(16):
        if not (form >> s) & 1:
            continue
        for j in range(4):
            bit = 1 << j
            if (not s & bit and root & bit) or (s & bit and (root>>4) & bit):
                ans ^= 1 << (s ^ bit)
    return ans

def modules(p, swaps):
    perm9 = tab([1<<j for j in p])
    yield [coord[perm9[x]] for x in nat]
    roots = [coord[(1<<i)^(1<<j)] for i,j in swaps]
    for basis in half:
        cols = []
        for s in basis:
            u = 1<<s
            for root in roots:
                u = clifford(root,u)
            col = sum(((u>>k)&1)<<i for i,k in enumerate(basis))
            assert u == sum(((col>>i)&1)<<k for i,k in enumerate(basis))
            cols.append(col)
        yield tab(cols)

def parts(n, top):
    if n==0:
        yield ()
    else:
        for i in range(min(n,top),0,-1):
            for rest in parts(n-i,i):
                yield (i,)+rest

def bounds(a,n):
    assert sorted(a)==list(range(256)) and all(Q[a[x]]==Q[x] for x in range(256))
    fixed = [v for v in range(256) if a[v]==v]
    # E uses the product (v,i)(w,j)=(v+w,i+j+beta(v,w)).
    # The lifts of a to Aut(E) have sign corrections J(v)+ell(v).
    J=[0]*256
    for v in range(1,256):
        x=v&-v; y=v^x
        J[v]=J[y]^beta(y,x)^beta(a[y],a[x])
    equations=[]
    for i in range(8):
        v=1<<i; s=t=0
        for _ in range(n):
            t ^= J[v]; s ^= v; v=a[v]
        assert v==1<<i
        equations.append((s,t))
    elementary=Counter()
    cyclic=Counter()
    for ell in range(256):
        ker=[v for v in fixed if J[v]==parity(ell&v)]
        singular=sum(1-Q[v] for v in ker)
        # Each fixed singular nonzero vector lifts to two involutions;
        # the central involution accounts for the remaining one.
        f=2*singular-1
        elementary[f]+=1
        # If n is even and h^n is central, the fiber over a^(n/2)
        # contributes all x*h^(n/2) with x in C_E(h), x^2=h^(-n).
        # Take the smaller fiber size; no extension sign is guessed.
        if n%2==0 and all(parity(ell&s)==t for s,t in equations):
            f+=2*min(singular,len(ker)-singular)
        cyclic[f]+=1
    return tuple(1-sum(F(m,256*k) for k,m in hist.items()) for hist in (elementary,cyclic))

tot=[[F(),F()] for _ in range(3)]
mass=F()
for part in parts(9,9):
    if (9-len(part))%2:
        continue
    z=prod(k**m*factorial(m) for k,m in Counter(part).items())
    n=lcm(*part)
    per=[[F(),F()] for _ in range(3)]
    # An S9 class of even permutations can split in A9. Take both
    # orientations with equal weight (also valid in the nonsplit cases).
    for orient in (list(range(9)),[1,0,2,3,4,5,6,7,8]):
        pos=0; p=list(range(9)); swaps=[]
        for k in part:
            c=orient[pos:pos+k]; pos+=k
            for u,v in zip(c,c[1:]+c[:1]): p[u]=v
            swaps.extend((c[0],v) for v in c[1:])
        assert len(swaps)%2==0
        for i,a in enumerate(modules(p,swaps)):
            for j,b in enumerate(bounds(a,n)):
                per[i][j]+=b/2
                tot[i][j]+=b/z
        mass+=F(1,z)
    print("A9 cycles",part,"mass",F(2,z),"E-only conditional bounds",*[v[0] for v in per])
assert mass==1
target=F(89,325)
for label,(e,c) in zip(("deleted","half-spin +","half-spin -"),tot):
    print("Th involutions:",label,"E-only lower bound",e,"cyclic lower bound",c,
          "cyclic bound minus target",c-target)
print("Embedding-independent E-only lower bound:",min(v[0] for v in tot))
print("Embedding-independent cyclic lower bound:",min(v[1] for v in tot))

# Compact exact cross-checks for the three Co1 comparisons from run 4.
for action,d in [
    ("Co1/Co3, five frame-hitting signatures, surplus lower bound",
     sum(map(F,["3/56","7/160","5/90","5/66","1/22"]))),
    ("Co1/Co2, frame-hitting surplus lower bound", F(1016721002364877,2824576634880000)),
    ("Co1/(2^11:M24), exact", F(4410803344,7836294375))
]:
    print(action,d,"325A-89B",325*d.numerator-89*d.denominator)
```
