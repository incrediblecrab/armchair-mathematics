```python
from itertools import combinations
from fractions import Fraction
from math import prod
from collections import defaultdict
from sympy import factorint

seed = "-+++----++---+-----++++++------++--+-+-+-+-++-+++-+++---+-+---+++++--+"
# Internal indices 0,...,10 stand for 1,2,3,4,5,6,7,8,1',2',infinity.
labels = ("1","2","3","4","5","6","7","8","1'","2'","inf")
classes = (0,1,2,3,4,5,6,7,0,1)
finite = tuple(range(10))
ground = tuple(range(11))
inf = 1 << 10
full = (1 << 11)-1
def mask(S):
    return sum(1 << i for i in S)
def parity(S):
    return (-1)**sum(x > y for i,x in enumerate(S) for y in S[i+1:])
def ordered(tab,S):
    return 0 if len(set(S)) != len(S) else parity(S)*tab[tuple(sorted(S))]
def dual(tab,E,r):
    out = {}
    for A in combinations(E,len(E)-r):
        C = tuple(i for i in E if i not in A)
        out[A] = parity(A+C)*tab[C]
    return out

assert len(seed)==70
chi = dict(zip(combinations(range(8),4), (1 if c=="+" else -1 for c in seed)))
N = {A:ordered(chi,tuple(classes[i] for i in A)) for A in combinations(finite,4)}
D = dual(N,finite,4)
ext = D.copy()
for A in combinations(finite,5):
    ext[A+(10,)] = next((v for i in finite if (v:=ordered(D,A+(i,))) != 0),0)
M = dual(ext,ground,6)
bases = [mask(A) for A,v in M.items() if v]
rank = [max((s & b).bit_count() for b in bases) for s in range(full+1)]
for s,rs in enumerate(rank):
    a = s & (inf-1)
    rn = min(4,len({classes[i] for i in finite if a >> i & 1}))
    assert rs == (rn+1 if s & inf else min(rn+1,a.bit_count()))

def submasks(s):
    v = s
    while True:
        yield v
        if not v: return
        v = (v-1)&s
def beta(C,S):
    # Characteristic polynomial derivative of (M/C)|S via the subset expansion.
    r = rank[C|S]-rank[C]
    if not r: return 0
    return (-1)**(r-1)*sum((-1)**v.bit_count()*(rank[C|S]-rank[C|v])
                            for v in submasks(S))
weights = {}
for f in range(1,full):
    if all(rank[f|(1<<i)] > rank[f] for i in ground if not (f>>i & 1)):
        w = beta(0,f)*beta(f,full^f)
        if w: weights[f] = w
single = [weights[1<<i] for i in finite]
surviving = {f:w for f,w in weights.items() if f & inf and (f&3)==3}
assert all(f.bit_count()==1 for f in weights if not f & inf)
assert surviving == {inf|3|(1<<8)|(1<<9):4}
print("Nonzero finite exponents in label order:",single)
print("Surviving infinity flats:",[(tuple(labels[i] for i in ground if f>>i&1),w)
                                   for f,w in surviving.items()])

# A sign vector is a tope iff the conformal cocircuits cover its support.
# It is then unbounded iff one of these cocircuits vanishes at infinity.
coc = set()
for A in combinations(ground,4):
    v = [ordered(M,A+(i,)) for i in ground]
    support = mask(i for i,x in enumerate(v) if x)
    if support:
        neg = mask(i for i,x in enumerate(v) if x<0)
        coc.update(((support,neg),(support,support^neg)))
F,U = [],[]
for p in range(inf):  # bit 1 means minus; infinity is plus
    cover = 0
    unbounded = False
    for supp,neg in coc:
        if (p & supp)==neg:
            cover |= supp
            if not supp & inf: unbounded = True
    if cover==full:
        F.append(p)
        if unbounded: U.append(p)
assert len(F)-len(U)==beta(0,full)
blocks = [([p for p in F if p&3==s],[p for p in U if p&3==s]) for s in range(4)]
print("Feasible, bounded, unbounded:",len(F),len(F)-len(U),len(U))
print("Block sizes (F,U), in ++,-+,+-,-- order:",[(len(a),len(u)) for a,u in blocks],
      flush=True)

try:
    from flint import fmpz_mat
except ImportError:
    fmpz_mat = None
def integer_det(a):
    if not a: return 1
    if fmpz_mat is not None: return int(fmpz_mat(a).det())
    # Symmetric Bareiss. All leading minors are positive: this is a principal
    # submatrix of a tensor product of positive definite two-by-two matrices.
    n = len(a)
    old = 1
    for k in range(n-1):
        pivot = a[k][k]
        assert pivot>0
        for i in range(k+1,n):
            row = a[i]
            x = row[k]
            for j in range(k+1,i+1):
                row[j] = (pivot*row[j]-x*a[j][k])//old
        old = pivot
    return a[-1][-1]

dens = (1,1,3,5,7,11,13,17,19,23)
scale = prod(dens)
for t in (1,2):
    nums = (0,0,t,t,t,t,t,t,1,1)
    b = [Fraction(x,y) for x,y in zip(nums,dens)]
    table = [prod(nums[i] if m>>i&1 else dens[i] for i in finite) for m in range(inf)]
    def det(P):
        return Fraction(integer_det([[table[p^q] for q in P] for p in P]),scale**len(P))
    # Compact, exact encoding: unlisted primes have exponent zero. Any
    # residual numerator or denominator is printed verbatim, not discarded.
    primes = set()
    for x in (*dens,*(d*d-n*n for d,n in zip(dens,nums)),
              prod(dens[2:8])-t**6,prod(dens[2:8])+t**6):
        primes.update(factorint(x))
    primes = sorted(int(p) for p in primes)
    def encode(v):
        a,d = v.numerator,v.denominator
        exps = []
        for p in primes:
            h = 0
            while a%p==0: a//=p; h+=1
            while d%p==0: d//=p; h-=1
            exps.append(h)
        return tuple(exps) if a==d==1 else (tuple(exps),a,d)
    print("t =",t,"prime order:",primes,flush=True)
    jacobi = Fraction(1)
    for s,(P,Q) in enumerate(blocks):
        vf,vu = det(P),det(Q)
        assert vf>0 and vu>0
        jacobi *= vu/vf
        print("block",s,"det(F), det(U):",encode(vf),encode(vu),flush=True)
    normalized = jacobi*prod((1-x*x)**e for x,e in zip(b,single))
    target = (1-prod(b[2:8])**2)**4
    print("t =",t,"normalized Jacobi =",normalized,"difference =",normalized-target,flush=True)
```
