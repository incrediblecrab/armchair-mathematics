```python
from collections import Counter
from functools import lru_cache, reduce
from itertools import combinations, permutations
from math import comb
from operator import xor

# Independent large-m audit: normalize an affine frame of distinct
# pair labels, then enumerate the actual sets of quartet labels.
# No binary-kernel extension or coordinate-isomorphism test is used.
def cap_frames(n):
    for r in range(1, min(n-1, 6)+1):
        if comb(n,2) >= 1 << r:
            continue
        F = (0,) + tuple(1 << j for j in range(r))
        other = sorted(set(range(1 << r)) - set(F))
        for extra in combinations(other, n-len(F)):
            A = F + extra
            if len({a^b for a,b in combinations(A,2)}) == comb(n,2):
                yield r,A

frames = {n:list(cap_frames(n)) for n in range(7,11)}
print("frame-normalized cap counts by size and affine rank:",
      {n:dict(Counter(r for r,A in L)) for n,L in frames.items()})
assert frames[9] and not frames[10]

# The complete even dependency code determines an affine configuration.
# Encode its columns and the distinguished repeated site, minimizing
# over all ordered bases of the dependency code.
def signature(A,r,mark):
    sums = [0]
    for a in A:
        sums += [x^a for x in sums]
    K = [w for w,s in enumerate(sums) if not s and not w.bit_count()%2]
    dim = len(A)-1-r
    assert len(K) == 1 << dim and dim <= 2
    bases = [()] if dim == 0 else permutations(K[1:],dim)
    return (len(A),r,min(tuple(sorted(
        (sum(((w>>i)&1)<<j for j,w in enumerate(T)),i==mark)
        for i in range(len(A)))) for T in bases))

ALL = (1<<64)-1
LOW = [sum(1<<x for x in range(64) if not x&(1<<i)) for i in range(6)]
@lru_cache(maxsize=60000)
def translate(S,x):
    if S in (0,ALL):
        return S
    while x:
        b=x&-x
        l=LOW[b.bit_length()-1]
        S=((S&l)<<b)|((S&(ALL^l))>>b)
        x^=b
    return S
def extend(D,x,w):
    return tuple(s | (translate(D[i-w],x) if i>=w else 0)
                 for i,s in enumerate(D))

for m,depth in [(11,2),(10,4),(9,5)]:
    roots={}
    for n in range(m-2,min(9,m)+1):
        for r,S in frames[n]:
            for mark in range(n) if n<m else [-1]:
                key=signature(S,r,mark)
                roots.setdefault(key,S+(S[mark],)*(m-n))
    levels=[0]*(depth+1)
    maxima=Counter()
    for A in roots.values():
        D=(1,)+(0,)*20
        for a in A:
            D=extend(D,a,1)
        assert not any(D[w]&1 for w in (4,12,20))
        local=[0]*(depth+1)
        def visit(D,avail,k):
            local[k]+=1
            if k==depth:
                return
            avail &= ALL^(D[2]|D[10]|D[18])
            while avail:
                b=avail&-avail
                avail^=b
                visit(extend(D,b.bit_length()-1,2),avail,k+1)
        visit(D,ALL,0)
        levels=[x+y for x,y in zip(levels,local)]
        maxima[max(i for i,v in enumerate(local) if v)]+=1
    print("m",m,"affine roots",len(roots),"quartet sets at depths 0..",depth,
          levels,"maximum quartet depth per root",dict(sorted(maxima.items())))
    assert levels[-1]==0

# Check the crucial length implication explicitly against Lemma 2.3.
# At its threshold 4k+18 the parity identity includes N_0=1 and
# the positive-length terms selected below. On a 32-term zero sum
# an 8-term zero sum has a 24-term zero-sum complement.
def compulsory(k):
    n=4*k+18
    return {4*j for j in range(1,n//4+1) if comb(j-1,k-1)%2}
L26=compulsory(2)
L34=compulsory(4)
print("compulsory alternatives on 26 and 34 indices:",sorted(L26),sorted(L34))
assert L26=={8,16,24} and L34=={16,32}
inside32={j if j!=8 else 32-j for j in L26}
inside34=(L34-{32})|inside32
with8={j if j==24 else 8+j for j in inside34}
inside40={j if j==24 else 40-j for j in inside34}
print("every 34 forces one of",sorted(inside34),
      "; 8-zero in 42 forces",sorted(with8),
      "; 40-zero in 42 forces",sorted(inside40))
assert with8==inside40=={24}
```
