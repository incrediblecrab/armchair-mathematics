```python
from collections import Counter
from functools import cache
from itertools import combinations, permutations
from math import factorial, prod, lcm
import sympy as sp

@cache
def parts(n, cap=16):
    if n == 0:
        return ((),)
    return tuple((a,) + r for a in range(min(n, cap), 0, -1)
                 for r in parts(n-a, a))

def centralizer(p):
    return prod(a**k * factorial(k) for a, k in Counter(p).items())

def transpose(p):
    return tuple(sum(a > j for a in p) for j in range(p[0]))

def beta(p):
    return tuple((p[i] if i < len(p) else 0) + 15-i for i in range(16))

@cache
def chi(B, p):
    if not p:
        return 1
    k = p[0]
    ans = 0
    for i, a in enumerate(B):
        b = a-k
        if b >= 0 and b not in B:
            new = tuple(sorted(B[:i]+B[i+1:]+(b,), reverse=True))
            ans += (-1)**sum(b < x < a for x in B) * chi(new, p[1:])
    return ans

# Compress the previous class witness into a reproducible density formula.
shapes = [p for p in parts(16) if p >= transpose(p)
          and sum(j-i for i, a in enumerate(p) for j in range(a)) == 0]
Bs = [beta(p) for p in shapes]
specified = [((),1), ((3,),0), ((2,2),0), ((4,4),343980), ((7,),68640),
             ((2,)*8,1365), ((3,3),7280), ((5,),0)]
H, rhs = [], []
for q, v in specified:
    p = q + (1,)*(16-sum(q))
    H.append([chi(B,p) for B in Bs])
    rhs.append(sp.Rational(v*centralizer(p),factorial(16))-sp.Rational(1,120))
coeff, params = sp.Matrix(H).gauss_jordan_solve(sp.Matrix(rhs))
assert not params.rows
print("density = 1/120 + sum(c_lambda * chi_lambda); nonzero terms:",
      [(p, str(c)) for p,c in zip(shapes,coeff) if c], flush=True)
density = {p: sp.Rational(1,120)+sum(c*chi(B,p) for c,B in zip(coeff,Bs) if c)
           for p in parts(16) if len(p)%2 == 0}
den = lcm(*(int(d.q) for d in density.values()))
num = {p:int(den*d) for p,d in density.items()}
assert all(0 <= v <= den for v in num.values())
print("least common density denominator", den, flush=True)

@cache
def gaps(k,t):
    if k == 1:
        return ((t,),)
    return tuple((a,) + r for a in range(t+1) for r in gaps(k-1,t-a))

def cycles(f):
    seen = set()
    for i in range(len(f)):
        if i not in seen:
            c = []
            while i not in seen:
                seen.add(i); c.append(i); i=f[i]
            yield c

# Each of the four six-bit fields encodes 4*(gap length)+next mark.
# The other field uniquely encodes the partition of wholly unmarked cycles.
prime = (0,2,3,5,7,11,13,17,19,23,29,31,37)
bits = [1<<i for i in range(16)]
shifts = ((0,0),(1,6),(2,12),(3,18))
def key(f):
    code, seen = 0, 15
    for i,shift in shifts:
        a, w = f[i], 0
        while a >= 4:
            seen |= bits[a]; w += 4; a = f[a]
        code |= (w+a)<<shift
    unseen, sig = 65535 ^ seen, 1
    while unseen:
        b = unseen & -unseen
        a = b.bit_length()-1
        unseen ^= b
        x, length = f[a], 1
        while x != a:
            unseen ^= bits[x]; length += 1; x = f[x]
        sig *= prime[length]
    return (sig<<24) | code

even, odd, target, marked = [], {}, [], {}
for perm in permutations(range(4)):
    cc = list(cycles(perm))
    for t in range(13):
        for gap in gaps(4,t):
            f0 = list(range(4+t))
            a = 4
            for i,g in enumerate(gap):
                last = i
                for _ in range(g):
                    f0[last] = a; last = a; a += 1
                f0[last] = perm[i]
            lengths = tuple(sum(1+gap[i] for i in c) for c in cc)
            for rem in parts(12-t):
                p = tuple(sorted(lengths+rem,reverse=True))
                size = factorial(12)//centralizer(rem)
                f = f0.copy()
                for k in rem:
                    h = len(f)
                    f.extend([*range(h+1,h+k),h])
                if len(p)%2 == 0:
                    weight, r = divmod(size*num[p],den)
                    assert r == 0 and 0 <= weight <= size
                    even.append((f,weight,size,p))
                else:
                    k = key(f)
                    assert k not in odd
                    j = len(target); odd[k] = j; target.append(size)
                    if lengths == (4,) and rem == (1,)*12:
                        marked[j] = []
assert sum(target) == sum(s for _,_,s,_ in even) == factorial(16)//2
assert sum(w for _,w,_,_ in even) == factorial(14)
assert len(marked) == 6
print("direct refined matrix dimensions", (len(odd), len(even)), flush=True)

# Form every column M[:,F] by swapping the two images at the transposed
# positions, then multiply by the actual integer count, not the density.
swaps = tuple(combinations(range(16),2))
covered = [0]*len(odd)
nnz = 0
for f, weight, size, p in even:
    col = Counter()
    for a,b in swaps:
        f[a],f[b] = f[b],f[a]
        col[odd[key(f)]] += 1
        f[a],f[b] = f[b],f[a]
    assert sum(col.values()) == 120
    nnz += len(col)
    for j,m in col.items():
        covered[j] += m*weight
        if weight and j in marked:
            marked[j].append((tuple(a for a in p if a>1),size,weight,m))
err = max(abs(a-b) for a,b in zip(covered,target))
assert err == 0
print("nonzeros",nnz,"maximum absolute refined coverage residual",err)
print("six marked row signatures ((nontrivial cycles, orbit size, count, M entry),):",
      Counter(tuple(v) for v in marked.values()))
```
