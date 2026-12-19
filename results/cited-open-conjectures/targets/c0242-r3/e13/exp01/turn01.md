```python
from itertools import product
from math import comb
from fractions import Fraction
from collections import defaultdict

n, m = 8281, 8278
p, q, h = 4139, 2069, 8273

def differences(v, order):
    for _ in range(order):
        v = tuple(b-a for a, b in zip(v, v[1:]))
    return v

# At h the four rows are fifth differences of the nine ternary increments.
Bs = [v for v in product((-1, 0, 1), repeat=9)
      if not any(z % h for z in differences(v, 5))]
print("8273 ternary survivors:", Bs)
assert all(len(set(v)) == 1 for v in Bs)

# The p rows identify F(u), F(p+u), F(2p+u) for u=0..3.
# A nonzero constant increment across h contradicts these endpoint ties.
# With B=0 the nine end bits repeat after five positions wherever defined.
base = []
for tail in product(range(2), repeat=4):
    end = (0,) + tail
    for extra in product(range(2), repeat=2):
        center = (extra[0],) + end[:4] + (extra[1],)
        S = [{end[u % 5] + end[(u+3) % 5] + 6*center[u] - 4*z
              for z in range(3)} for u in range(6)]
        for s in S[0]:
            for v in S[1]:
                if all(s + u*(v-s) in S[u] for u in range(2, 6)):
                    base.append((end, center, s, v-s))
print("2069 affine extensions (normalized endpoints, center, intercept, slope):", base)
assert base and all(not any(e+c) for e,c,_,_ in base)

# Generate the actual signed integer difference coefficients, then reduce.
row = [1]
for i in range(m):
    row.append((-row[-1]*(m-i))//(i+1))
def columns(s):
    r = [0]*3 + [z % s for z in row] + [0]*3
    return {k: v for k in range(n+1)
            if any(v := tuple(r[k+3-u] for u in range(4)))}

def sums(ids, cols, s):
    out = [(0,0,0,0)]
    for k in ids:
        a,b,c,d = cols[k]
        out += [((x+a)%s,(y+b)%s,(z+c)%s,(w+d)%s) for x,y,z,w in out]
    return out

assigned = set(range(9)) | set(range(h,n+1)) | set(range(4138,4144))
states = [frozenset()]
def join(s):
    global states, assigned
    cols = columns(s)
    new = sorted(cols.keys() - assigned)
    mid = len(new)//2
    L,R = new[:mid],new[mid:]
    table = defaultdict(list)
    for mask,key in enumerate(sums(L,cols,s)):
        table[key].append(mask)
    right = sums(R,cols,s)
    result = []
    for st in states:
        off = tuple(sum(cols[k][u] for k in st if k in cols) % s for u in range(4))
        for rm, v in enumerate(right):
            key = tuple((-a-b)%s for a,b in zip(off,v))
            for lm in table.get(key, ()):
                mask = lm | (rm << mid)
                result.append(st | frozenset(k for j,k in enumerate(new) if mask>>j & 1))
    states = result
    assigned.update(cols)
    print("prime",s,"new bits",len(L),"+",len(R),"labeled survivors",len(states),
          "nonempty examples",[sorted(st) for st in states if st][:3],flush=True)

for s in (8269,8263,4133,4129,4127,8243,8237):
    join(s)
    if s == 4127:
        seed = set(range(28)) | set(range(n-27,n+1)) | set(range(4127,4155))
        assert seed <= assigned and not any(seed & st for st in states)
        print("verified seed: folded 0..27 and center 4127..4154")

def runs(xs):
    out = []
    for k in sorted(xs):
        if out and k == out[-1][1]+1:
            out[-1] = (out[-1][0],k)
        else:
            out.append((k,k))
    return out

ones = set().union(*states)
print("assigned intervals:",runs(assigned),"possible ones on assigned intervals:",runs(ones))
def prime(i):
    return i>1 and all(i%d for d in range(2,1+int(i**0.5)))
print("nearby sieve costs (unset labeled columns):",
      [(s,len(columns(s).keys()-assigned)) for s in range(8180,8237) if prime(s)] +
      [(s,len(columns(s).keys()-assigned)) for s in range(4080,4127) if prime(s)])
b = Fraction(3309*1666,4973*1663)
B = Fraction(2,3)
print("cubic at cutoff: b =",b,"< 2/3:",b<B,"opposing bound at 2/3 =",B/2+B**4/(1-B**2)**2)
```
