```python
from functools import cache
from itertools import permutations
from math import comb
import sys
sys.set_int_max_str_digits(0)

one, zero = (1,0,0,0), (0,0,0,0)

def add(x,y):
    return tuple(a+b for a,b in zip(x,y))

def sub(x,y):
    return tuple(a-b for a,b in zip(x,y))

def mul(x,y):
    a,b,c,d = x
    e,f,g,h = y
    return a*e, a*f+b*e, a*g+b*f+c*e, a*h+b*g+c*f+d*e

def linear(x,u,v):
    a,b,c,d = x
    return u*a, u*b+v*a, u*c+v*b, u*d+v*c

@cache
def f(n):
    x = one
    for h in range(1,n+1):
        x = linear(x,n+1-h,h)
    return x

@cache
def O(n):
    # O[n,v] = P_{n+1,v+1}(t,1), the x^v coefficient after removing x.
    row = [one]
    for h in range(1,n+1):
        row = [add(linear(p,n+1-h,h),q)
               for p,q in zip(row+[zero],[zero]+row)]
    assert row[0] == f(n) and row[-1] == one
    return row

perms = [(p, (-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4)))
         for p in permutations(range(4))]

def det(A):
    result = zero
    for p,sign in perms:
        x = one
        for i,j in enumerate(p):
            x = mul(x,A[i][j])
        result = (add if sign==1 else sub)(result,x)
    return result

def full(k):
    J = (8,9,16+4*k,24+4*k)
    return det([[f(i+j) for j in J] for i in range(4)])

# For the last two columns, split at time 16 and select W=(0,1).
# Starting at W, impose k cycles W -> W+1 -> W+2 -> W+3 -> W.
# The up-step minors are unit triangular and the return minor is E.
# The remaining two column lengths are 0 and 8.
def prefix(v):
    return det([[f(i+8), f(i+9), f(i+16),
                 O(i+16)[v] if v <= i+16 else zero] for i in range(4)])

right = []
for v in range(20):
    p = f(v+8)
    for j in range(v):
        p = sub(p,mul(O(v)[j],right[j]))
    right.append(p)
assert right[1] == sub(f(9),mul(f(1),f(8)))
rebuilt = zero
for v in range(1,20):
    rebuilt = add(rebuilt,mul(prefix(v),right[v]))
assert rebuilt == full(0)
assert rebuilt[3] == 14502325789782620057961796987439632922559287132160000000000

A = mul(prefix(1),right[1])
assert A[0] > 0
def grouped(k):
    Epower = (1, -2*k, 35*k+4*comb(k,2),
              36*k-70*k*(k-1)-8*comb(k,3))
    return mul(A,Epower)[3]

def diffs(k):
    row = [grouped(k+j) for j in range(4)]
    out = []
    while row:
        out.append(row[0])
        row = [b-a for a,b in zip(row,row[1:])]
    return out

K = 0
while not all(x < 0 for x in diffs(K)):
    K += 1
# Newton's forward formula now proves grouped(k)<0 for every k >= K.
first = next(k for k in range(K+1) if grouped(k)<0)
changes = [k for k in range(1,K+1) if (grouped(k)<0)!=(grouped(k-1)<0)]
print("fixed prefactor A, in ascending degree:", A)
print("grouped cubic: first negative, sign-change indices, certified negative tail:",
      first, changes, K)
print("tail certificate: forward differences 0..3 at K:", diffs(K), flush=True)

def leading(x):
    s = str(abs(x))
    return (1 if x>0 else -1 if x<0 else 0, int(s[:14]), max(0,len(s)-14))

tests = sorted(set(range(K+1)) | {K+1, 2*K})
counts = [0,0,0]
for k in tests:
    c = full(k)
    counts[(c[3]>0)-(c[3]<0)+1] += 1
    if k in {0,first,K,2*K}:
        print("k, J, grouped cubic, full cubic (sign, leading 14 digits, power of 10):",
              k,(8,9,16+4*k,24+4*k),grouped(k),leading(c[3]),flush=True)
    if c[3] <= 0:
        print("nonpositive full cubic:", k, c[3], flush=True)
print("tested k=0 through",K+1,"and",2*K,"; full cubic (-,0,+):",counts)
```
