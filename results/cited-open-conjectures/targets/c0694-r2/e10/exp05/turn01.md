```python
from math import factorial
from itertools import permutations

# Label a+b*z by a+5*b; z^2=2.
def add(x,y):
    return (x%5+y%5)%5 + 5*((x//5+y//5)%5)
def mul(x,y):
    a,b,c,d=x%5,x//5,y%5,y//5
    return (a*c+2*b*d)%5 + 5*((a*d+b*c)%5)
def power(x,j):
    t=1
    for _ in range(j):
        t=mul(t,x)
    return t
def total(seq):
    t=0
    for v in seq:
        t=add(t,v)
    return t

# Conjugate the log's P: the nine-set becomes 1..9, and the five
# triples become columns across three parallel field lines.
old=[(1,6,7),(5,8,13),(2,12,14),(3,9,10),(4,11,15)]
blocks=[(10+i,15+i,20+i) for i in range(5)]
u={0:0, **dict(zip(range(16,25),range(1,10)))}
for B,C in zip(old,blocks):
    u.update(zip(B,C))
assert sorted(u.values())==list(range(25))
S=set(range(10,25))
h=tuple(add(y,1) if y in S else y for y in range(25))
assert all(tuple(h[x] for x in B)==blocks[(i+1)%5] for i,B in enumerate(blocks))
print("old-to-new relabeling:",tuple(u[x] for x in range(25)))
print("h:",h)
print("anchor images:",h[:3])
print("moment increments j=0,1,2,3:",[total(power(x,j) for x in S) for j in range(4)])

# For EVERY p in the conjugated P, p^{-1}(S)=S. Therefore (p h)(x)-p(x)
# is exactly 1_S(x), independent of p (paper's product convention).
# Verify the same increments after every possible fixed square normalization.
squares={mul(x,x) for x in range(1,25)}
assert len(squares)==12 and 5 not in squares
assert all(total(mul(c,power(x,j)) for x in S)==0
           for c in squares for j in (1,2,3))
p_order=factorial(9)*factorial(5)*factorial(3)**5
m,rem=divmod(p_order,600)
assert rem==0 and m==564350976
print("P order, forced even centers, residue mod 5:",p_order,m,m%5)
print("forced count after freeing translations (slope thickening), residue mod 5:",
      25*m,(25*m)%5)
```
