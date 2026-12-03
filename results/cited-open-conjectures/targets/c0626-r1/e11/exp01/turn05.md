```python
from itertools import product
from math import comb
from collections import defaultdict

# Pass from m to 3m on each of the three normalized weighted cap orbits.
# Counts h_i=(e_i+1)q-1 become 3h_i+2. Frobenius therefore replaces
# F by F([3u]) times prod_i(1+[u_i]+[2u_i]). Compute this transfer
# on the entire four-dimensional space of affine coefficient functions.
sites = (4, 5, 7, 8)
tags = [(1, i % 3, i // 3) for i in sites]
R = list(product(range(3), repeat=3))
carry = defaultdict(list)
for d in product(range(3), repeat=4):
    total = tuple(sum(a*u[j] for a,u in zip(d,tags)) for j in range(3))
    carry[tuple(x%3 for x in total)].append(tuple(x//3 for x in total))
assert set(carry)==set(R) and all(len(v)==3 for v in carry.values())

def val(f, x):
    return (f[0]+sum(a*b for a,b in zip(f[1:],x)))%3

def transfer(f):
    table={}
    for r in R:
        vals={sum(val(f,tuple(a-b for a,b in zip(w,c))) for c in carry[r])%3
              for w in R}
        assert len(vals)==1
        table[r]=vals.pop()
    k=table[0,0,0]
    out=(k,)+tuple((table[x]-k)%3 for x in ((1,0,0),(0,1,0),(0,0,1)))
    assert all(val(out,x)==table[x] for x in R)
    return out

M=[transfer(tuple(int(i==j) for j in range(4))) for i in range(4)]
print("digit-transfer columns (1,t,x,y):",M)
for f in product(range(3),repeat=4):
    assert transfer(f)==tuple(sum(f[i]*M[i][j] for i in range(4))%3 for j in range(4))
fs=[(1,2,0,2),(0,0,1,1),(2,1,2,2)]
print("three m=9 coefficient vectors and their scale-by-three images:",
      [(f,transfer(f)) for f in fs])
assert all(transfer(f)==f for f in fs)

# Exact indexed N_j in C2 + C_(2m)^2 by conditioning on how many
# copies of h=(1,1,1) are chosen, then imposing all three congruences.
# T=e1 e2^[2m-1] e3^[2m-1]. Input sequence is 0^[z] T h^[b].
def N(m,z,b,j):
    n=2*m
    ans=0
    for d in range(b+1):
        for i in range((-d)%2,2,2):
            for u in range((-d)%n,n,n):
                for v in range((-d)%n,n,n):
                    k=j-d-i-u-v
                    if 0<=k<=z:
                        ans+=comb(b,d)*comb(1,i)*comb(n-1,u)*comb(n-1,v)*comb(z,k)
    return ans

for m in (3,9,27,81):
    n=2*m
    cases=[(n-1,0),(n,0),(n-1,1),(2*n-1,0),(2*n,0)]
    rows=[(z,b,z+4*m-1+b,N(m,z,b,n),N(m,z,b,2*n)) for z,b in cases]
    assert [r[3:] for r in rows[:3]]==[(0,0),(1,0),(0,1)]
    assert [r[-1] for r in rows[3:]]==[0,1]
    print("m",m,"(zeros,h copies,length,N_2m,N_4m) at residual threshold:",rows[:3])
    print("m",m,"(length,N_4m) at EGZ threshold:",[(r[2],r[4]) for r in rows[3:]])
```
