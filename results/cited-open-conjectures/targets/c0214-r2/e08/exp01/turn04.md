```python
from math import comb, gcd
from collections import defaultdict
from itertools import product
import numpy as np
from sympy import Matrix

# Prefix/suffix ranks at an asymmetric parameter, grouped by the surplus
# of beta bits over mu bits. Use all prefixes, not just repeated 01's.
def table(b, p=2, q=3):
    n = 1 << b
    idx = np.arange(n)
    tail = [a ^ (1 << (a.bit_length()-1)) if a else 0 for a in range(n)]
    w = np.zeros((n,n), dtype=np.int64)
    s = np.zeros_like(w)
    for k in range(2*b+2):
        bound = int(np.abs(w).max())
        for j in range(b):
            m = 1 << j
            bound *= j+2
            assert bound < 2**63
            v = w.reshape(n,-1,2*m)
            v[:,:,m] -= v[:,:,0]
            for r in range(j):
                h = 1 << r
                v[:,:,m:m+h] -= v[:,:,h:2*h]
        assert n*int(np.abs(w).max()) + comb(2*b+1,k) < 2**63
        for j in range(b):
            m = 1 << j
            v = w.reshape(-1,2*m,n)
            v[:,0,:] += v[:,m,:]
            for r in range(j):
                h = 1 << r
                v[:,h:2*h,:] += v[:,m:m+h,:]
        w *= -1
        w[idx,tail] += comb(2*b+1,k)
        if k == 2*b+1:
            assert not w.any()
            break
        t = p**k*q**(2*b-k)
        assert t*int(np.abs(w).max()) + int(np.abs(s).max()) < 2**63
        s += t*w
    return s

p,r = 5,4
m = 1<<r
s = table(p+r)
groups = defaultdict(dict)
for word in product("0+-1",repeat=p):
    a = c = h = 0
    for ch in word:
        i,j = int(ch in "-1"),int(ch in "+1")
        a,c,h = 2*a+i,2*c+j,h+j-i
    block = s[a*m:(a+1)*m,c*m:(c+1)*m].ravel()
    if not block.any():
        continue
    g = int(np.gcd.reduce(block))
    key = tuple(map(int,block//g))
    groups[h].setdefault(key,''.join(word))

for h,d in sorted(groups.items()):
    keys = list(d)
    # First take a modular row basis, then certify the rank over Q by
    # expressing all original rows in the selected row span.
    prime = 1000003
    basis = {}
    selected = []
    for i,x in enumerate(keys):
        v = np.array(x,dtype=np.int64)%prime
        for j,t in sorted(basis.items()):
            v = (v-v[j]*t)%prime
        nz = np.flatnonzero(v)
        if nz.size:
            j = int(nz[0])
            basis[j] = v * pow(int(v[j]),-1,prime) % prime
            selected.append(i)
    piv = list(sorted(basis))
    B = Matrix([keys[i] for i in selected])
    T = B[:,piv].inv() * B
    U = Matrix([[x[j] for j in piv] for x in keys])
    assert U*T == Matrix(keys)
    print("surplus, classes, exact rank, basis prefixes:",
          h,len(keys),len(selected),[d[keys[i]] for i in selected])
    if len(selected) in (2,3) and len(keys)>len(selected):
        coeff = U*B[:,piv].inv()
        print("example decompositions (primitive vectors):",
              [(d[x],list(coeff[i,:])) for i,x in enumerate(keys)][:12])
```
