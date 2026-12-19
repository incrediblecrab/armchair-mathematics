```python
from math import comb
from functools import lru_cache
import numpy as np
import sympy as S

# Identify the transfer operators on the observed (h+1)-dimensional
# spaces. In particular, test whether repeated 00 or 11 has a simple
# spectral basis that could give nonnegative local subset transitions.
@lru_cache(None)
def tab(b):
    n = 1 << b
    idx = np.arange(n)
    tail = [a ^ (1 << (a.bit_length()-1)) if a else 0 for a in range(n)]
    w = np.zeros((n,n),dtype=np.int64)
    s = np.zeros_like(w)
    for k in range(2*b+2):
        bound = int(np.abs(w).max())
        for j in range(b):
            bound *= j+2
            assert bound < 2**63
            m = 1 << j
            v = w.reshape(n,-1,2*m)
            v[:,:,m] -= v[:,:,0]
            for i in range(j):
                z = 1 << i
                v[:,:,m:m+z] -= v[:,:,z:2*z]
        assert n*int(np.abs(w).max()) + comb(2*b+1,k) < 2**63
        for j in range(b):
            m = 1 << j
            v = w.reshape(-1,2*m,n)
            v[:,0,:] += v[:,m,:]
            for i in range(j):
                z = 1 << i
                v[:,z:2*z,:] += v[:,m:m+z,:]
        w *= -1
        w[idx,tail] += comb(2*b+1,k)
        if k == 2*b+1:
            assert not w.any()
            break
        t = 2**(2*b-k)
        assert t*int(np.abs(w).max()) + int(np.abs(s).max()) < 2**63
        s += t*w
    return s

def entry(word):
    a = c = 0
    for ch in word:
        a,c = 2*a + (ch in '-1'), 2*c + (ch in '+1')
    b = len(word)
    return S.Rational(int(tab(b)[a,c]),9**b)

P = {h:['+'*j+'0'+'+'*(h-j) for j in range(h+1)] for h in range(5)}
# Candidate suffix probes: equal bits and descending steps.
V = {}
for h in range(5):
    candidates = list(dict.fromkeys(['0'*j for j in range(h+1)] +
                                    ['1'*j for j in range(1,h+1)] +
                                    ['-'*j for j in range(1,h+1)]))
    H = S.Matrix([[entry(a+c) for c in candidates] for a in P[h]])
    piv = H.rref()[1]
    V[h] = [candidates[j] for j in piv]
    print("height",h,"probe rank",len(piv),"suffixes",V[h])

def transfer(h,ch):
    g = h + (ch=='+') - (ch=='-')
    C = S.Matrix([[entry(a+c) for c in V[h]] for a in P[h]])
    Y = S.Matrix([[entry(a+ch+c) for c in V[g]] for a in P[h]])
    return C.inv()*Y

for h in range(4):
    if len(V[h]) != h+1:
        continue
    A,B = transfer(h,'0'),transfer(h,'1')
    print("height",h,"00 eigenvalues",A.eigenvals(),"11 eigenvalues",B.eigenvals(),
          "commutator rank",(A*B-B*A).rank())
    print("00 Jordan blocks",[(J[0,0],J.rows) for J in A.jordan_cells()[1]])
    print("00+11 eigenvalues",(A+B).eigenvals())
    if h <= 2:
        print("00",A.tolist(),"11",B.tolist())
        print("+",transfer(h,'+').tolist())
        if h:
            print("-",transfer(h,'-').tolist())
```
