```python
from itertools import product
from collections import Counter
from functools import lru_cache
from math import comb

def transfer(q, r):
    # Kronecker substitution: each coefficient fits in one B-bit digit,
    # since the entire indexed sequence has only 2^(2*r*q-r) subsets.
    B = 2*r*q-r+1
    target = r*q
    mask = (1 << (B*(target+1))) - 1
    digit = (1 << B) - 1
    choose = [comb(q-1, x) for x in range(q)]
    I = (1,0,0,0,1,0,0,0,1)

    @lru_cache(None)
    def T(a, prev_c, w):
        out = [0]*9
        for s in range(3):
            for y in range(q):
                x = (a*y-(q//3)*prev_c*s-w) % q
                out[3*s+y%3] += (choose[x]*choose[y]) << (B*(x+y))
        return tuple(out)

    def mul(A, D):
        return tuple((A[i]*D[j]+A[i+1]*D[3+j]+A[i+2]*D[6+j]) & mask
                     for i in (0,3,6) for j in range(3))

    def close(A, D):
        return sum(A[i+j]*D[3*j+i//3] for i in (0,3,6) for j in range(3)) & mask

    def coeff(P, length):
        return (P >> (B*length)) & digit

    def counts(a, c, v, lam):
        M = Counter({(0,0): 1})
        for u in lam:
            ext = Counter({((h+u)%q,d+1): n for (h,d),n in M.items()})
            M.update(ext)
        by_d = [0]*(r+1)
        for h in sorted({h for h,d in M}):
            A = I
            for i in range(r-1):
                A = mul(A,T(a[i],c[i-1],h*v[i]%q))
            P = close(A,T(a[-1],c[-2],h*v[-1]%q))
            for d in range(r+1):
                by_d[d] += M[h,d]*coeff(P,target-d)
        return by_d
    return T, mul, close, coeff, I, counts

q,r = 9,5
T,mul,close,coeff,I,counts = transfer(q,r)
alphabet = tuple(product(range(1,q,3),range(3)))  # letters (a_i,c_{i-1})
mat = {u:T(*u,0) for u in alphabet}
stat = Counter()
zeros = []
best = None

def visit(prefix,A):
    global best
    for u in alphabet:
        word = prefix+(u,)
        if len(word)<r:
            visit(word,mul(A,mat[u]))
        else:
            n = coeff(close(A,mat[u]),r*q)
            stat['tested'] += 1
            if n==0:
                zeros.append(word)
            elif best is None or n<best[0]:
                best = (n,word)
visit((),I)
print("q=9 r=5, all ordered bases, marks omitted:",stat['tested'],
      "zero counts:",len(zeros),"first zero bases:",zeros[:4],
      "min positive and word (a_i,c_{i-1}):",best)

for q,r,a,c,v,lam in [
    (9,5,[1]*5,[0]*5,[1]*5,[1]*5),
    (9,5,[1]*5,[0]*5,[0,1,8,2,7],[1,2,4,5,8]),
    (9,5,[1,4,7,1,4],[1,2,0,2,1],[0,1,8,2,7],[1,2,4,5,8]),
    (9,7,[1]*7,[0,0,0,1,0,0,0],[1]*7,[1,1,2,2,4,4,8]),
    (27,5,[1,10,19,1,10],[2,1,2,0,1],[0,1,26,9,13],[1,2,10,19,26])
]:
    by_d = transfer(q,r)[-1](a,c,v,lam)
    print("q,r,a,c,v,lambda =",q,r,a,c,v,lam,
          "indexed counts by number of marks =",by_d,"total =",sum(by_d))
```
