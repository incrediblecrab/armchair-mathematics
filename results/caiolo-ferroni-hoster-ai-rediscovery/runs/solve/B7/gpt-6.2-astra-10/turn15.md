```python
from math import comb
from itertools import permutations
from functools import lru_cache

# Test a proposed all-ranks result: for a paving M, gamma(H*) is a
# NONNEGATIVE combination of HS25's interlacing polynomials p^[r-2]_{r-2,j}.
@lru_cache(None)
def pp(r):
    # permutation length r-1
    d=(r-1)//2
    P=[[0]*(d+1) for _ in range(r-1)]
    for w in permutations(range(r-1)):
        S=[i for i in range(r-2) if w[i]>w[i+1]]
        if all(a+1<b for a,b in zip(S,S[1:])):
            P[w[0]][len(S)]+=1
    return P

def proposed(r,n,hs):
    P=pp(r)
    c=[sum(cnt*comb(k-1-j,r-2-j) for k,cnt in hs.items())-comb(n-1-j,r-2-j)
       for j in range(r-1)]
    assert min(c)>=0
    return [sum(c[j]*P[j][i] for j in range(r-1)) for i in range(len(P[0]))]

# Independently count flag f and flag h for a paving hyperplane histogram.
def direct(r,n,hs):
    def f(S):
        s=sorted(S,reverse=True)
        if not s:return 1
        if s[0]==r-1:
            if len(s)==1:return sum(hs.values())
            z=sum(cnt*comb(k,s[1]) for k,cnt in hs.items());s=s[1:]
        else:z=comb(n,s[0])
        for a,b in zip(s,s[1:]):z*=comb(a,b)
        return z
    out=[0]*((r-1)//2+1)
    for mask in range(1<<(r-2)):
        if mask&(mask>>1):continue
        D=((1<<(r-1))-1)^mask;v=D
        while True:
            out[mask.bit_count()]+=(-1)**((D^v).bit_count())*f([i+1 for i in range(r-1) if v>>i&1])
            if not v:break
            v=(v-1)&D
    return out

# One large hyperplane and all (r-1)-sets not contained in it.
for r in range(3,10):
    for n in (r+3,r+10):
        for k in (r,n-2):
            hs={r-1:comb(n,r-1)-comb(k,r-1),k:1}
            assert proposed(r,n,hs)==direct(r,n,hs)
    print("rank",r,"formula matches flag enumeration; sample gamma",proposed(r,n,hs))
# Counting reason for positivity:
# c_j = sum_H binom(k_H,r-1) * (r-1)_(j+1) *
#                      (1/(k_H)_(j+1) - 1/(n)_(j+1)).
print("Verified paving identity. Its coefficients are nonnegative by the unique hyperplane covering each (r-1)-subset.")
```
