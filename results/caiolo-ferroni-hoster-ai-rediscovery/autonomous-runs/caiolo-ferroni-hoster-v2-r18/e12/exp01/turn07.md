```python
from itertools import combinations
from functools import lru_cache
from fractions import Fraction as F
from math import comb

# Independent flag computation. A flat of the spike either avoids the tip
# in its span (graph) or contains it (apex). Each flag switches at most once.
# Coordinates of f_base(R) multiply e_0(s),...,e_5(s),D.
@lru_cache(None)
def baseflag(R):
    R=tuple(R)
    b=[0]*7
    for j in range(len(R)+1):
        m=R[j-1] if j else 0
        if m==5:
            assert j==len(R)
            for h in (5,6):
                a=1; v=h
                for u in reversed(R[:j-1]):
                    a*=comb(v,u); v=u
                if h==5: b[5]+=a; b[6]-=6*a
                else: b[6]+=a
        else:
            a=1; v=m
            for u in reversed(R[:max(0,j-1)]):
                a*=comb(v,u); v=u
            v=m
            for u in R[j:]:
                if u==1 or u-1<v:
                    a=0; break
                a*=comb(6-v,u-1-v); v=u-1
            b[m]+=a
    return b

def cone_flags(f,r):
    flags=[]
    for mask in range(1<<r):
        R=[i+1 for i in range(r) if mask>>i&1]
        z=[[0]*len(f(())) for _ in range(r+1)]
        for j in range(len(R)+1):
            k=R[j-1] if j else 0
            ranks=tuple(sorted(set(R[:j]+[u-1 for u in R[j:]])-set((0,r))))
            z[k]=[a+b for a,b in zip(z[k],f(ranks))]
        flags.append(z)
    # Subset Mobius inversion: beta_R = sum_{U subset R} (-1)^|R-U| f_U.
    for i in range(r):
        for m in range(1<<r):
            if m>>i&1:
                for a,b in zip(flags[m],flags[m^(1<<i)]):
                    for j,v in enumerate(b): a[j]-=v
    G=[[[0]*(r//2+1) for _ in range(len(f(())))] for _ in range(r+1)]
    for S in range(1<<(r-1)):
        if S&(S<<1): continue
        beta=flags[((1<<r)-1)^S]
        for k,row in enumerate(beta):
            for i,v in enumerate(row): G[k][i][S.bit_count()]+=v
    return G

G=cone_flags(baseflag,6)
def transform(j,hi):
    # Coefficient of e_j(s-2) in 6*gamma at D=0 or e5(s)/6.
    return [[sum(6*comb(6-j,i-j)*2**(i-j)*G[k][i][h] for i in range(j,6))+
             hi*comb(6-j,5-j)*2**(5-j)*G[k][6][h] for h in range(4)] for k in range(7)]
def shift(v,L):
    return [[sum(comb(i,k)*L**(i-k)*v[i][h] for i in range(k,7))
             for h in range(4)] for k in range(7)]
rows={(hi,j):shift(transform(j,hi),2) for hi in (0,1) for j in range(6)}

def value(g,t):
    if t is None: return g[-1]
    n,d=t.numerator,t.denominator
    return sum(c*n**i*d**(3-i) for i,c in enumerate(g))
def summary(t,sg):
    vals=[sg*value(g,t) for arr in rows.values() for g in arr]
    strict=[sg*value(rows[hi,0][k],t) for hi in (0,1) for k in (0,6)]
    return min(vals),sum(v>0 for v in vals),min(strict)
for t,sg in [(F(0),1),(F(-105,2048),-1),(F(-1,16),-1),(F(-103,128),1),(F(-1),1),(None,1)]:
    print("cut",str(t) if t is not None else "cubic leading coefficient",
          "(min signed coefficient, #strict of 84, min strict endpoint anchor)",
          summary(t,sg),flush=True)

def specialize(s,D):
    E=[1]
    for v in s:
        E=[a+v*b for a,b in zip(E+[0],[0]+E)]
    return [[sum(c*y[h] for c,y in zip(E[:6]+[D],G[k])) for h in range(4)] for k in range(7)]
A=specialize([2]*6,32)
assert A==[[0,155,3174,1891],[0,768,5544,0],[0,1464,3960,2496],[0,1415,5480,0],
           [0,760,7160,2960],[0]*4,[155,4017,8411,1415]]
print("64 cone rank-selected flag counts reproduce all 28 coefficients for binary spike;",
      "Q=2 gamma", [sum(a[i]*2**k for k,a in enumerate(A)) for i in range(4)])
for t,sg in [(F(0),1),(F(-105,2048),-1),(F(-103,128),1),(None,1)]:
    assert summary(t,sg)[0]>=0 and summary(t,sg)[2]>0
print("all finite slope sets of sizes >=2: signs +,-,+ at rational cuts and negative at -infinity;"
      " holds for J and all real Q>=2")
```
