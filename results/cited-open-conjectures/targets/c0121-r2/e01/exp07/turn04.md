```python
from math import comb, gcd

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def conv(a,b):
    s = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            s[i+j] += x*y
    return s

# Recheck the turn-3 witness with ordinary integer lists (no digit packing).
# s,t indicate second terms on 36,38. The other K-s-t are on 18.
m,K = 64,33
total = [0]*4
for s in (0,1):
    for t in (0,1):
        k = s+t
        left = [0]*3
        for v in range(k+1):
            for u in range(K-k+1):
                term = C(K-k,u)*C(k,v)*C(u,K-2-v)*C(2-v,u-K+2)
                if term:
                    left[u+v-(K-2)] += term
        right = [1,s*(m+1)]
        for j,val in enumerate(conv(left,right)):
            total[j] += C(m,K-s-t)*val
print("turn-3 direct recheck:",total,"middle-square minus neighbor product:",
      total[1]**2-total[0]*total[2])

# Seek a strict valley using only 36 and 18, so M=p36*p18^m.
# Fix (a,b,c,d,e,f) exponents (1-K,H-1,-H,I,-m,m-K-I).
# s = whether 36 was assigned the second Ptolemy term.
# At c=f=1 the left half, after a shift z^(K-1), has coefficients
# s=0: (K*C(K-1,H), C(K,H));  s=1: (C(K-1,H), C(K-1,H-1)).
# Right half is C(m,I) + s*C(m,I+1)*z, since the e exponent is -m.
# Consequently the entire slice has only three positions, first q=K-m-2.
def exact(m,K,H,I):
    out = [0]*3
    for s,L in enumerate(([K*C(K-1,H),C(K,H)],
                           [C(K-1,H),C(K-1,H-1)])):
        R = [C(m,I),s*C(m,I+1)]
        weight = C(m,K-s)
        for t,v in enumerate(conv(L,R)):
            out[t] += weight*v
    return out

hits=0
small=[]
equal=[]
for m in range(1,65):
    for K in range(1,m+2):
        for H in range(K):
            g=K-H
            for I in range(m+1):
                # Multiply the exact entries by the same positive rational
                # (K-H)(I+1)/(C(m,K-1)*C(K-1,H)*C(m,I)).
                a=(m-K+2)*g*(I+1)
                b=(m-K+1+H)*(I+1)+(m-I)*g
                c=(m-I)*H
                if b<min(a,c):
                    hits+=1
                    if len(small)<5 or (a==c and len(equal)<3):
                        S=exact(m,K,H,I)
                        assert S[1]*a==S[0]*b and S[2]*a==S[0]*c
                        div=gcd(*S)
                        item=dict(m=m,K=K,H=H,I=I,
                                  fixed=(1-K,H-1,-H,I,-m,m-K-I),
                                  first_q=K-m-2,sequence=S,
                                  reduced=[x//div for x in S],
                                  lc_defect=S[1]**2-S[0]*S[2])
                        if len(small)<5:
                            small.append(item)
                        if a==c and len(equal)<3:
                            equal.append(item)
print("strict valleys in this restricted exponent grid m<=64:",hits)
print("first five by (m,K,H,I):",*small,sep="\n")
print("first symmetric valleys:",*equal,sep="\n")
```
