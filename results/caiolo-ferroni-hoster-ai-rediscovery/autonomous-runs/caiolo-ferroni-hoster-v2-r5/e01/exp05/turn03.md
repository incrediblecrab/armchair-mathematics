```python
from functools import cache
from math import prod

# Clear all Gaussian denominators with B_6, where
# P_b(X)=prod_{h<b}(X-q^h) and B_b=P_b(q^b).
# Group flags by their first rank a and last rank b:
# B_6 f(T)=(B_6/B_b) prod_j [i_{j+1}:i_j]_q
#           * (P_a(X)-P_a(Y)) * prod_{a<=h<b}(X-q^h),
# with X=q^d and Y=q^s.
flags = [tuple(i+1 for i in range(6) if T>>i & 1) for T in range(64)]
stable = [S for S in range(32) if not S & (S<<1)]
W = [tuple(sum((-1)**(6-j-len(I)) for S in stable
               if S.bit_count()==j and not S&T) for j in range(4))
     for T,I in enumerate(flags)]
pairs = [(a,b) for a in range(1,7) for b in range(a,7)]

def make_eval(q):
    Q = [q**i for i in range(9)]
    B = [prod(Q[b]-Q[h] for h in range(b)) for b in range(7)]
    @cache
    def G(b,a):
        return prod(Q[b]-Q[h] for h in range(a))//B[a]
    A = {ab:[0]*4 for ab in pairs}
    for T,I in enumerate(flags[1:],1):
        a,b = I[0],I[-1]
        k = B[6]//B[b] * prod(G(v,u) for u,v in zip(I,I[1:]))
        for j in range(4):
            A[a,b][j] += k*W[T][j]
    cols = list(zip(*(A[ab] for ab in pairs)))
    empty = [B[6]*w for w in W[0]]
    def evaluate(X,Y):
        px=py=1
        z=[]
        for a in range(1,7):
            px *= X-Q[a-1]
            py *= Y-Q[a-1]
            v = px-py
            z.append(v)
            for h in range(a,6):
                v *= X-Q[h]
                z.append(v)
        return tuple(e+sum(c*w for c,w in zip(col,z)) for e,col in zip(empty,cols))
    return evaluate,B[6]

def disc(g):
    a,b,c,d=g
    return (b*c)**2-4*a*c**3-4*b**3*d-27*(a*d)**2+18*a*b*c*d

def differences(v):
    out=[]
    while v:
        out.append(v[0])
        v=[b-a for a,b in zip(v,v[1:])]
    return out

# For s<=5 put X=q^8+v, Y=q^s.
# For s>=6 put Y=q^6+u, X=q^2*Y+v. Every admissible (d,s)
# gives nonnegative integer u,v, so nonnegative Newton coefficients
# on this larger integer orthant suffice; no power rounding is needed.
# The cleared gamma entries have total (u,v)-degree <=6. Their q-degree
# is <= max_b (36-b^2 + b(b-1)/2 + 8b) = 63, since the internal
# Gaussian flag product has degree at most b(b-1)/2.
# Thus the cleared discriminant has total (u,v)-degree <=24 and
# q-degree <=252. Include one extra difference in each bound as a check.
columns={}
for q in range(2,256):
    ev,B6=make_eval(q)
    if q==2:
        assert ev(q**8,q)==tuple(B6*g for g in
            (264273920,1932049344,2196522664,225103816))
    for s in range(1,6):
        vals=[disc(ev(q**8+v,q**s)) for v in range(26)]
        nv=differences(vals)
        assert nv[25]==0
        for j in range(25):
            columns.setdefault((s,0,j),[]).append(nv[j])
    # For each v compute all forward u differences at u=0, then
    # difference the resulting columns in v to get the mixed expansion.
    tri=[differences([disc(ev(q**2*(q**6+u)+v,q**6+u))
                      for u in range(26-v)]) for v in range(26)]
    for i in range(26):
        mixed=differences([tri[v][i] for v in range(26-i)])
        assert mixed[-1]==0
        for j,c in enumerate(mixed[:-1]):
            columns.setdefault((6,i,j),[]).append(c)

for s in range(1,7):
    neg=pos=zero=0
    bad=[]
    maxdeg=-1
    for (branch,i,j),v in columns.items():
        if branch!=s: continue
        cq=differences(v)
        assert cq[253]==0
        for k,c in enumerate(cq[:253]):
            if c:
                maxdeg=max(maxdeg,k)
            if c<0:
                neg+=1
                if len(bad)<8: bad.append((i,j,k))
            elif c>0: pos+=1
            else: zero+=1
    const=columns[s,0,0][0]
    print("s =",s if s<6 else ">=6", "Newton coefficients (-,0,+)",(neg,zero,pos),
          "max q-degree",maxdeg,"positive constant",const>0,"first negatives",bad)
    if not neg and const>0:
        print("CERTIFIED: positive cubic discriminant on the entire branch.")
```
