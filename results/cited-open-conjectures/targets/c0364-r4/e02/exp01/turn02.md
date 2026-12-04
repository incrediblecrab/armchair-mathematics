```python
from collections import Counter
from functools import lru_cache
from math import comb
from random import Random

# Independent Pieri model: i,j,l are the numbers of boxes placed below
# the long first row in the factors of respective sizes a,b,c.
# Their weight generating function, for m=i+j+l-r-s, is h_m*s_(r,s).
# Write (i,j,l)=u+w, where u is the h_m weight and w the s_(r,s) weight.

@lru_cache(maxsize=100000)
def box_count(widths, lo, hi):
    def B(n):
        return comb(n+3,3) if n >= 0 else 0
    x,y,z = (v+1 for v in widths)
    def prefix(n):
        return (B(n)-B(n-x)-B(n-y)-B(n-z)
                +B(n-x-y)+B(n-x-z)+B(n-y-z)-B(n-x-y-z))
    return prefix(hi)-prefix(lo-1)

def layers(X,M=1,cap=None):
    a,b,c,o,p,q,r,s = (M*v for v in X)
    W = r+s
    U1,U2,U3 = min(r,a),min(r,b),min(r,c)
    total = ground = 0
    for w1 in range(max(0,o-p,W-U2-U3),min(U1,W)+1):
        for w2 in range(max(0,W-w1-U3),min(U2,W-w1)+1):
            w3 = W-w1-w2
            # GL3 weight multiplicity is one plus the number of inner layers.
            roof = min(s,r-s,w1,w2,w3,r-w1,r-w2,r-w3)
            shift = max(0,o-w1)
            widths = tuple(sorted((a-w1-shift,b-w2,c-w3)))
            ways = box_count(widths,q-shift,p-shift)
            assert ways > 0
            ground += ways
            total += ways*(1+roof)
            if cap is not None and total >= cap:
                return cap,None
    return total,ground

def direct(X,M):
    a,b,c,o,p,q,r,s = X
    S=a+b+c
    t=2*S
    lam=(t+S-o,S-o,b+c,c,0)
    nu=(2*t+S-o,t+S-o,S,b+c,c)
    target=tuple(M*z for z in (t+p,t+q,r,s))
    cells=[(i,j) for i in range(5) for j in range(M*nu[i],M*lam[i],-1)]
    used=[0]*4
    board={}
    def rec(k):
        if k==len(cells):
            return 1
        i,j=cells[k]
        ways=0
        for z in range(board.get((i-1,j),-1)+1, board.get((i,j+1),3)+1):
            if used[z]==target[z] or (z and used[z]==used[z-1]):
                continue
            used[z]+=1
            board[i,j]=z
            ways+=rec(k+1)
            del board[i,j]
            used[z]-=1
        return ways
    return rec(0)

def tails(S):
    contents=[(p,q,r,S-p-q-r)
              for p in range(S+1) for q in range(min(p,S-p)+1)
              for r in range((S-p-q+1)//2,S-p-q+1)]
    for a in range(1,S-1):
        for b in range(1,S-a):
            for o in range(a+1):
                for rest in contents:
                    yield (a,b,S-a-b,o)+rest

def feasible_roof(X,h_num,h_den):
    a,b,c,o,p,q,r,s=X
    h,d=h_num,h_den
    if h>d*min(s,r-s):
        return False
    lo=(max(h,d*(o-p)),h,h)
    hi=tuple(min(d*v,d*r-h) for v in (a,b,c))
    return all(x<=y for x,y in zip(lo,hi)) and sum(lo)<=d*(r+s)<=sum(hi)

rng=Random(17091)
for S in range(3,8):
    for X in rng.sample(list(tails(S)),12):
        for M in (1,2):
            assert layers(X,M)[0]==direct(X,M), (X,M)
print("Independent word checks of Pieri/weight-layer model: 120", flush=True)

total=Counter()
types=Counter()
active=Counter()
examples={}
for S in range(3,19):
    row=Counter()
    for X in tails(S):
        row["tested"]+=1
        H,N=layers(X,cap=4)
        if H!=3:
            continue
        vals=tuple(layers(X,M)[0] for M in range(7))
        law=("L" if vals==tuple(2*M+1 for M in range(7)) else
             "Q" if vals==tuple(comb(M+2,2) for M in range(7)) else "EXCEPTION")
        if law=="EXCEPTION":
            print(law,X,"t",2*S,"H(0..6)",vals,flush=True)
            raise SystemExit
        row[law]+=1
        types[N,law]+=1
        if X[3] and X[7]:
            active[N,law]+=1
        examples.setdefault((N,law),X)
        if N==3:
            # Positive real roof is feasible iff height 1/3 is feasible:
            # the box-sum tests have integral breakpoints and slopes at most 3.
            assert not feasible_roof(X,1,3), X
    total.update(row)
    if S==12:
        assert total==Counter(tested=91625,Q=105,L=1468), total
    print(S,dict(row),flush=True)
print("TOTAL",dict(total))
print("(ground cardinality,law)",dict(types))
print("positive o,r,s",dict(active))
print("witness parameters",examples)
```
