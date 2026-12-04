```python
from fractions import Fraction as F
from itertools import combinations
from collections import defaultdict, Counter
from math import gcd, prod, isqrt
from hashlib import sha256
import numpy as np

def sq(n):
    return n >= 0 and isqrt(n)**2 == n

# Enumerate ALL reciprocal maps between primitive sextuples of span <=56
# in both coordinates, including maps whose pole lies inside the source.
# Translate the images of s=0,L to 0,V, reflecting if necessary so V>0.
# If the first interior source index i maps to U, then
# t(s)=s*V*U*(L-i)/(i*L*(V-U)+s*(U*L-i*V)).
edges = {}
raw = 0
for L in range(5,57):
    ii = np.arange(1,L-3,dtype=np.int32)[:,None,None]
    ss = np.arange(2,L,dtype=np.int32)[None,None,:]
    for V in range(1,57):
        us = [u for u in range(V-56,57) if u not in (0,V)]
        if not us:
            continue
        uu = np.array(us,dtype=np.int32)[None,:,None]
        A = ii*L*(V-uu)
        B = uu*L-ii*V
        num = ss*V*uu*(L-ii)
        den = A+ss*B
        valid = (ss>ii) & (B!=0) & (den!=0) & (num%np.where(den!=0,den,1)==0)
        for ip,up in zip(*np.nonzero(valid.sum(axis=2)>=3)):
            i=int(ip)+1; U=us[up]
            c=F(i*L*(V-U),U*L-i*V)
            js=(np.flatnonzero(valid[ip,up])+2).tolist()
            ts={j:int(num[ip,up,j-2])//int(den[ip,up,j-2]) for j in js}
            for mid in combinations(js,3):
                S=(0,i,*mid,L)
                t=(0,U,*(ts[j] for j in mid),V)
                lo=min(t); hi=max(t)
                if hi-lo>56 or gcd(*S)!=1 or gcd(*t)!=1:
                    continue
                raw+=1
                if not sq(prod(c.numerator+s*c.denominator for s in S)):
                    continue
                K=V*(c+L)/L
                D=-K*c; E=K-lo
                if D<0:
                    D=-D; E=hi-lo-E
                T=tuple(sorted(D/(c+s)+E for s in S))
                assert all(x.denominator==1 for x in T)
                assert (S,c) not in edges
                edges[S,c]=(D,E,tuple(map(int,T)))

C=defaultdict(set)
for S,c in edges:
    C[S].add(c)
def ref(S):
    return tuple(S[-1]-s for s in reversed(S))
def canon(S):
    return min(S,ref(S))
canonical=sorted(S for S in C if S==canon(S))
assert all(ref(S) in C for S in C)
assert all(T in C for D,E,T in edges.values())
print("primitive oriented maps before point test",raw,"after",len(edges))
print("source shapes",len(C),"up to reflection",len(canonical),
      "centers per oriented shape",dict(sorted(Counter(map(len,C.values())).items())))
print("self vs distinct up to reflection",
      dict(Counter(canon(S)==canon(T) for (S,c),(D,E,T) in edges.items())))
print("symmetric sources",[S for S in canonical if S==ref(S)])
print("source list SHA256",sha256(repr(canonical).encode()).hexdigest())
print("canonical source shapes: 5 nonzero indices / centers")
for S in canonical[:240]:
    print(",".join(map(str,S[1:])),":",",".join(map(str,sorted(C[S]))))

# Probe every such map with the branch points, all other compact-map
# centers now known on that source, and the two old infinities.
from sympy import factorint
wins=[]; six=[]; ratios=0
for (S,c),(D,E,T) in edges.items():
    X=C[S]|{-F(s) for s in S}
    Z={D/(x-c)-E for x in X if x!=c}|{-E}
    for z in Z:
        assert sq(prod(z.numerator+t*z.denominator for t in T))
        ratios+=1
        for b in range(1,56//max(T)+1):
            for g in (b,-b):
                R=g*z
                A,B=R.numerator,R.denominator
                vals=[A+B*g*t for t in T]
                v=max(vals)
                if v<=0 or not all(sq(v*n) for n in vals):
                    continue
                d=prod(int(p) for p,e in factorint(v).items() if e%2)
                for h in range(-min(0,g*max(T)),57-max(0,g*max(T))):
                    a,q=d*(A-B*h),d*B
                    H=tuple(j for j in range(57) if sq(a+q*j))
                    assert all(h+g*t in H for t in T)
                    record=(len(H),a,q,H,S,c,T,z,g,h)
                    six.append(record)
                    if len(H)>=13: wins.append(record)
print("transported ratios tested",ratios,"six-required-hit placement scores",
      dict(sorted(Counter(v[0] for v in six).items())))
print("best",max(six,default=None),"wins",wins[:5])
```
