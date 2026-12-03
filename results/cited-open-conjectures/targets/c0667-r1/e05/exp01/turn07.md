```python
from fractions import Fraction
from itertools import groupby
from math import floor, ceil

# Turn 5 certified >200 without refinement throughout n=72,...,198.
# Resolve the exact <=200 sublevel set in its remaining orders, and
# certify the runner-up margin rather than ranking by upper bounds alone.
S = 1 << 144
Q = 2*S
Q2 = Q*Q

def isolate(test):
    l, h = 0, 16*S
    while h-l > 1:
        m = (l+h)//2
        if test(2*m+1):
            l = m
        else:
            h = m
    return l

def comparator(n,j):
    h = n//2-j
    def pd(z,s):
        u,v = 1,z-s*Q
        for _ in range(h-1):
            if v <= 0:
                return False
            u,v = v,z*v-Q2*u
        return z*v-j*Q2*u > 0
    a,b = [isolate(lambda z: not pd(z,s)) for s in (1,-1)]
    return a,b

def code(t,k,d,via):
    leaf = lambda m: ((),)*m
    node = lambda C: tuple(sorted(C))
    H = leaf(k)
    for _ in range(d):
        H = (H,)
    A = node(H+((leaf(t-1),),)*(t-1))
    B = node(H+leaf(t-1))
    A = node(((A,),)+leaf(t-1-via))
    return ((A,) if via else A), (node((B,)+leaf(t-1)),)

def handle(z,k,d):
    zz=z*z
    if not d:
        return zz-k*Q2,z,0
    u,v = z,zz-k*Q2
    neg = int(v<0)
    for _ in range(d-1):
        u,v = v,z*v-Q2*u
        neg += (u<0)!=(v<0)
    p,e = z*v-Q2*u,v
    return (p,e,neg) if e>0 else (-p,-e,neg)

def limb_pd(z,t,k,d):
    base,e,neg = handle(z,k,d)
    f=z*z-t*Q2
    return not neg and f>0 and base*z*f > t*e*Q2*(f+Q2)

def count(z,t,k,d,via):
    base,e,neg = handle(z,k,d)
    f=z*z-t*Q2
    g=z*f
    neg=2*neg+(t-1)*int(g<0)
    A,E = base*g-(t-1)*e*Q2*(f+Q2),e*g
    if E<0: A,E=-A,-E
    B,F = base*z-(t-1)*e*Q2,e*z
    u,v = 1,A
    neg += v<0
    path=[(z,1),(z*z-(t-1-via)*Q2,z)]
    if via: path.append((z,1))
    path.extend([(z,1),(z*z-(t-1)*Q2,z),(B,F)])
    for p,q in path:
        u,v,E = v,p*v-Q2*E*q*u,q
        neg += (u<0)!=(v<0)
    return neg

def roots(t,k,d,via):
    ct=lambda z:count(z,t,k,d,via)
    u,v=[isolate(lambda z:ct(z)>=rank) for rank in (1,2)]
    assert [ct(z) for z in (2*u+3,2*u+1,2*v+3,2*v+1)]==[0,1,1,2]
    return u,v

rows=[]
total=coarse=0
for n in range(38,72,2):
    j=next(j for end,j in [(40,7),(48,8),(56,9),(64,10),(74,11)] if n<=end)
    a,b=comparator(n,j)
    c=a-b
    seen=set()
    for t in range(2,13):
        s=(n-t*(t+3))//2-1
        for k in range(s+1):
            d=s-k
            center=None
            for via in (0,1):
                key=code(t,k,d,via)
                if key in seen: continue
                seen.add(key)
                total+=1
                if center is None:
                    center=isolate(lambda z:not limb_pd(z,t,k,d))
                w=100*(c+1)
                probes=(2*(center-w)+1,2*(center+w)+1)
                if probes[0]>0 and all(count(z,t,k,d,via)==1 for z in probes):
                    coarse+=1
                    continue
                u,v=roots(t,k,d,via)
                lo,hi=Fraction(u-v-1,c+1),Fraction(u-v+1,c-1)
                assert lo>200 or hi<200
                if hi<200:
                    rows.append((lo,hi,(n,t,k,d,via,j),u,v,a,b))

assert rows
rows.sort(key=lambda r:r[1])
assert all(rows[0][1]<r[0] for r in rows[1:])
print("orders 38..70, distinct, certified >200, certified <200:",
      total,total-len(rows),len(rows))
for lo,hi,rec,*_ in sorted(rows,key=lambda r:r[2]):
    print("below 200:", rec, "ratio in millionths:",
          floor(lo*10**6),ceil(hi*10**6))
lo,hi,rec,u,v,a,b=rows[0]
print("minimum for n>=38:",rec,"denominator",Q,
      "root interval numerators [l,l+2], T then C:",
      [2*w+1 for w in (u,v,a,b)])
print("minimum, ratio in billionths:", floor(lo*10**9),ceil(hi*10**9))

# Short decimal certificates for the seed and the closest new case.
for n,t,k,d,j in [(36,2,6,6,7),(28,2,5,3,6)]:
    a,b=comparator(n,j)
    for via in (0,1):
        u,v=roots(t,k,d,via)
        gaps=[]
        for delta in (u-v,a-b):
            gaps.append(((delta-1)*10**18//S,-(-(delta+1)*10**18//S)))
        print("n,t,k,d,via,j:",(n,t,k,d,via,j),
              "T and optimal-comet gaps times 10^18:",gaps)
```
