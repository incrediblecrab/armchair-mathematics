```python
from math import comb
from time import monotonic

# P_n(t) = G_n(q*t). All coefficients, root brackets and signs are integers.
# First isolate P_d(-t) recursively, using the preceding dimension only to
# propose bracket endpoints. Then test cuts just beyond its roots against
# every prefix separately, without even adding the positive P_d contribution.

def experiment(q, D, bits=88):
    start = monotonic()
    den = 1 << bits
    gauss = [[1]]
    for n in range(1,D+1):
        a = gauss[-1]
        gauss.append([1]+[a[i-1]+q**i*a[i] for i in range(1,n)]+[1])
    P = [(1,), (1,)]
    prev = []
    cuts_checked = prefix_checks = 0

    def ev(a, m):
        v = a[-1]
        for j,c in enumerate(reversed(a[:-1]),1):
            v = (c << (bits*j)) - m*v
        return v

    for d in range(1,D+1):
        if d>=3:
            a = P[d]
            g = len(a)-1
            right = prev[:]
            if g > len(right):
                m = 2*right[-1] if right else den
                while (-1)**g * ev(a,m) <= 0:
                    m *= 2
                right.append(m)
            assert len(right)==g
            mids = []
            for j,(lo,hi) in enumerate(zip([0]+right,right),1):
                sign = (-1)**j
                assert sign*ev(a,lo)<0<sign*ev(a,hi), ("bracket",q,d,j)
                while hi-lo>1:
                    m = (lo+hi)//2
                    if sign*ev(a,m)>0: hi=m
                    else: lo=m
                assert sign*ev(a,hi)>0
                mids.append(hi)
            prev = mids
            for j,m in enumerate(mids[:d//2-1],1):
                s = (-1)**(j+1)
                vals = [ev(p,m) for p in P]
                k = d//2-1
                pref = 0
                for i in range(1,d):
                    gap = k-(len(P[i])-1)-(len(P[d-i])-1)
                    assert gap>=0
                    pref += (gauss[d][i]*vals[i]*vals[d-i]) << (bits*gap)
                    if s*pref<=0:
                        print("PREFIX SIGN MISS",q,d,j,i,"cut/q =",m,"/",den,
                              "negative prefix alone is not a matroid",flush=True)
                        return
                    prefix_checks+=1
                cuts_checked+=1
            if d in (32,48,64,80,96,D):
                print("PASS q,d",q,d,"cumulative cuts,prefix signs",
                      cuts_checked,prefix_checks,"seconds",round(monotonic()-start,1),
                      flush=True)
        if d==D: break
        v = [x*q**d for x in P[d]]
        v += [0]*(1+d//2-len(v))
        for i in range(1,d//2+1):
            h = q*gauss[d][i]*(q**(d-i)+(q**i if 2*i!=d else 0))
            b,c = P[i],P[d-i]
            prod = [0]*(len(b)+len(c)-1)
            for l,x in enumerate(b):
                for j,y in enumerate(c):
                    prod[l+j]+=x*y
            for j,x in enumerate(prod): v[j+1]+=h*x
        assert v[0]==q**comb(d+1,2)
        P.append(tuple(v))

for q,D in ((2,100),(4,84),(3,84),(16,64)):
    experiment(q,D)
```
