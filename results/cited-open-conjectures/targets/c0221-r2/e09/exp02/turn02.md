```python
from itertools import chain

def combine(terms):
    out = {}
    for key, coeff in terms:
        out[key] = out.get(key, 0) + coeff
    return {k:v for k,v in out.items() if v}

def certify(t):
    m, b = 2*t+1, (7*t+2)//2
    r = (0,t,2*t)
    center = b-2*t

    # s,v are the second-row exponents of columns 2,3.
    # raw=True eliminates just the mixed 12,13 sources.
    def terms(i,j,s,v,raw):
        i,j = sorted((i,j))
        B,C = (('B',v),1), (('C',s),1)
        def E(x,sign):
            if raw:
                return [(('E',x),sign)]
            return [(('intercept',),sign), (('slope',),sign*x)]
        if (i,j)==(0,0):
            if raw:
                return [(('A',s,v),1)]
            return [B,C,(('intercept',),2),(('slope',),b+s-v)]
        if (i,j)==(1,1): return [B]
        if (i,j)==(2,2): return [C]
        if (i,j)==(1,2): return E(s,1)
        if (i,j)==(0,1): return [(B[0],-1)]+E(s,-1)
        return [(C[0],-1)]+E(b-v,-1)

    def equation(j,a,s,v,raw):
        u=(a,s,v)
        h=b-sum(u)
        assert 0<=h<=m and all(0<=u[i]<=r[i]+m*(i==j) for i in range(3))
        return combine(chain.from_iterable(
            terms(i,j,s+h*(i==1),v+h*(i==2),raw) for i in range(3)))

    # Upper certificate: differences of actual rows identify every first
    # difference of E with the same one, at index center.
    seen=set()
    for s in range(t+1):
        for v in range(2*t+1):
            a=center-s
            p=s+2*t-v+1
            L=equation(0,a,s,v,True)
            U=equation(0,a-1,s,v,True)
            diff=combine(list(U.items())+[(k,-c) for k,c in L.items()])
            assert diff==combine([(('E',p),-1),(('E',p-1),1),
                                  (('E',center),1),(('E',center-1),-1)])
            seen.add(p)
    assert seen==set(range(1,3*t+2))

    # Lower certificate: arbitrary B(v), C(s), intercept and slope satisfy
    # every order-m equation with the proposed six source arrays.
    rows=0
    for j in range(3):
        w=[r[i]+m*(i==j) for i in range(3)]
        for s in range(w[1]+1):
            for v in range(w[2]+1):
                for a in range(max(0,b-s-v-m),min(w[0],b-s-v)+1):
                    assert not equation(j,a,s,v,False)
                    rows+=1

    # Read each order-2m map on this parametrization from its actual source.
    # The complete pencil is determined by these three identities.
    for s in range(t+1):
        for v in range(2*t+1):
            h=b-s-v
            assert 0<=h<=2*m
            Y=[combine(terms(i,i,s+h*(i==1),v+h*(i==2),False)) for i in range(3)]
            assert Y[0]==combine([(('B',v),1),(('C',s),1),
                                  (('intercept',),2),(('slope',),b+s-v)])
            assert Y[1]=={('B',v):1} and Y[2]=={('C',s):1}

    return (t,rows,len(seen),3*t+4,(3*t+1,2*t+1,t+1),3*t+1,3)

print("t, order-m rows verified, slope indices certified, dim H, isolated ranks, classical/formal rank, nullity")
for t in (1,2,3,4,5,6,8,12,16,24,32):
    print(certify(t),flush=True)
```
