```python
from itertools import product, combinations_with_replacement

# One certificate scheme for every positive twin multiplicity:
# f=1 means exactly one, f=2 means every f>=2.
def valid(values):
    if len(values) == 1:
        return values[0] >= 0
    for _ in range(4):
        if values[0] < 0:
            return False
        values = [b-a for a,b in zip(values, values[1:])]
    assert values == [0]
    return True

def intervals(n, ray):
    # Endpoints encode twice an attachment count as alpha*n+beta.
    if not ray:
        return [((0,2*i),) for i in range(1,n+1)]
    return [((0,2),), ((0,4),(1,0)), ((1,0),(2,-2)), ((2,0),)]

def val(endpoint,n):
    a,b=endpoint
    return a*n+b

def certificate(k0,s,ray):
    ks = range(k0,k0+(5 if ray else 1))
    rows = []
    for f,A,C in product((1,2),intervals(k0,ray),intervals(k0+s,ray)):
        def test(t,top):
            for i,j in product(A,C):
                values,slopes=[],[]
                for k in ks:
                    h=k+s
                    a,c=val(i,k),val(j,h)
                    z=8*h+t if top else t
                    K,H=8*k-z,8*h-z
                    V=32*(a*(K-4*a)*H+c*(H-4*c)*K)
                    values.append(z*(8-z)*K*H+f*V)
                    slopes.append(V)
                if not valid(values) or (f==2 and not valid(slopes)):
                    return False
            return True
        def bound(limit,sign,top=False):
            return next((t for t in range(limit,0,-1) if test(sign*t,top)),0)
        rows.append((f,A[0],C[0],bound(24,1,True),
                     bound(min(24,8*k0-1),1),bound(24,-1)))

    worst=None
    for L,M in combinations_with_replacement(rows,2):
        f,A,C,Y1,P1,N1=L
        g,B,D,Y2,P2,N2=M
        Y,P,N=max(Y1,Y2),max(P1,P2),max(N1,N2)
        # A principal subgraph with just f,g gateways suffices to LOWER-bound
        # the full Perron root, even if an actual multiplicity is larger.
        for t in range(24,Y,-1):
            values=[]
            for k in ks:
                h=k+s
                a,b,c,d=val(A,k),val(B,k),val(C,h),val(D,h)
                K,H=8*s+t,t
                values.append(16*((f*a+g*b)**2*h*H+(f*c+g*d)**2*k*K)
                              -(8*h+t-8)*(f+g)*k*h*K*H)
            if valid(values):
                Y=t
                break
        score=16*Y+P*P+N*N-64*(3-s)
        if worst is None or score<worst[0]:
            worst=(score,(Y,P,N),L[:3],M[:3])
    return len(rows)*(len(rows)+1)//2,worst

global_min=None
for k0 in range(1,9):
    for s in (0,1):
        ray=k0==8
        pairs,worst=certificate(k0,s,ray)
        print("k",">=8" if ray else k0,"h-k",s,"type pairs",pairs,
              "min certified 64*(2m-lambda1^2-(lambda2+1)^2)",worst[0],
              "witness bounds",worst[1],flush=True)
        if global_min is None or worst[0]<global_min[0]:
            global_min=(worst[0],k0,s,worst[1:])
print("GLOBAL uniform trace margin (numerator over 64):",global_min)
```
