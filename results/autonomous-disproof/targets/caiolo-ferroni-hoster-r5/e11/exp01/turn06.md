```python
import itertools as it
import numpy as np
import sympy as sp
from scipy.sparse import csr_matrix

# Independently audit the minimum-discriminant witnesses. Build the actual
# flats as intersections of hyperplane traces, without scalar-orbit compression.
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def audit(q, kind, expected):
    def prod(x,y):
        a,b,c,d=x%q,x//q,y%q,y//q
        return (a*c+(1 if q==2 else -1)*b*d)%q + q*((a*d+b*c+(b*d if q==2 else 0))%q)
    def first(v):
        return next((a for a in v if a),0)
    def lift(v,s):
        w=[prod(a,s) for a in v]
        t=tuple(k for a in w for k in (a%q,a//q))
        return tuple(a*first(t)%q for a in t)
    P=[v for v in it.product(range(q*q),repeat=3) if first(v)==1]
    if kind=="triangle":
        D=[v for v in P if v.count(0)==2]
    elif kind=="Baer":
        D=[v for v in P if max(v)<3 and v!=(0,0,1)]
    else:
        D=[(a,b,c) for a,b,c in P if prod(a,c)==prod(b,b) and (a,b,c)!=(0,0,1)]
    mark=(0,1,0) if kind=="Baer" else (1,0,0)
    ground=sorted({lift(v,s) for v in D for s in range(1,q*q)})
    markbit=1<<ground.index(lift(mark,1))
    normals=np.array([v for v in it.product(range(q),repeat=6) if first(v)==1])
    traces=np.packbits(normals@np.array(ground).T%q==0,axis=1,bitorder="little")
    flats={(1<<len(ground))-1}
    for h in {int.from_bytes(row.tobytes(),"little") for row in traces}:
        flats.update([s&h for s in flats])
    F=sorted(flats,key=int.bit_count,reverse=True)
    incidence=[sum(1<<i for i,s in enumerate(F) if s>>j&1) for j in range(len(ground))]
    n=len(F); height=np.zeros(n,np.int16); indptr=[0]; cols=[]
    for i,s in enumerate(F):
        u=(1<<i)-1
        for j in bits(s): u &= incidence[j]
        a=list(bits(u))
        if a: height[i]=1+height[a].max()
        cols.extend(a); indptr.append(len(cols))
    assert F[-1]==0 and height[-1]==6
    cols=np.array(cols,np.int32); indptr=np.array(indptr,np.int32)
    gap=np.repeat(height,np.diff(indptr))-height[cols]
    def mat(vals):
        return csr_matrix((vals,cols,indptr),shape=(n,n))
    V=mat((-np.int64(1))**gap)  # strict part of zeta^sgn
    target=np.array([n-1,F.index(markbit)])
    assert tuple(height[target])==(6,5)
    vals=[[],[]]
    samples=(-3,-2,-1,0,2,3)
    for x in samples:
        U=mat(np.int64(-x)**gap)  # strict part of (zeta^rev)^sgn
        v=np.zeros(n,np.int64); v[0]=1
        total=v.copy()
        for _ in range(6):
            # lambda=((zeta^rev)^sgn)^(-1) zeta^sgn.
            z=v+V@v
            y=z.copy()
            for k in range(6):
                z=-(U@z); y+=z
            y-=v
            assert np.all(y%(x-1)==0)
            v=y//(x-1)  # strict reduced kernel applied to old v
            total+=v
        for seq,t in zip(vals,target): seq.append(int(total[t]))
    X=sp.symbols("x")
    for d,seq,g in zip((5,4),vals,expected):
        H=sp.Poly(sp.interpolate(list(zip(samples,seq)),X),X)
        assert H==sp.Poly(sum(c*X**i*(1+X)**(d-2*i) for i,c in enumerate(g)),X)
        st=H.sqf_part().sturm()
        def var(signs):
            a=[s for s in signs if s]
            return sum(u!=v for u,v in zip(a,a[1:]))
        variations=(var([sp.sign(p.LC())*(-1)**p.degree() for p in st]),
                    var([sp.sign(p.eval(0)) for p in st]),var([sp.sign(p.LC()) for p in st]))
        assert variations==(d,0,0)
        print(kind,"rank",d+1,"H* descending",H.all_coeffs(),
              "Sturm variations (-inf,0,+inf)",variations,flush=True)

audit(2,"triangle",[(8,259,513),(4,62,36)])
audit(3,"Baer",[(71496,737841,590670),(5184,23031,5256)])
audit(3,"conic",[(37560,427065,365571),(3993,18462,4392)])
```
