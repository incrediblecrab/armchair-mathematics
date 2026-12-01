```python
from math import gcd
from functools import reduce

def trim(a):
    a = list(a)
    while a and not a[-1]:
        a.pop()
    return tuple(a)

def mix(terms):
    out = []
    for c,f in terms:
        if len(f)>len(out):
            out.extend([0]*(len(f)-len(out)))
        for j,b in enumerate(f):
            out[j] += c*b
    return trim(out)

def total(fs):
    return mix((1,f) for f in fs)

def z(f):
    return (0,)+f if f else ()

def primitive(f):
    d = reduce(gcd,f,0)
    return tuple(v//d for v in f)

def rem(a,b):
    while len(a)>=len(b):
        u,v=a[-1],b[-1]
        d=gcd(u,v)
        a=primitive(mix([(abs(v)//d,a),
                         (-(1 if v>0 else -1)*(u//d),
                          (0,)*(len(a)-len(b))+b)]))
    return a

def precedes(f,g):
    if not f or not g:
        return True
    if not (len(f)<=len(g)<=len(f)+1 and min(f[-1],g[-1])>0):
        return False
    a=primitive(f)
    b=rem(tuple(-v for v in g),a)
    while b:
        if len(a)!=len(b)+1 or b[-1]<=0:
            return False
        a,b=b,tuple(-v for v in rem(a,b))
    return True

A=Q=[(1,)]
checks=0
for n in range(1,41):
    T=total(A)
    U=total(Q)
    asc= mix((i+1,f) for i,f in enumerate(Q))
    des= mix((n-i,f) for i,f in enumerate(A))
    An=[total(Q[i:]) for i in range(n+1)]
    Dn=[z(total(A[:i])) for i in range(n+1)]
    Qn=[total([a,d]) for a,d in zip(An,Dn)]
    assert total(An)==asc and total(Dn)==z(des)
    pairs=[
        ("ascending A",list(zip(A,A[1:]))),
        ("ascending Q",list(zip(Q,Q[1:]))),
        ("A_i before Q_i",list(zip(A,Q))),
        ("sector width",[(Q[-1],z(Q[0]))]),
        ("unweighted totals",[(T,U)]),
        ("oppositely weighted totals",[(des,T),(U,asc),(asc,z(des))]),
        ("prefix descents in new sector",
         [(Qn[0],d) for d in Dn[1:]]+[(d,Qn[-1]) for d in Dn[1:]])
    ]
    for label,group in pairs:
        for i,(f,g) in enumerate(group):
            if f and g:
                assert precedes(f,g),(n,label,i,f,g)
                checks+=1
    if n in (5,10,20,40):
        print("level",n,"new sector endpoint degrees",
              (len(Qn[0])-1,len(Qn[-1])-1),
              "cumulative exact comparisons",checks,flush=True)
    A,Q=An,Qn
print("All sector-induction inequalities passed:",checks)
```
