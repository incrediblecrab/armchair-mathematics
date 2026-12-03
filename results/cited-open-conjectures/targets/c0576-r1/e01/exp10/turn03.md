```python
from itertools import combinations, combinations_with_replacement
from math import gcd

def rows(t):
    q=2*t
    return [(1,0,0,0,0),(0,1,0,0,0),(0,-q,1,0,0),
            (1,-q-1,1,0,0),(0,-q-1,0,1,0),(0,0,-q,0,1),
            (0,0,0,-q,1),(t,q,0,-q-1,1),(0,q,-t,t-q-1,1)]

def det(A):
    if len(A)==1: return A[0][0]
    return sum((-1)**i*x*det([r[:i]+r[i+1:] for r in A[1:]])
               for i,x in enumerate(A[0]) if x)

def cross(t,I):
    F=rows(t)
    return tuple((-1)**j*det([F[i][:j]+F[i][j+1:] for i in I])
                 for j in range(5))

def dot(a,b): return sum(x*y for x,y in zip(a,b))
def delta(vals):
    out=[]
    while vals:
        out.append(vals[0])
        vals=[b-a for a,b in zip(vals,vals[1:])]
    return out

# Check all maximal minors for changes of sign/rank, using degree <= 5.
minor_stats={}
for I in combinations(range(9),5):
    V=[det([rows(t)[i] for i in I]) for t in range(4,10)]
    ds=delta(V)
    signed=[x*(1 if V[0]>=0 else -1) for x in ds]
    key=('identically_zero' if not any(ds) else
         'constant_strict_sign' if V[0]!=0 and min(signed)>=0 else 'inspect')
    minor_stats[key]=minor_stats.get(key,0)+1
    if key=='inspect': print("minor",I,ds)
print("maximal minor checks",minor_stats)

ray_ids={}
for I in combinations(range(9),4):
    v=cross(4,I)
    if not any(v): continue
    for sign in [1,-1]:
        w=tuple(sign*x for x in v)
        if all(dot(f,w)>=0 for f in rows(4)):
            g=gcd(*w)
            ray_ids.setdefault(tuple(x//g for x in w),(I,sign))

def six(t,w):
    q=2*t; s=3*t; K=q*q+q+1; m=q*q*K
    b,c,z,v,n,e=w
    h=t*b; a=h+n; u=b+z
    def p(x): return x*(x-e)*(x-2*e)
    return ((a-e)*(a-2*e)*(a-3*e)-p(h)-q*s*p(u)-q*(K-s)*p(v)
            +3*s*b*(b-e)*(e-a+h+q*u)
            +3*c*(c-e)*(m*(e-a)+q*q*(q+1)*(s*u+(K-s)*v))
            -2*q*(s*b*(b+e)*(b-e)+m*c*(c+e)*(c-e)))

def add(a,b): return tuple(x+y for x,y in zip(a,b))
for coord in [2,3]:
    # z and v are nonnegative integers. Unless z=v=0, one of these
    # cones contains e=1; neither allows e>0 on the pure n-axis.
    base=list(ray_ids.items())
    ids=[(i,k) for i,(r,_) in enumerate(base)
         for k in ([0,1] if r[coord] else [0])]
    triples=list(combinations_with_replacement(range(len(ids)),3))
    values=[[] for _ in triples]
    for t in range(4,23):
        rr0=[tuple(sign*x for x in cross(t,I)) for _,(I,sign) in base]
        rr=[rr0[i]+(k*rr0[i][coord],) for i,k in ids]
        singles=[six(t,r) for r in rr]
        pairs={(i,j):six(t,add(rr[i],rr[j])) for i,j in
               combinations_with_replacement(range(len(rr)),2)}
        for vals,(i,j,k) in zip(values,triples):
            vals.append(six(t,add(add(rr[i],rr[j]),rr[k]))
                        -pairs[i,j]-pairs[j,k]-pairs[i,k]
                        +singles[i]+singles[j]+singles[k])
    # Each cofactor has degree <=4 in t; six has coefficient degree <=5.
    # Hence each value polynomial has degree <=17.
    ds=[delta(vals) for vals in values]
    assert all(not any(d[18:]) for d in ds)
    bad=[i for i,d in enumerate(ds) if min(d)<0]
    print("e bounded by",("z" if coord==2 else "v"),
          "rays/triples",len(ids),len(triples),
          "negative at t=4",sum(v[0]<0 for v in values),
          "zero polynomials",sum(not any(d) for d in ds),
          "Newton coefficient failures",len(bad))
    for j in bad[:8]:
        print("bad triple",[(base[i][0],k) for i,k in (ids[l] for l in triples[j])],
              "first values",values[j][:3])
```
