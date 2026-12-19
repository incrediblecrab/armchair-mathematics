```python
from collections import Counter
from functools import cache
from itertools import accumulate, product

@cache
def diagram(shape):
    return {(i,j): (r-j-1, sum(v > j for v in shape[i+1:]))
            for i,r in enumerate(shape) for j in range(r)}

@cache
def strips(shape, a):
    return tuple(tuple(v for v in eta if v) for eta in
                 product(*(range(y,x+1) for x,y in zip(shape, shape[1:]+(0,))))
                 if sum(shape)-sum(eta) == a)

@cache
def edge(outer, inner):
    O,I = diagram(outer),diagram(inner)
    removed = O.keys()-I.keys()
    rows,cols = {i for i,j in removed},{j for i,j in removed}
    f = Counter()
    for D,sign in ((O,1),(I,-1)):
        for (i,j),(a,l) in D.items():
            f[(a+1,l) if i in rows and j not in cols else (a,l+1)] += sign
    return {h:v for h,v in f.items() if v}

def mul(p,h):
    a,b=h
    out=Counter(p)
    for (i,j),v in p.items():
        out[i+a,j+b] -= v
    return {key:v for key,v in out.items() if v}

def divexact(p,h):
    a,b=h
    I,J=max(i for i,j in p),max(j for i,j in p)
    out={}
    for i in range(I+1):
        for j in range(J+1):
            v=p.get((i,j),0)+out.get((i-a,j-b),0)
            if v:
                assert i+a<=I and j+b<=J, ("bivariate remainder",h,i,j)
                out[i,j]=v
    return out

def numerator(s):
    lam=(5,)*s+(3,)*s+(1,)*s
    m=9*s-7
    paths=[]
    for a,b,w in ((4,3,(1,0)),(4,4,(-1,0)),(5,4,(1,1)),
                  (5,2,(-1,1)),(5,3,(0,-1)),(5,5,(0,-1))):
        for eta in strips(lam,a):
            for nu in strips(eta,b):
                f=Counter(edge(lam,eta))
                f.update(edge(eta,nu))
                paths.append((sum(r*(r-1)//2 for r in nu),w,f))
    keys=set().union(*(f.keys() for _,_,f in paths))
    common={h:min(f[h] for _,_,f in paths) for h in keys}
    total=Counter()
    for shift,(w0,w1),f in paths:
        p={(0,0):1}
        for h in keys:
            for _ in range(f[h]-common[h]):
                p=mul(p,h)
        for (i,j),v in p.items():
            total[i+shift,j]+=w0*v
            total[i+shift,j+1]+=w1*v
    p={key:v for key,v in total.items() if v}
    for h,v in common.items():
        for _ in range(v):
            p=mul(p,h)
    for h,v in common.items():
        for _ in range(-v):
            p=divexact(p,h)
    # Multiply by [m]_t! before any positivity test. Only (1-t)^7 remains below.
    g=min(i for i,j in p)
    rows={}
    for i in sorted({i for i,j in p}):
        row=[p.get((i,j),0) for j in range(1+max(j for ii,j in p if ii==i))]
        for r in range(2,m+1):
            pref=[0]+list(accumulate(row))
            row=[pref[min(j+1,len(row))]-pref[max(0,j+1-r)]
                 for j in range(len(row)+r-1)]
        rows[i-g]=row
    return g,rows

def specialize(rows,k):
    p=[0]*max(i*k+len(row) for i,row in rows.items())
    for i,row in rows.items():
        for j,v in enumerate(row,i*k):
            p[j]+=v
    for _ in range(7):
        p=list(accumulate(p))
        assert p.pop()==0
    while p and not p[-1]:
        p.pop()
    return p

def newton(v):
    out=[]
    while v:
        out.append(v[0])
        v=[b-a for a,b in zip(v,v[1:])]
    return out

controls={(2,3):(94,8829867171503),(2,11):(238,313779123541668),
          (2,56):(1048,104885528920741121),
          (3,3):(209,2700928532526265280097348),
          (3,11):(457,77513370453198640295275367)}

for s in (2,3):
    g,N=numerator(s)
    U,L=max(N),max(len(v)-1 for v in N.values())
    entries=[(i,j,v) for i,row in N.items() for j,v in enumerate(row) if v]
    # N(exp(k*z),exp(z)) vanishes to order >=7 for every k.
    assert all(sum(v*i**a*j**b for i,j,v in entries)==0
               for a in range(7) for b in range(7-a))
    near={}
    neg_small=[]
    small_positive=0
    small_gaps=0
    for k in range(1,L+14):
        p=specialize(N,k)
        if (s,k) in controls:
            d,c=controls[s,k]
            assert p[d-g*k]==c
        if k<=L:
            small_positive+=sum(v>0 for v in p)
            small_gaps+=p[next(i for i,v in enumerate(p) if v):].count(0)
            neg_small.extend((k,j+g*k,v) for j,v in enumerate(p) if v<0)
        else:
            near[k]=p
    def coeff(k,h,r):
        d=h*k+r
        return near[k][d] if d<len(near[k]) else 0
    counts=Counter()
    bad=[]
    def record(v,where):
        counts[(v>0)-(v<0)]+=1
        if v<0 and len(bad)<4:
            bad.append((where,v))
    for h in range(U+1):
        for r in range(L):
            for a,v in enumerate(newton([coeff(L+1+x,h,r) for x in range(7)])):
                record(v,("fixed_r",h,r,a))
        # x=r-L, y=k-1-r. All i<=h layers are fully active.
        yd=[newton([coeff(L+1+x+y,h,L+x) for y in range(7)]) for x in range(7)]
        for b in range(7):
            for a,v in enumerate(newton([row[b] for row in yd])):
                if a+b<=6:
                    record(v,("large_r",h,a,b))
                else:
                    assert v==0
    print(dict(s=s,q_valuation=g,q_degree=g+U,L=L,numerator_terms=len(entries),
               small_k_positive_coeffs=small_positive,small_k_gaps=small_gaps,
               small_k_negatives=len(neg_small),first_actual_negatives=neg_small[:3],
               large_k_chambers=(U+1)*(L+1),newton_sign_counts=dict(counts),
               first_bad_differences=bad),flush=True)
```
