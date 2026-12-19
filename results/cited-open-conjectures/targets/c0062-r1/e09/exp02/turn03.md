```python
from collections import Counter
from functools import cache
from itertools import product, accumulate
from math import comb

# x=s-2. Exponent triples (a,b,c) denote q^a t^b v^c, v=t^x.
W = (5,3,1)
lam = (5,5,3,3,1,1)

@cache
def strips(shape, n):
    return tuple(tuple(r for r in p if r) for p in
                 product(*(range(v,r+1) for r,v in zip(shape,shape[1:]+(0,))))
                 if sum(shape)-sum(p)==n)

@cache
def edge(O,I):
    # At general s, insert x unchanged rows at the start of each 2-row block.
    f = Counter()
    ro,ri = O+(0,)*(6-len(O)), I+(0,)*(6-len(I))
    for j in range(5):
        H,h = sum(r>j for r in ro),sum(r>j for r in ri)
        C = sum(w>j for w in W)
        assert H-h in (0,1)
        if H!=h:
            for b,w in enumerate(W):
                if w>j:
                    # c_O/c_I telescopes down the x inserted rows in this column.
                    f[w-j-1,H-2*b,C-b] += 1
                    f[w-j-1,H-2*b,C-b-1] -= 1
        for rows,height,sign in ((ro,H,1),(ri,h,-1)):
            for i,r in enumerate(rows):
                if r<=j:
                    continue
                a,l,c = r-j-1,height-i-1,C-1-i//2
                if ro[i]!=ri[i] and H==h:
                    key = a+1,l,c
                else:
                    key = a,l+1,c
                f[key] += sign
    assert all(min(h)>=0 and any(h) for h,e in f.items() if e)
    return {h:e for h,e in f.items() if e}

def mul(p,h):
    a,b,c=h
    r=Counter(p)
    for (i,j,l),v in p.items():
        r[i+a,j+b,l+c]-=v
    return {u:v for u,v in r.items() if v}

def divexact(p,h):
    a,b,c=h
    bounds=tuple(map(max,zip(*p)))
    rem=p.copy()
    res={}
    for key in sorted(p):
        if key not in rem:
            continue
        i,j,l=key
        v=rem.pop(key)
        while v:
            assert i<=bounds[0] and j<=bounds[1] and l<=bounds[2], ("remainder",h)
            res[i,j,l]=v
            i,j,l=i+a,j+b,l+c
            v+=rem.pop((i,j,l),0)
    assert not rem
    return res

def family():
    paths=[]
    for a,b,w in ((4,3,(1,0)),(4,4,(-1,0)),(5,4,(1,1)),
                  (5,2,(-1,1)),(5,3,(0,-1)),(5,5,(0,-1))):
        for eta in strips(lam,a):
            for nu in strips(eta,b):
                ex=Counter(edge(lam,eta))
                ex.update(edge(eta,nu))
                paths.append((sum(comb(r,2) for r in nu),w,ex))
    keys=set().union(*(ex.keys() for _,_,ex in paths))
    common={h:min(ex[h] for _,_,ex in paths) for h in keys}
    total=Counter()
    for shift,(w0,w1),ex in paths:
        p={(0,0,0):1}
        for h in sorted(keys):
            for _ in range(ex[h]-common[h]):
                p=mul(p,h)
        for (i,j,l),v in p.items():
            total[i+shift,j,l]+=w0*v
            total[i+shift,j+1,l]+=w1*v
    p={u:v for u,v in total.items() if v}
    for h,e in common.items():
        for _ in range(e):
            p=mul(p,h)
    for h,e in common.items():
        for _ in range(-e):
            p=divexact(p,h)
    return p

F=family()
g=min(i for i,j,l in F)
F={(i-g,j,l):v for (i,j,l),v in F.items()}
print("Universal numerator (q shift removed, q/t/v degrees, terms):",
      g,tuple(map(max,zip(*F))),len(F),flush=True)

def bracket(p,r):
    pref=[0]+list(accumulate(p))
    return [pref[min(i+1,len(p))]-pref[max(0,i+1-r)] for i in range(len(p)+r-1)]

def newton(p):
    out=[]
    while p:
        out.append(p[0])
        p=[b-a for a,b in zip(p,p[1:])]
    return out

controls={(2,3):(94,8829867171503),(3,3):(209,2700928532526265280097348),
          (2,11):(238,313779123541668),(3,11):(457,77513370453198640295275367),
          (2,56):(1048,104885528920741121)}

def certify(k,S=2):
    # Use [9S-7]! for s>=S. All omitted factors are positive t-integers.
    m0=9*S-7
    z=Counter()
    for (i,j,l),v in F.items():
        z[l,k*i+j+(S-2)*l]+=v
    z={u:v for u,v in z.items() if v}
    assert all(sum(v*l**a*j**b for (l,j),v in z.items())==0
               for a in range(7) for b in range(7-a))
    rows={}
    for l in sorted({l for l,j in z}):
        p=[z.get((l,j),0) for j in range(max(j for ll,j in z if ll==l)+1)]
        for r in range(2,m0+1):
            p=bracket(p,r)
        rows[l]=p
    U,L=max(rows),max(len(p)-1 for p in rows.values())
    near={}
    few=[]
    for x in range(L+14):
        p=[0]*max(l*x+len(row) for l,row in rows.items())
        for l,row in rows.items():
            for j,v in enumerate(row,l*x):
                p[j]+=v
        for _ in range(7):
            p=list(accumulate(p))
            assert p.pop()==0
        if x<=L:
            if min(p)<0:
                if len(few)<4:
                    few.append((x+S,next(j for j,v in enumerate(p) if v<0)))
            if (x+S,k) in controls:
                d,c=controls[x+S,k]
                actual=p
                for r in range(m0+1,9*(x+S)-6):
                    actual=bracket(actual,r)
                assert actual[d-(13*(x+S-2)+g)*k]==c
        else:
            near[x]=p
    def coeff(x,h,r):
        j=h*x+r
        return near[x][j] if j<len(near[x]) else 0
    signs=Counter()
    bad=[]
    def record(v,loc):
        signs[(v>0)-(v<0)]+=1
        if v<0 and len(bad)<4:
            bad.append((loc,v))
    for h in range(U+1):
        for r in range(L):
            for a,v in enumerate(newton([coeff(L+1+i,h,r) for i in range(7)])):
                record(v,(h,r,a))
        yd=[newton([coeff(L+1+i+j,h,L+i) for j in range(7)]) for i in range(7)]
        for b in range(7):
            for a,v in enumerate(newton([row[b] for row in yd])):
                if a+b<=6:
                    record(v,(h,"corner",a,b))
                else:
                    assert v==0
    print(dict(k=k,S=S,L=L,U=U,small_s_reduced_negatives_sample=few,
               chambers=(U+1)*(L+1),newton_signs=dict(signs),
               bad_differences_sample=bad),flush=True)

for k in (3,11,56):
    certify(k)
```
