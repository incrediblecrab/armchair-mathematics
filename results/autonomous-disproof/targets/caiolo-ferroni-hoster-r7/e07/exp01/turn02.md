```python
from pathlib import Path
from itertools import product
from collections import Counter
from math import factorial
from time import monotonic

exec(Path("/tmp/pgfree_2ke1w6f4.py").read_text())

def pg_subset_ranks(d,p):
    pts=[v for v in product(range(p),repeat=d) if next((x for x in v if x),0)==1]
    @cache
    def insert(basis,v):
        v=list(v)
        for pivot,row in basis:
            h=v[pivot]
            if h:
                v=[(u-h*w)%p for u,w in zip(v,row)]
        if not any(v): return basis
        j=next(i for i,x in enumerate(v) if x)
        inv=pow(v[j],-1,p)
        row=tuple(u*inv%p for u in v)
        return tuple(sorted(basis+((j,row),)))
    bases=[()]
    for pt in pts:
        bases+= [insert(B,pt) for B in bases]
    return len(pts),list(map(len,bases))

def labelled(a,q,b,s,R):
    na,ra=pg_subset_ranks(a,q)
    nb,rb=pg_subset_ranks(b,s)
    top=(1<<(na+nb))-1
    ranks=[min(R,u+y.bit_count(),a+v) for y,v in enumerate(rb) for u in ra]
    flats=[]
    for f,r in enumerate(ranks):
        rest=top^f
        while rest:
            bit=rest&-rest
            if ranks[f|bit]==r: break
            rest-=bit
        else: flats.append(f)
    flats.sort(key=ranks.__getitem__)
    mu,H={},{}
    for t in flats:
        if t==0:
            mu[t]={0:1}
            H[t]=(1,)
            continue
        rt=ranks[t]
        rev={}
        for w in flats:
            if ranks[w]>=rt: break
            if w&~t: continue
            for u,m in mu[w].items():
                if u not in rev: rev[u]=[0]*(rt-ranks[u]+1)
                rev[u][ranks[w]-ranks[u]]+=m
        mu[t]={t:1}
        ht=[0]*rt
        for u,poly in rev.items():
            mu[t][u]=poly[-1]=-sum(poly)
            gap=rt-ranks[u]
            prefix=0
            for j in range(gap):
                prefix+=poly[j]
                k=(-1)**(gap+1)*prefix
                for i,c in enumerate(H[u]): ht[i+j]+=c*k
        H[t]=tuple(ht)
    return len(flats),H[top]

for key in [(2,2,3,2,5),(3,2,2,2,5),(2,7,3,2,5),(3,2,2,7,5),
            (3,2,3,2,5),(3,2,3,2,6)]:
    N,H=labelled(*key)
    assert H==chow_coeffs(gamma(*key),key[-1])
    print("labelled defining inversion",key,"flats",N,"H ascending",H,
          "Chow square-free degree, variations",sturm(H),flush=True)

def split_cert(G):
    # Bernstein coefficients on [0,1] of (1-z)^m Gamma(-2^e*z/(1-z)).
    # Sign-variation one certifies exactly one open-interval root, with multiplicity.
    m=len(G)-1
    assert min(G)>0
    e=(G[0].bit_length()-G[-1].bit_length())//m
    v=[(-1)**i*(c << (e*i-min(0,e*m)))*(factorial(m)//comb(m,i))
       for i,c in enumerate(G)]
    pending=[(v,0)]
    roots=0
    maxdepth=0
    while pending:
        row,depth=pending.pop()
        maxdepth=max(maxdepth,depth)
        signs=[v>0 for v in row if v]
        changes=sum(u!=v for u,v in zip(signs,signs[1:]))
        if changes<=1:
            roots+=changes
            continue
        if depth>=260: return None,maxdepth
        left,right=[],[]
        for j in range(m+1):
            left.append(row[0]<<(m-j))
            right.append(row[-1]<<(m-j))
            row=[u+v for u,v in zip(row,row[1:])]
        if left[-1]==0: roots+=1
        pending.append((left,depth+1))
        pending.append((right[::-1],depth+1))
    return roots,maxdepth

counts=Counter()
largest_depth=0
slow=Counter()
clock=monotonic()
fields2=(2,16,2**16,2**64)
# Both orders; include high ranks at modest sizes, very unequal field sizes,
# and transition scales (b-1)log(s) close to an integer times log(q).
dims=sorted(set(product(range(2,9),repeat=2)) |
            {(u,v) for u,v in product((3,7,10,14),repeat=2) if u+v<=24})
for a,b in dims:
    for q,s in product(fields2,repeat=2):
        for R in range(5,a+b+1):
            key=(a,q,b,s,R)
            G=gamma(*key)
            count,depth=split_cert(G)
            largest_depth=max(largest_depth,depth)
            if count!=len(G)-1:
                sd,V=sturm(G)
                slow[R]+=1
                if V[0]-V[1]!=sd:
                    H=chow_coeffs(G,R)
                    print("HIT",key,"gamma",G,"H ascending",H,"H Sturm",sturm(H),flush=True)
                    raise SystemExit
            counts[R]+=1
    if monotonic()-clock>220:
        print("last completed dimension pair",a,b,flush=True)
        break
print("field orders",fields2,"dimensions",dims)
print("certified by rank",sorted(counts.items()),"total",sum(counts.values()),
      "maximum Bernstein depth",largest_depth,"Sturm fallbacks",dict(slow),flush=True)
```
