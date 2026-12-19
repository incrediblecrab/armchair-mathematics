```python
from functools import cache
from itertools import product
from math import comb
from collections import Counter
from pathlib import Path
import tempfile, gzip, json

@cache
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

@cache
def L(n,k):
    return sum(C(n,i) for i in range(k+1))

@cache
def product_counts(p,q):
    return tuple(2*L(p+2*r,r)*L(q+2*(8-r),8-r) for r in range(9))

@cache
def spectrum(n,k):
    # KG(n,k), disjointness adjacency; KG(n,0) is one loop.
    # On inclusion indicators 1_{J subset A}, |J|=j, adjacency acts
    # modulo the span for smaller J by (-1)^j*C(n-k-j,k-j):
    # A_neighbors 1_{J subset A} = C(n-k-j,k-j)*1_{J disjoint A}.
    assert 2*k < n
    eig = tuple((-1)**j*C(n-k-j,k-j) for j in range(k+1))
    assert sum(C(n,j)-C(n,j-1) for j in range(k+1)) == C(n,k)
    return eig

@cache
def boundary_cap(x,i,y,k):
    # On a fixed pair of ranks, a violation is exactly an edge of the
    # tensor product of these two disjointness graphs.
    a,b=spectrum(x,i),spectrum(y,k)
    degree=a[0]*b[0]
    least=min(min(a)*b[0],a[0]*min(b))
    assert degree>0 and least<0
    size=C(x,i)*C(y,k)
    num,den=-size*least,degree-least
    cap=max(C(x-1,i-1)*C(y,k),C(x,i)*C(y-1,k-1))
    assert cap*den==num  # integer Hoffman bound, attained by a coordinate star
    return cap

def actual_seed_bound(p,q,r,e):
    if e:
        return actual_seed_bound(q,p,8-r,0)
    t=8-r
    x=p+2*r
    y=q+2*t+1
    # Passing T(r,0) says that X has at most r omissions and Y at
    # most t+1 inclusions. X certifies p-intersection for every pair.
    # A q-union failure needs two boundary sets (each with t+1 in Y),
    # disjoint Y inclusions, and disjoint X omissions.
    low=L(x,r)*L(y,t)
    ranks=[boundary_cap(x,i,y,t+1) for i in range(r+1)]
    return low+sum(ranks), low, ranks

def check_seed_translation(p,q,r,e):
    d=17
    t=8-r
    k=2*r+e
    # Exhaust every middle trace by its two counts: against a top
    # interval the surplus is maximized at k. Include all outer layers.
    for a,b,h,j in product(range(min(p,8)+1),range(min(q,8)+1),
                           range(k+1),range(d-k+1)):
        passage=h>=max(a+r,h+j+k+b+t-d)
        x_omitted=a+k-h
        y_included=b+j
        assert passage==(x_omitted<=r+e and y_included<=t+1-e)

p=q=r=4
B=max(product_counts(p,q))
for e in (0,1):
    check_seed_translation(p,q,r,e)
    ub,low,byrank=actual_seed_bound(p,q,r,e)
    assert ub==B==1260872
    print("TARGET seed",(r,e),"unrestricted low-rank capacity",low,
          "boundary capacities",byrank,"exact certified upper",ub)

# At the target both top types have unit weight. The radius-4 product
# minus the other top is a B-1 lower certificate in either branch.
prod_by_layer={(a,b):2*L(8,4-a)*L(8,4-b) for a,b in product(range(5),repeat=2)}
assert prod_by_layer[4,4]==2
assert sum(C(4,a)*C(4,b)*v for (a,b),v in prod_by_layer.items())==B
print("Single-top lower",B-1,"zero-top lower",B-2,
      "by deleting respectively one or both specified product traces")

# Apply to every feasible single-top branch in a SUPERSET of the missing
# residual list. This bounds actual selections, not just LP count vectors.
work=Path(tempfile.mkdtemp(prefix="actual-seed17-"))
cnt=Counter()
live=[]
worst=[]
hist=Counter()
with gzip.open(work/"seed-certificates.jsonl.gz","wt") as f:
    f.write(json.dumps({"d":17,"formula":"reverse complement for e=1; "
        "X=p+2r,Y=q+2t+1; low=L(X,r)L(Y,t); "
        "rank caps=max(C(X-1,i-1)C(Y,t+1),C(X,i)C(Y-1,t))"})+"\n")
    for q in range(2,84):
        for p in range(2,q+1):
            B=max(product_counts(p,q))
            pairlive=[]
            records=[]
            for r in range(max(0,8-q),min(p,8)+1):
                for e in (0,1):
                    ub,low,byrank=actual_seed_bound(p,q,r,e)
                    cnt["single_branches"]+=1
                    if ub>B:
                        cnt["live_branches"]+=1
                        pairlive.append((r,e,ub-B))
                        worst.append((ub-B,p,q,r,e))
                    elif ub==B:
                        cnt["tight_upper"]+=1
                    else:
                        cnt["strict_upper"]+=1
                    records.append([r,e,low,byrank])
            cnt["pairs"]+=1
            if pairlive:
                live.append([p,q,pairlive])
                hist[q]+=1
            f.write(json.dumps([p,q,B,records],separators=(",",":"))+"\n")
(work/"single-live.json").write_text(json.dumps(live,separators=(",",":")))
print("Full rectangle",dict(cnt),"pairs with surviving singles",len(live))
print("First surviving pairs",live[:8],"largest positive gaps",sorted(worst,reverse=True)[:5])
print("Surviving-pair counts by q",dict(hist),"certificate directory",str(work))
```
