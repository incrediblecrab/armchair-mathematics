```python
from itertools import combinations
from collections import Counter

def C2(t): return t*(t-1)//2
edges=list(combinations(range(6),2))
for k,size in ((1,2),(2,5)):
    cases=Counter()
    for S in combinations(edges,size):
        degree=max(sum(p in i for i in S) for p in range(6))
        cases["central degree <= k" if degree<=k else "heavy star"]+=1
    print("cut degree",k,"edge sets",dict(cases))

# For S of size 2 or 5 with central degree <= k, let C=sum c_i.
# Of n optional doubles in S, l meet x and r meet y; none meets both.
# Empty-flag mass is h on T and (s,2-s) on X, so
# kh-C >= 2n-s*l-(2-s)*r >= 2n-2*max(l,r).
# At either endpoint the normalized contraction has top h and
# multiplicities >=c_i on the distinct planes indexed by S, with
# an extra 2 per optional double meeting the endpoint. Lemma 3.1
# gives kh-C >= 2*max(l,r) since the unit test has 2*size=k*(k+3).
for k,size in ((1,2),(2,5)):
    assert 2*size==k*(k+3)
    margins=Counter()
    for n in range(size+1):
        for l in range(n+1):
            for r in range(n-l+1):
                M=max(l,r)
                margin=max(2*M,2*n-2*M)-n
                assert margin>=0
                margins[margin]+=1
    print("endpoint/cover envelope, size",size,"exact margins",dict(sorted(margins.items())))

# Heavy-star case: sum of effective v on a star <=h by its contracted
# square. For a 5-set with a star of >=3, the remaining <=2 cost <=h
# by the already established pair test. Thus both top-sum tests hold.
for h in range(3,9):
    counts=Counter()
    best=[-1,0,None]
    def visit(v,cap,sq,score):
        pair=sum(v[:2])<=h
        conic=sum(v[:5])<=2*h
        if score>C2(h-1):
            counts["pair excludes" if not pair else "conic excludes" if not conic else "survives"]+=1
        if pair and conic:
            if score>best[0]: best[:]=[score,0,v]
            if score==best[0]: best[1]+=1
        if len(v)==15: return
        for j in range(1,cap+1):
            if sq+j*j>=h*h: break
            visit(v+(j,),j,sq+j*j,score+C2(j))
    visit((),h,0,0)
    print("h",h,"negative strict-volume shapes",dict(counts),"max surviving score",best[0],
          "threshold",C2(h-1),"attaining shapes",best[1],"one example",best[2])
    assert not counts["survives"] and best[0]==C2(h-1)
```
