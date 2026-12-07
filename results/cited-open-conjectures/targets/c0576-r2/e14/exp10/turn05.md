```python
from itertools import combinations
from collections import Counter

def C2(t): return t*(t-1)//2
edges=list(combinations(range(6),2))
for k,size in ((1,2),(2,5)):
    cases=Counter()
    for S in combinations(edges,size):
        degree=max(sum(p in i for i in S) for p in range(6))
        cases["central cover" if degree<=k else "use star and at most two remaining edges"]+=1
    print("cut degree",k,"edge sets",dict(cases))

# For S of size 2 or 5 and central incidence degrees <= k, write C=sum c_i.
# Let n be its number of optional doubles, of which l meet x and r meet y.
# Empty-flag weights give kh >= C+2n-s*l-(2-s)*r, where s is the mass at x.
# The rank-three contractions at x and y give kh >= C+2l and C+2r
# (Lemma 3.1 with unit tests on the distinct planes H_x(i), respectively H_y(i)).
# Verify the envelope is >= C+n for EVERY real 0<=s<=2, by its exact minimum.
for size in (2,5):
    margins=Counter()
    for n in range(size+1):
        for l in range(n+1):
            for r in range(n-l+1):
                M=max(l,r)
                margin=max(2*M,2*n-2*M)-n
                assert margin>=0
                margins[margin]+=1
    print("endpoint/cover envelope, size",size,"exact margins",dict(sorted(margins.items())))

# If an edge set violates the central degree cap, its heavy star is bounded
# by sum v_i <= h, leaving zero edges (pair test) or at most two (conic test).
# Thus the two largest v sum to <=h, and the five largest sum to <=2h.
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
``
