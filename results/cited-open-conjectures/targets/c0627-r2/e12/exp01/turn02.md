```python
from collections import Counter, defaultdict
from itertools import product

def caps(n, total, top):
    if n == 0:
        if total == 0:
            yield ()
        return
    for m in range((total+n-1)//n, min(top, total-n+1)+1):
        for tail in caps(n-1, total-m, m):
            yield (m,)+tail

def geometry(m):
    # A,B,C count support labels supplying 2,1,0 packets, respectively.
    # u,v count one- and zero-packet labels outside the heavy affine span.
    # These states are realizable: projected labels may coincide, and each
    # mod-3 point has 243 distinct lifts.
    A,B,C = (sum(x//3 == j for x in m) for j in (2,1,0))
    total = 2*A+B
    for h in range(min(5,A-1)+1):
        for u,v in product(range(B+1),range(C+1)):
            if h == 5 and u+v:
                continue
            inside = total-u
            flat = A >= 2*h and inside >= 14+2*h
            # Earlier sufficient screen, not an asserted converse at max 8.
            old = total >= 23 and ((h == 5 and A >= 10) or
                                   (h == 4 and A >= 9 and u >= 2))
            yield h,u,v,inside,flat,old

P = list(caps(13,85,8))
assert all(sum(m)==85 and len(m)==13 and min(m)>=1 for m in P)
assert len(P)==len(set(P))
for top in (7,8):
    M=[m for m in P if m[0]==top]
    byrank=defaultdict(Counter)
    statuses=Counter()
    profiles=defaultdict(Counter)
    min_in=defaultdict(lambda:99)
    miss_examples={}
    for m in M:
        A,B,C=(sum(x//3==j for x in m) for j in (2,1,0))
        states=list(geometry(m))
        for h,u,v,inside,f,o in states:
            status = 'both' if f and o else 'flat' if f else 'old' if o else 'neither'
            byrank[h][status]+=1
            if not o:
                min_in[h]=min(min_in[h],inside)
            if not (f or o):
                miss_examples.setdefault(h,(m,(A,B,C),u,v,inside))
            if top==7:
                assert A>=10 and 2*A+B>=23
                if h==4 and not o:
                    assert u+v<=1 and inside >= (22 if u+v else 23)
                assert f or o
        def quality(flags):
            return "all" if all(flags) else "some" if any(flags) else "none"
        # "all" means all possible projected placements of this multiset
        # are certified; "none" here refers only to the tested screens.
        fq=quality([s[4] for s in states])
        eq=quality([s[4] or s[5] for s in states])
        statuses[fq,eq]+=1
        profiles[A,B,C][fq,eq]+=1
    print("\nMAX",top,"sorted exact multiplicity patterns",len(M))
    print("rank: state counts (one per pattern,h,u,v), min inside on old miss")
    for h in range(6):
        print(h,dict(sorted(byrank[h].items())),min_in.get(h))
    print("(flat alone, flat OR old), pattern counts",dict(sorted(statuses.items())))
    print("packet-cap profile -> number of multiplicity patterns, outcomes")
    for key,cnt in sorted(profiles.items()):
        print(key,sum(cnt.values()),dict(sorted(cnt.items())))
    for h,e in sorted(miss_examples.items()):
        print("first screen miss h,m,(A,B,C),u,v,inside:",h,*e)
```
