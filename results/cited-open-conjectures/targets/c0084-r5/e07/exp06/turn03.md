```python
from collections import Counter
from functools import lru_cache, reduce
from itertools import permutations
from math import gcd

def scan(J, C, P, Q, movable, lengths, second_lengths):
    S = J+C
    m, n = len(J), len(S)
    zero = (0,)*n
    adj = [tuple(j for j in range(n) if (i<m)!=(j<m)) for i in range(n)]

    def step(c,i,k):
        return c[:i]+(k+sum(c[j] for j in adj[i])-c[i],)+c[i+1:]

    def dem(raw):
        c, red = zero, ""
        for s in raw:
            i = S.index(s)
            d = step(c,i,1)
            if d[i]>c[i]:
                c, red = d, red+s
        return c,red

    @lru_cache(maxsize=180000)
    def shift(c,i):
        return step(c,i,int(i>=m))

    @lru_cache(maxsize=90000)
    def real(b):
        if sum(b)==1:
            return True
        pairs = tuple(2*b[i]-sum(b[j] for j in adj[i]) for i in range(n))
        if sum(u*v for u,v in zip(b,pairs))!=2:
            return False
        i = next((i for i in range(n) if pairs[i]>0),None)
        return i is not None and b[i]>=pairs[i] and real(b[:i]+(b[i]-pairs[i],)+b[i+1:])

    @lru_cache(maxsize=120000)
    def base_edge(c):
        k = reduce(gcd,c,0)
        return bool(k and k*k==sum(c[m:]) and real(tuple(v//k for v in c)))

    def base_degree(red):
        pts, present = [zero], {zero}
        for s in red[::-1]:
            i = S.index(s)
            for h in range(len(pts)):
                d = shift(pts[h],i)
                if d not in present:
                    present.add(d)
                    pts.append(d)
        return m+sum(map(base_edge,pts)),len(pts)

    def verify_zero(red,ncos):
        top = dem(red)[0]
        pts, ids, words, parents = [zero],{zero:0},[""],[None]
        for s in red:
            i = S.index(s)
            for p in range(len(pts)):
                d = step(pts[p],i,1)
                if d not in ids:
                    assert d[i]>pts[p][i]
                    ids[d]=len(pts)
                    pts.append(d)
                    words.append(words[p]+s)
                    parents.append((p,i))
        assert len(pts)==ncos*(1<<m)
        x = ids[dem(J)[0]]
        R = [[ids.get(step(c,i,1),-1) for c in pts] for i in range(n)]
        down, deg, up = [()], [len(s) for s in words], []
        for v,(p,i) in enumerate(parents[1:],1):
            ds = (p,)+tuple(R[i][h] for h in down[p])
            assert len(set(ds))==len(ds)==len(words[v]) and -1 not in ds
            down.append(ds)
            for h in ds:
                deg[h]+=1
            if x in ds:
                up.append(v)
        L = len(red)
        assert deg[x]==min(deg)==deg[ids[top]]==L
        assert all(R[i][ids[top]]>=0 and len(words[R[i][ids[top]]])==L-1 for i in range(m))
        pos = [v for v,s in enumerate(words) if all(j in s for j in J) and deg[v]>L]
        ep = [v for v in up if all(len(words[R[i][v]])<len(words[v]) for i in range(m))]
        sv = [v for v in ep if deg[v]>L]
        witness = min(pos,key=lambda v:(len(words[v]),words[v]),default=None)
        if witness is not None:
            def independent(h):
                c = pts[h]
                pair = [1-2*c[i]+sum(c[j] for j in adj[i]) for i in range(n)]
                degree = 0
                for d in pts:
                    delta = tuple(z-y for y,z in zip(c,d))
                    k = reduce(gcd,delta,0)
                    if not k or min(delta)<0<max(delta):
                        continue
                    if min(delta)<0:
                        k=-k
                    b=tuple(z//k for z in delta)
                    degree+=real(b) and sum(u*v for u,v in zip(pair,b))==k
                return degree
            for v in {x,witness,*ep}:
                assert independent(v)==deg[v]
        return dict(red=red,L=L,N=len(pts),above=sum(all(j in s for j in J) for s in words),
                    pos_above=len(pos),witness=None if not pos else (words[witness],deg[witness]),
                    up=len(up),positive_up=sum(deg[v]>L for v in up),
                    eligible=[(words[v],deg[v]) for v in ep],survivors=len(sv))

    # Include the specified families as separate tallies. The extension
    # moves the insertion cut through either prefix, not merely to its end.
    tops, core, classes = {},set(),{}
    count=0
    for perm in permutations(movable):
        V = Q.translate(str.maketrans(movable,"".join(perm)))
        for p in lengths:
            for r in second_lengths:
                for cut in range(p+1):
                    raw = C+P[:cut]+V[:r]+P[cut:p]+J
                    t,red = dem(raw)
                    count+=1
                    if (len(C)==2 and cut==p) or (len(C)==1 and p==len(P) and V==Q):
                        core.add(t)
                    if t not in tops:
                        # Regular rho is invariant under relabeling the diagram.
                        key=tuple(sorted(t[:m]))+tuple(sorted(t[m:]))
                        tops[t]=key
                        classes.setdefault(key,(red,raw))
    print("diagram",J,C,"prefix/cut inputs",count,"distinct tops",len(tops),
          "diagram-automorphism classes",len(classes),"core distinct",len(core),flush=True)
    byclass={}
    for key,(red,raw) in classes.items():
        d,ncos=base_degree(red)
        q=d-len(red)
        assert q>=0
        detail=verify_zero(red,ncos) if q==0 else None
        byclass[key]=(q,detail,raw)
        if detail is not None and detail["witness"] is not None and not detail["survivors"]:
            print("COUNTEREXAMPLE",raw,detail,flush=True)
    for name,subset in [("specified overlaps",core),("all prefix cuts",set(tops))]:
        vals=[byclass[tops[t]] for t in subset]
        zeros=[d for q,d,_ in vals if q==0]
        decisive=[d for d in zeros if d["witness"] is not None]
        hist=Counter(q for q,d,raw in vals)
        print(name,"distinct",len(vals),"zero",len(zeros),"positive",len(vals)-len(zeros),
              "positive base defect range",(min((q for q in hist if q),default=None),max(hist)),
              "zero-base lengths",sorted(Counter(d["L"] for d in zeros).items()),
              "decisive by survivors",sorted(Counter(d["survivors"] for d in decisive).items()),
              flush=True)
        if zeros:
            print("zero sample",min(zeros,key=lambda d:(d["survivors"],-d["positive_up"],d["red"])),flush=True)
        if decisive:
            print("decisive sample",min(decisive,key=lambda d:(d["survivors"],-d["positive_up"],d["red"])),flush=True)

scan("0134","ab","30a4a30a","30b4b30b","0134",range(5,9),range(5,9))
scan("01345","2","30242302","30252302","0135",range(5,9),range(4,9))
```
