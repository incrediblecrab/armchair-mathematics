```python
from collections import Counter, defaultdict
from functools import lru_cache, reduce
from itertools import permutations, product
from math import factorial, gcd, prod
import numpy as np

def supertops(J, C, seeds, limit=22):
    S = J+C
    m, n = len(J), len(S)
    zero = (0,)*n
    adj = [tuple(j for j in range(n) if (i<m)!=(j<m)) for i in range(n)]
    def step(c,i,k):
        return c[:i]+(k+sum(c[j] for j in adj[i])-c[i],)+c[i+1:]
    def canon(c):
        return tuple(sorted(c[:m]))+tuple(sorted(c[m:]))
    def orbit_size(c):
        return factorial(m)*factorial(n-m)//prod(
            factorial(v) for part in (c[:m],c[m:]) for v in Counter(part).values())
    @lru_cache(maxsize=90000)
    def shift(c,i):
        return step(c,i,int(i>=m))

    # A seed is a maximal representative. It lies below another maximum
    # precisely when its coset occurs in that maximum's subword ideal.
    seedkeys = defaultdict(set)
    for name,raw in seeds:
        c = zero
        for s in raw[::-1]:
            i = S.index(s)
            d = shift(c,i)
            if d[i]>c[i]:
                c = d
        seedkeys[canon(c)].add(name)

    # Short reflection membership, updated exactly on prepending a letter.
    layer = {tuple(int(i==j) for j in range(n)) for i in range(n)}
    roots = set(layer)
    for _ in range(5):
        layer = {d for b in layer for i in range(n)
                 if (d:=step(b,i,0))[i]>b[i]}-roots
        roots.update(layer)
    states = [zero]+[tuple(sum(b)*z for z in b) for b in sorted(roots)]
    nr = len(roots)
    ids = {c:i for i,c in enumerate(states)}
    rows = []
    for c in states:
        row = []
        for i in range(n):
            d = step(c,i,1)
            if d[i]>=c[i]:
                d=c
            if d not in ids:
                ids[d]=len(states)
                states.append(d)
            row.append(ids[d])
        rows.append(row)
    T = np.array(rows,dtype=np.int32).T.copy()
    initial = np.array([not any(c[m:]) for c in states],dtype=np.bool_)
    def short(flags):
        return int(flags[1:nr+1].sum())
    assert short(initial)==m

    @lru_cache(maxsize=90000)
    def real(b):
        if sum(b)==1:
            return True
        p = [2*b[i]-sum(b[j] for j in adj[i]) for i in range(n)]
        if sum(v*k for v,k in zip(b,p))!=2:
            return False
        i = next((i for i in range(n) if p[i]>0),None)
        return i is not None and b[i]>=p[i] and real(b[:i]+(b[i]-p[i],)+b[i+1:])
    @lru_cache(maxsize=90000)
    def base_root(c):
        k=reduce(gcd,c,0)
        if not k or k*k!=sum(c[m:]):
            return None
        b=tuple(v//k for v in c)
        return b if real(b) else None

    def quotient(word):
        pts,ids,parent = [zero],{zero:0},[None]
        for s in word[::-1]:
            i=S.index(s)
            for p in range(len(pts)):
                d=shift(pts[p],i)
                if d not in ids:
                    assert d[i]>pts[p][i]
                    ids[d]=len(pts)
                    pts.append(d)
                    parent.append((p,i))
        return pts,ids,parent

    def classify(word,L,pts,ids,parent,B):
        down,words,degree,up=[()],[""],[m]*len(pts),set()
        for v,(p,i) in enumerate(parent[1:],1):
            words.append(S[i]+words[p])
            ds=(p,)+tuple(ids[shift(pts[h],i)] for h in down[p])
            assert len(set(ds))==len(ds)==len(words[v])
            assert all(len(words[h])<len(words[v]) for h in ds)
            down.append(ds)
            degree[v]+=len(ds)
            for h in ds:
                degree[h]+=1
            if 0 in ds:
                up.add(v)
        assert up==B.keys() and min(degree)==degree[0]==L
        eligible=[v for v,b in B.items()
                  if all(2*b[i]<=sum(b[j] for j in adj[i]) for i in range(m))]
        surv=[v for v in eligible if degree[v]>L]
        z=min((v for v,d in enumerate(degree) if d>L),
              key=lambda v:(len(words[v]),words[v]),default=None)
        if z is not None:
            # Independent root-line test, with no deletion or cover assumption.
            for h in {0,z,*eligible}:
                c=pts[h]
                pair=[int(i>=m)-2*c[i]+sum(c[j] for j in adj[i]) for i in range(n)]
                d=m
                for a in pts:
                    delta=tuple(v-u for u,v in zip(c,a))
                    k=reduce(gcd,delta,0)
                    if not k or min(delta)<0<max(delta):
                        continue
                    if min(delta)<0:
                        k=-k
                    b=tuple(v//k for v in delta)
                    d+=real(b) and sum(u*v for u,v in zip(b,pair))==k
                assert d==degree[h]
        return dict(w=word+J,L=L,cosets=len(pts),positive_cosets=sum(d>L for d in degree),
                    witness=None if z is None else (words[z]+J,degree[z]),
                    positive_up=sum(degree[v]>L for v in up),
                    eligible=[(words[v]+J,B[v],degree[v]) for v in eligible],survivors=len(surv))

    # Exhaust every left-capped supertop of a glued seed up to the length
    # limit, not just words obtainable by another favored insertion.
    seen=set()
    counts=Counter()
    bylen=Counter()
    samples=[]
    def visit(c,word,flags):
        key=canon(c)
        if key in seen:
            return
        seen.add(key)
        L=m+len(word)
        low=short(flags)
        if low>limit:
            return
        asc=[i for i in range(m,n) if shift(c,i)[i]>c[i]]
        if asc:
            # All final tops are left-stable under the commuting centers.
            # Their ideals contain the center-saturation of this partial top.
            capflags=flags
            for i in asc:
                capflags=capflags[T[i]]
            if short(capflags)>limit:
                return
        elif L>=10 and low<=L:
            pts,ids,parent=quotient(word)
            assert c in ids
            hits={name for p in pts for name in seedkeys.get(canon(p),())}
            if hits:
                B={v:b for v,p in enumerate(pts) if (b:=base_root(p)) is not None}
                d=m+len(B)
                assert d>=max(L,low)
                if d==L:
                    detail=classify(word,L,pts,ids,parent,B)
                    f=orbit_size(c)
                    status="regular" if detail["witness"] is None else "decisive"
                    counts[(status,detail["survivors"])]+=f
                    bylen[(L,status)]+=f
                    samples.append((f,sorted(hits),detail))
                    if status=="decisive":
                        print("DECISIVE",f,sorted(hits),detail,flush=True)
        if L<limit:
            for i in range(n):
                p=shift(c,i)
                if p[i]>c[i] and canon(p) not in seen:
                    visit(p,S[i]+word,flags[T[i]])
    visit(zero,"",initial)
    print(J,C,"supertop length limit",limit,"seed classes",len(seedkeys),
          "partial quotient classes visited (including pruned)",len(seen),
          "qualifying zero-base classes",len(samples),
          "labeled zero bases",sorted(counts.items()),
          "by length",sorted(bylen.items()),flush=True)
    for rec in sorted(samples,key=lambda v:(v[2]["L"],v[2]["w"]))[:3]:
        print("sample",rec,flush=True)

J,P="0134","30a4a30a"
seeds=[("replacement","ab30"+r+"4"+s+"30"+t+J)
       for r,s,t in product(("a","b","ab"),repeat=3)]
seeds += [("block","ab"+P[:k]+"b"+u+"b"+P[k:]+J) for k in range(9)
          for u in [*J,*("".join(p) for p in permutations(J,2))]]
seeds += [("prefix","ab"+P[:i]+"30b4b30b".translate(str.maketrans(J,"".join(p)))[:j]+J)
          for i,j in product(range(5,9),repeat=2) for p in permutations(J)]
supertops(J,"ab",seeds)

J,P,Q="01345","30242302","30252302"
supertops(J,"2",[("insertion","2"+P[:k]+Q[:r]+P[k:]+J)
                  for k in range(9) for r in range(4,9)])
```
