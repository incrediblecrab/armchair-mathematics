```python
from collections import Counter
from functools import cache
from itertools import combinations

@cache
def parts(n, m):
    if not n:
        return ((),)
    return tuple((v,)+r for v in range(min(n,m),0,-1) for r in parts(n-v,v))

def pops(n,q,lo=1):
    if q==1:
        if n>=lo:
            yield (n,)
    else:
        for a in range(lo,n//q+1):
            for r in pops(n-a,q-1,a):
                yield (a,)+r

def budget_rows(p):
    for m in range(3,(p-1)//3+1):
        for q in range(3,(p-1)//m+1):
            for pop in pops(p-m,q):
                opts=[]
                for a in pop:
                    v=[]
                    for r in parts(a,m):
                        b=max(m+r[0]-1,(m+a+2)//2)
                        if m+a+b+1<=p:
                            v.append((r,b))
                    opts.append(v)
                if not all(opts):
                    continue
                cheap=[0]*(q+1)
                eff=[0]*(q+1)
                for i in reversed(range(q)):
                    cheap[i]=cheap[i+1]+min(b for _,b in opts[i])
                    eff[i]=eff[i+1]+min(2*b+len(r) for r,b in opts[i])

                def gen(i,start,left,room,rays,base):
                    if left<cheap[i] or room<eff[i]:
                        return
                    if i<q:
                        for j in range(start,len(opts[i])):
                            r,b=opts[i][j]
                            same=i+1<q and pop[i+1]==pop[i]
                            yield from gen(i+1,j if same else 0,left-b,
                                           room-2*b-len(r),rays+(r,),base+(b,))
                        return
                    outside=[0]*(2*m)
                    for t in range(1,m+1):
                        if sum(r[0]>=t for r in rays)<2:
                            break
                        n=1+sum(sum(w>=t for w in r) for r in rays)
                        h=(n+4)//2-q
                        for d in range(1,2*t):
                            outside[d]=max(outside[d],h)
                    for j,r in enumerate(rays):
                        b=max(s[0] for i,s in enumerate(rays) if i!=j)
                        for rank,w in enumerate(r[q-2:],1):
                            for d in range(1,b+w):
                                outside[d]=max(outside[d],rank)
                    slack=left-sum(outside)
                    if slack<0:
                        return
                    def alloc(j,sl,k):
                        if j==q:
                            yield m,rays,k
                            return
                        lo=k[-1] if j and rays[j]==rays[j-1] else base[j]
                        for x in range(lo,base[j]+sl+1):
                            yield from alloc(j+1,sl+base[j]-x,k+(x,))
                    yield from alloc(0,slack,())
                # 1+sum(len(r)) quotient points force ceil((n+3)/2)
                # slopes. Equivalently sum(2*base+len(r)) <= 2*(p-1+q)-4.
                yield from gen(0,0,p-1,2*(p-1+q)-4,(),())

@cache
def tight_test(p,m,ray,chords):
    # Shared vertical normalization A=[0,m). Within this ray put its
    # marked largest fiber at t=1, and shear so that B_1=[0,b).
    # With a forced progression these give the unique normalized tight C.
    b=ray[0]
    A=tuple(range(m))
    B=tuple(range(b))
    C={x%p for x in range(1-m,b)}
    inv=[0]+[pow(i,-1,p) for i in range(1,p)]
    domains={}
    for t in range(2,p):
        dom=[z for z in range(p) if all((z-a)*inv[t]%p in C for a in A)]
        if chords:
            dom=[z for z in dom if all((z-y)*inv[t-1]%p in C for y in B)]
        if dom:
            domains[t]=dom
    sizes=sorted(map(len,domains.values()),reverse=True)
    if len(sizes)<len(ray)-1 or any(n<w for n,w in zip(sizes,ray[1:])):
        return False
    if not chords:
        return True
    def extend(i,chosen):
        if i==len(ray):
            return True
        for t,dom in domains.items():
            if t in chosen or (i>1 and ray[i]==ray[i-1] and t<next(reversed(chosen))):
                continue
            good=[z for z in dom if all((z-y)*inv[(t-s)%p]%p in C
                                        for s,Y in chosen.items() for y in Y)]
            for Z in combinations(good,ray[i]):
                chosen[t]=Z
                if extend(i+1,chosen):
                    return True
                del chosen[t]
        return False
    return extend(1,{})

def global_chord_lb(m,rays,k):
    q=len(rays)
    total=1+sum(k)
    for d in range(1,2*m):
        available=sum(x>=d for x in k)
        need=0
        for t in range((d+2)//2,m+1):
            if sum(r[0]>=t for r in rays)<2:
                break
            n=1+sum(sum(w>=t for w in r) for r in rays)
            need=max(need,(n+4)//2-available)
        for i,r in enumerate(rays):
            for j,s in enumerate(rays):
                if i!=j:
                    demand=sum(s[0]+w-1>=d for w in r)
                    need=max(need,demand-available+(k[i]>=d)+(k[j]>=d))
        total+=need
    return total

for p,expected in [(23,2),(29,61)]:
    rows=list(budget_rows(p))
    assert len(rows)==len(set(rows))==expected,(p,len(rows))
    hist=Counter()
    bins=Counter()
    profiles={}
    remainder=[]
    for m,r,k in rows:
        tight=[i for i in range(len(r)) if k[i]==m+r[i][0]-1<=p-2]
        ap=any(r[i][0]>=2 for i in tight)
        intersection=not ap or all(tight_test(p,m,r[i],False) for i in tight)
        local=intersection and (not ap or all(tight_test(p,m,r[i],True) for i in tight))
        lb=global_chord_lb(m,r,k)
        bins[lb]+=1
        for stage,ok in [('input',True),('AP forced',ap),('tight intersections feasible',intersection),
                         ('tight intraray chords feasible',local),('global capacity feasible',lb<=p)]:
            if ok:
                hist[stage]+=1
                profiles.setdefault(stage,set()).add((m,r))
        if local:
            remainder.append((m,r,k,ap,lb))
    print('p',p,'stage: (budgets,profiles)',
          {name:(hist[name],len(profiles.get(name,()))) for name in
           ['input','AP forced','tight intersections feasible','tight intraray chords feasible',
            'global capacity feasible']},flush=True)
    print('independent global chord lower-bound histogram:',sorted(bins.items()),flush=True)
    print('rows passing tight-ray local tests (including unforced A):',flush=True)
    for row in remainder:
        print(row)
```
