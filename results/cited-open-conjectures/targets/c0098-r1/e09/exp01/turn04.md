```python
from pathlib import Path
from itertools import combinations, product, permutations
from functools import cache
from math import gcd, comb
from collections import Counter
import json, time

work = Path("/tmp/h37r3_wqol_8dm")
rows = [s.split() for s in (work/"after_anchor.txt").read_text().splitlines() if s.strip()]
P, L, ALL = 37, 36, (1 << 36)-1
div = tuple(q for q in range(1,37) if 36%q == 0)
pairs = ((0,1),(0,2),(1,2))
rays = ((1,0),(0,1),(-1,-1))
def direction(x,y):
    return y*pow(x,-1,37)%37 if x%37 else 37
internal = {direction(*v) for v in rays}
@cache
def cosmask(pair,q,e):
    i,j = pairs[pair]
    v,u = rays[i],rays[j]
    m = 0
    for t in range(e,e+36,36//q):
        b=pow(2,t,37)
        z=direction(b*u[0]-v[0], b*u[1]-v[1])
        if z not in internal:
            m |= 1<<z
    return m
CM = {(i,q):tuple(cosmask(i,q,e) for e in range(36)) for i in range(3) for q in div}
@cache
def anchor_lb(qs):
    a,b,c = (CM[i,q] for i,q in enumerate(qs))
    return min((a[x]|b[y]|c[(y-x)%36]).bit_count() for x in range(36) for y in range(36))
@cache
def opts(x,y,U):
    return tuple(q for q in div if q*((x+q-1)//q+(y+q-1)//q-1)<=U)

def rot(mask,t):
    return ((mask<<t)|(mask>>(36-t))) & ALL
@cache
def bits(mask):
    return tuple(i for i in range(36) if mask>>i&1)
@cache
def classes(n,g,cap,restr):
    # Representatives up to translation. The support occupies ceil(n/g)
    # H_g-cosets in one H_cap-coset. Normalize the latter to H_cap.
    step=36//g
    cosets=[sum(1<<e for e in range(j,36,step)) for j in range(0,step,36//cap)]
    out=set()
    for chosen in combinations(cosets,(n+g-1)//g):
        v=sum(chosen)
        if any(len({e%(36//q) for e in bits(v)})>b for q,b in restr):
            continue
        out.add(min(rot(v,e) for e in range(0,36,36//cap)))
    return tuple(sorted(out))
@cache
def translates(mask):
    return tuple(sorted({rot(mask,i) for i in range(36)}))
@cache
def single(mask,pair,q):
    lookup=CM[pair,q]
    ls=bits(mask)
    def one(j):
        m=0
        for i in ls: m |= lookup[(j-i)%36]
        return m
    return tuple(one(j) for j in range(36))
def mask_union(masks):
    z=0
    for m in masks:z|=m
    return z

class Limit(Exception): pass
def select_third(A,B,c,base,budget,dl):
    # With rays 0 and 1 fixed, the mask charged by each height on ray
    # 2 is independent of every other height chosen on that same ray.
    groups={}
    for i,(a,b) in enumerate(zip(A,B)):
        m=(a|b)&~base
        if (m|base).bit_count()<=budget:
            groups[m]=groups.get(m,0)|(1<<i)
    if sum(g.bit_count() for g in groups.values())<c:return 0
    remcost=budget-base.bit_count()
    items=sorted(groups.items(),key=lambda x:(x[0].bit_count(),-x[1].bit_count()))
    def dfs(items,need,mask,sel):
        if time.monotonic()>dl:raise Limit
        while True:
            free=0; rest=[]
            for m,g in items:
                z=mask|m
                if z==mask: free|=g
                elif z.bit_count()<=remcost:rest.append((m,g))
            sel|=free; need-=free.bit_count()
            if need<=0:return sel
            if sum(g.bit_count() for _,g in rest)<need:return 0
            if not rest:return 0
            m,g=rest[0]; items=rest[1:]
            yes=dfs(items,need-g.bit_count(),mask|m,sel|g)
            if yes:return yes
    return dfs(items,c,0,0)

def verify(sizes,H):
    assert all(v.bit_count()==n for v,n in zip(H,sizes))
    return mask_union(single(H[i],t,1)[x] for t,(i,j) in enumerate(pairs)
                      for x in bits(H[j])).bit_count()

def search(sizes,budget,per_sig):
    U=budget+1
    choices=[]
    for qs in product(*(opts(sizes[i],sizes[j],U) for i,j in pairs)):
        if anchor_lb(qs)>budget:continue
        qq=[[0]*3 for _ in range(3)]
        cap=[36]*3; rs=[[] for _ in range(3)]
        for (i,j),q in zip(pairs,qs):
            qq[i][j]=qq[j][i]=q
            for u,v in ((i,j),(j,i)):
                b=U//q+1-(sizes[v]+q-1)//q
                rs[u].append((q,b))
                if b==1:cap[u]=gcd(cap[u],q)
        if any(n>c for n,c in zip(sizes,cap)):continue
        # Thickening S_i by the intersection of its two incident ratio
        # stabilizers does not change either original ratio set. Dropping
        # surplus cosets and later trimming to n_i can only remove directions.
        g=[gcd(*(qq[i][j] for j in range(3) if j!=i)) for i in range(3)]
        number=[comb(cap[i]//g[i],(sizes[i]+g[i]-1)//g[i]) for i in range(3)]
        perm=min(permutations(range(3)),key=lambda t:
                 number[t[0]]*number[t[1]]*(36//cap[t[1]]))
        i,j,h=perm
        est=number[i]*number[j]*(36//cap[j])
        choices.append((est,perm,qq,cap,rs,g,number))
    skipped=False
    dl=time.monotonic()+per_sig
    try:
        for est,perm,qq,cap,rs,g,number in sorted(choices,key=lambda a:a[0]):
            if time.monotonic()>dl:raise Limit
            i,j,h=perm
            if max(number[i],number[j])>3500 or est>50000:
                skipped=True; continue
            left=classes(sizes[i],g[i],cap[i],tuple(rs[i]))
            right=classes(sizes[j],g[j],cap[j],tuple(rs[j]))
            for a in left:
                ab=single(a,0,qq[i][j]); ac=single(a,1,qq[i][h])
                for b0 in right:
                    for b in translates(b0):
                        if time.monotonic()>dl:raise Limit
                        base=mask_union(ab[x] for x in bits(b))
                        if base.bit_count()>budget:continue
                        c=select_third(ac,single(b,2,qq[j][h]),sizes[h],base,budget,dl)
                        if c:
                            H=[0]*3
                            for u,v in zip(perm,(a,b,c)):
                                H[u]=sum(1<<x for x in bits(v)[:sizes[u]])
                            assert verify(sizes,H)<=budget
                            return "YES",H
    except Limit:
        skipped=True
    return ("OPEN" if skipped else "NO"),None

freq=Counter()
meta=[]
for row in rows:
    k,da,db,dc,E,lb,lb1=map(int,row[:7])
    h=tuple(tuple(map(int,x.split(","))) for x in row[7:])
    key=(*sorted(t[0] for t in h),E-lb+lb1)
    freq[key]+=1;meta.append((k,key,h))
print("profile rows",len(rows),"distinct (unordered support sizes,level-one allowance)",len(freq),flush=True)
ans={}
start=time.monotonic()
for k in range(7,2,-1):
    keys=sorted({key for kk,key,h in meta if kk==k and key not in ans},
                key=lambda key:(-freq[key],key))
    for key in keys:
        left=245-(time.monotonic()-start)
        if left<=0:break
        ans[key]=search(key[:3],key[3],min(left,1.5 if k>=5 else .22))
    c=Counter(ans.get(key,("OPEN",None))[0] for kk,key,h in meta if kk==k)
    s=Counter(ans.get(key,("OPEN",None))[0] for kk,key,h in meta if kk==k and all(len(t)==1 for t in h))
    print("k",k,"level-one decisions",dict(c),"of which all fibers single",dict(s),flush=True)
    if k==6:
        for kk,key,h in meta:
            if kk==k: print("k6 detail",key,h,ans.get(key),flush=True)
(work/"level1.json").write_text(json.dumps([[list(key),status,H] for key,(status,H) in ans.items()]))
print("examined",len(ans),"signatures; seconds",round(time.monotonic()-start,2))
for key,(status,H) in ans.items():
    if status=="YES":
        print("example exact support witness (exponents of 2)",key,tuple(bits(v) for v in H),
              "external quotient directions",verify(key[:3],H))
        break
```
