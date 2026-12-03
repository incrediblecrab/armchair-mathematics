```python
from pathlib import Path
import shutil, time
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
work = Path("/tmp/p6_m12_z2bjx8ah")
exec((work/"engine.py").read_text())
print("graph generators:",[(p,shutil.which(p)) for p in ("geng","nauty-geng")],flush=True)

profiles = r'''
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache
from collections import Counter
from math import comb

def covers(w,we,t):
    E=[(1<<i)|(1<<j) for i,j in we]
    return [sum(1<<j for j in c) for c in combinations(range(w),t)
            if all(any((1<<j)&e for j in c) for e in E)]

def partitions(total,least=1):
    if not total:
        yield ()
    for i in range(least,total+1):
        for p in partitions(total-i,i):
            yield (i,)+p

def deg10():
    for q in range(7):
        yield ('star',4,q),5,[(0,i) for i in range(1,5)],[1]*q+[0]*(10-q),[]
    for q in range(5,11):
        for p in partitions(q):
            if len(p)<5:
                continue
            rows=[]
            starts=[]
            for i,g in enumerate(p):
                starts.append(len(rows))
                rows.extend([1<<i]*g)
            rows.extend([0]*(10-q))
            perms=[]
            for j in range(len(p)-1):
                if p[j]!=p[j+1]:
                    continue
                perm=list(range(10))
                a,b=starts[j:j+2]
                for z in range(p[j]):
                    perm[a+z],perm[b+z]=b+z,a+z
                perms.append(perm)
            yield ('independent',p),len(p),[],rows,perms

def scalar(d,w,we,rows):
    t=11-d
    s=w-t
    q=sum(r.bit_count() for r in rows)
    cap=d*(d+1)//2+q+len(we)-56
    if 2*cap<q:
        return False
    adj=[0]*w
    for i,j in we:
        adj[i]|=1<<j
        adj[j]|=1<<i
    if any(not 1<=a.bit_count()+sum(r>>i&1 for r in rows)<=d for i,a in enumerate(adj)):
        return False
    C=covers(w,we,t)[0]
    full=(1<<w)-1
    I=[]
    z=C
    while True:
        if all(not adj[i]&z for i in bits(z)):
            I.append(z | ((full^C) & ~sum_or(adj[i] for i in bits(z))))
        if not z:
            break
        z=(z-1)&C
    def need(mask):
        return max(0,s-max((i&~mask).bit_count() for i in I))
    deg=list(r.bit_count() for r in rows)
    for a,r in enumerate(rows):
        for j in bits(r):
            k=need(r|adj[j])
            if k>sum(not (rr>>j&1) for rr in rows) or comb(k+1,2)>cap:
                return False
            deg[a]=max(deg[a],k)
    if sum(deg)>2*cap:
        return False
    for i,j in we:
        k=need(adj[i]|adj[j])
        if k>1 and (k>sum(not r&((1<<i)|(1<<j)) for r in rows) or comb(k,2)>cap):
            return False
    return True

def sum_or(it):
    v=0
    for i in it:
        v|=i
    return v

def deg9():
    # A star with h>=3 has q<=18-h, so cap=q+h-11<=7.
    # A center-leaf repair needs h-1 core vertices when h>=3,
    # hence h<=5. For h=3 the degree sum q<=2cap is impossible.
    # For h=4,5 at least q-9 rows hit the center; each needs core
    # degree >=h-1 from its center repair, at least h-3 above row size.
    # Thus q+(q-9)(h-3)<=2(q+h-11), impossible for q>=22-2h.
    # For h=2, q=18, so every row is a two-cover.
    for z in range(3,10):
        w=z+3
        we=[(0,1),(0,2)]
        for a in range(10):
            for b in range(10-a):
                for c in range(b,10-a-b):
                    for sizes in partitions(9-a-b-c):
                        if len(sizes)!=z:
                            continue
                        rows=[6]*a+[3]*b+[5]*c
                        for j,f in enumerate(sizes,3):
                            rows += [1 | (1<<j)]*f
                        yield ('star2',a,b,c,sizes),w,we,rows,[]
    # Minimum cover number two: every W vertex has positive W-degree,
    # since a W-isolate lies in no minimum cover and cannot hit A.
    seen=set()
    for e in (0,1):
        for f,g,h in product(range(10),repeat=3):
            if e+f+h>9 or e+g+h>9:
                continue
            w=2+f+g+h
            if w<6:
                continue
            we=([(0,1)] if e else [])+[(0,j) for j in range(2,2+f)]+[(1,j) for j in range(2+f,2+f+g)]
            we += [(i,j) for j in range(2+f+g,w) for i in (0,1)]
            adj=[0]*w
            for i,j in we:
                adj[i]|=1<<j
                adj[j]|=1<<i
            if min(adj)==0 or max(v.bit_count() for v in adj)==len(we):
                continue
            C=covers(w,we,2)
            def sig(c):
                i,j=bits(c)
                v,y=adj[i]&~c,adj[j]&~c
                return (int(bool(adj[i]&(1<<j))),*sorted(((v&~y).bit_count(),(y&~v).bit_count())),(v&y).bit_count())
            k=min(map(sig,C))
            if k in seen:
                continue
            seen.add(k)
            opts=sorted({0,*C,*(1<<v for c in C for v in bits(c))})
            for rows in combinations_with_replacement(opts,9):
                q=sum(r.bit_count() for r in rows)
                if q+2*len(we)<22:
                    continue
                yield ('cover2',k),w,we,rows,[]
'''
(work/"profiles.py").write_text(profiles)
exec(profiles)
start=time.monotonic()
raw=Counter()
passing=Counter()
good=[]
for i,(label,w,we,rows,perms) in enumerate(deg9()):
    raw[label[0]]+=1
    if scalar(9,w,we,rows):
        good.append((label,w,we,rows,perms))
        passing[label[0],w]+=1
print("d9 raw",dict(raw),"passing by shape and |W|",dict(passing),"total",len(good),
      "seconds",round(time.monotonic()-start,1),flush=True)
import pickle
(work/"good9.pkl").write_bytes(pickle.dumps(good))
c10=list(deg10())
for i in [4,10,13]:
    label,w,we,rows,perms=c10[i]
    print("d10 pending",i,label,"passes scalar",scalar(10,w,we,rows),flush=True)
    if scalar(10,w,we,rows):
        out,st=search(10,w,we,rows,perms,conflicts=100000)
        print("d10 result",i,out,dict(st),"seconds",round(time.monotonic()-start,1),flush=True)
```

