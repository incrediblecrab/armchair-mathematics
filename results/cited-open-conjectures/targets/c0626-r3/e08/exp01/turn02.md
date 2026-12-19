```python
from itertools import permutations, product
from collections import Counter, deque
from pathlib import Path
import tempfile, pickle
import numpy as np

work = Path(tempfile.mkdtemp(prefix="egz-c44-25-"))
print("workspace", work, flush=True)

def span(rows):
    a = [0]
    for r in rows:
        a += [x ^ r for x in a]
    return a

aff = [tuple(x ^ t for x in span([a,b,c])) for a,b,c in permutations(range(1,8),3)
       if c != a^b for t in range(8)]
def perm(v,p):
    return tuple(v[i] for i in p)
def counts(cap,need):
    if not cap:
        if not need: yield ()
        return
    for i in range(max(0,need-sum(cap[1:])),min(need,cap[0])+1):
        for s in counts(cap[1:],need-i): yield (i,)+s
def placements(m,odd):
    stab = [p for p in aff if perm(m,p)==m]
    for t in (range(8) if odd else (-1,)):
        if t>=0 and (m[t]<3 or min(p[t] for p in stab)!=t): continue
        st = [p for p in stab if t<0 or p[t]==t]
        left = tuple(v-3*(i==t) for i,v in enumerate(m))
        for ps in counts(tuple(v//2 for v in left),7 if odd else 9):
            if any(perm(ps,p)<ps for p in st): continue
            ss = tuple(v-2*n for v,n in zip(left,ps))
            cols = ([i for i,n in enumerate(ss) for _ in range(n)] +
                    [i for i,n in enumerate(ps) for _ in range(n)] + ([t] if odd else []))
            yield cols, [p for p in st if perm(ps,p)==ps]
def reduced(rs):
    d={}
    for x in rs:
        for i in sorted(d,reverse=True):
            if x>>i&1: x ^= d[i]
        if x:
            i=x.bit_length()-1
            for j in d:
                if d[j]>>i&1: d[j]^=x
            d[i]=x
    return d
def syndrome(d,n):
    free=[j for j in range(n) if j not in d]
    def f(x):
        for j,r in d.items():
            if x>>j&1: x ^= r
        return sum(((x>>j)&1)<<i for i,j in enumerate(free))
    return f,span([1<<j for j in free])
def smallgens(group):
    ident=tuple(range(len(group[0])))
    done={ident}; gs=[]
    for p in group:
        if p in done: continue
        gs.append(p)
        todo=list(done)
        while todo:
            u=todo.pop()
            for g in gs:
                v=perm(u,g)
                if v not in done: done.add(v); todo.append(v)
        if len(done)==len(group): break
    return gs
def canon3(a,b,c):
    a,b,c=sorted((a,b,c),reverse=True)
    if a.bit_length()==b.bit_length(): b ^= a
    if a.bit_length()==c.bit_length(): c ^= a
    if b<c: b,c=c,b
    if b.bit_length()==c.bit_length(): c ^= b
    if a & (1<<(b.bit_length()-1)): a ^= b
    pc=1<<(c.bit_length()-1)
    if a & pc: a ^= c
    if b & pc: b ^= c
    return c,b,a

def collect(cols,st,weights):
    rows=[32767]+[sum((x>>i&1)<<j for j,x in enumerate(cols)) for i in range(3)]
    red,reps=syndrome(reduced(rows),15)
    wt=np.array([0],dtype=np.uint8)
    for w in weights: wt=np.concatenate([wt,wt+w])
    goodmask=(wt%2==0)&(wt%8!=4)
    allowed=np.all(goodmask[np.array(reps)[:,None]^np.array(span(rows))],axis=1)
    good=set(map(int,np.flatnonzero(allowed)))-{0}
    spaces=set()
    for a in good:
        pa=1<<(a.bit_length()-1)
        bs={b for b in good if b>a and not b&pa and b^a in good}
        for b in bs:
            pb=1<<(b.bit_length()-1)
            for c in bs:
                if c>b and not c&pb and c^b in bs: spaces.add((a,b,c))
    buckets={}
    for j,key in enumerate(zip(weights,cols)): buckets.setdefault(key,[]).append(j)
    gen=[]
    for inds in buckets.values():
        for i,j in zip(inds,inds[1:]):
            p=list(range(15));p[i],p[j]=j,i; gen.append(p)
    for g in smallgens(st):
        p=list(range(15))
        for (w,x),inds in buckets.items():
            for i,j in zip(inds,buckets[w,g[x]]): p[i]=j
        gen.append(p)
    maps=[]
    for p in gen:
        f=span([red(1<<p[reps[1<<i].bit_length()-1]) for i in range(11)])
        if any(f[i]!=i for i in (1<<j for j in range(11))): maps.append(f)
    ans=[]
    while spaces:
        root=spaces.pop(); todo=[root]; size=1
        while todo:
            a,b,c=todo.pop()
            for f in maps:
                nxt=canon3(f[a],f[b],f[c])
                if nxt in spaces:
                    spaces.remove(nxt); todo.append(nxt); size+=1
        basis=rows+[reps[i] for i in root]
        ff,_=syndrome(reduced(basis),15)
        labels=tuple(ff(1<<i) for i in range(15))
        assert len(set(span(labels)))==256 and all(goodmask[span(basis)])
        ans.append((labels,size))
    return ans
seeds=set()
for s in product((-1,1),repeat=7):
    m=tuple(3+sum(a*(-1)**((i&j).bit_count()%2) for i,a in enumerate(s,1)) for j in range(8))
    if min(m)>=0: seeds.add(min(perm(m,p) for p in aff))
data={}
for odd in (False,True):
    weights=[1]*7+[2]*7+[3] if odd else [1]*6+[2]*9
    cases=[x for m in sorted(seeds) for cols,st in placements(m,odd)
           for x in collect(cols,st,weights)]
    data[odd]=cases
    singles=Counter(tuple(sorted(Counter(l[:weights.count(1)]).values(),reverse=True)) for l,_ in cases)
    print("odd",odd,"seed-marked orbit reps",len(cases),"raw",sum(n for _,n in cases),
          "singleton multiplicities",sorted(singles.items()),flush=True)
with (work/"folds.pkl").open("wb") as f: pickle.dump(data,f)
```


