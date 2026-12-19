```python
from itertools import permutations, combinations
from collections import Counter
import numpy as np
import pickle, zlib, base64

# Each run has a fresh filesystem. Regenerate the marked fold orbits here.
def span(rows):
    s = [0]
    for x in rows:
        s += [v ^ x for v in s]
    return s

def bits(m):
    while m:
        v = m & -m
        yield v.bit_length()-1
        m -= v

def quotient(rows, n):
    d = {}
    for x in rows:
        for i in sorted(d, reverse=True):
            if x >> i & 1: x ^= d[i]
        if x:
            i = x.bit_length()-1
            for j in d:
                if d[j] >> i & 1: d[j] ^= x
            d[i] = x
    free = [j for j in range(n) if j not in d]
    def f(x):
        for j,r in d.items():
            if x >> j & 1: x ^= r
        return sum((x >> j & 1) << i for i,j in enumerate(free))
    return f, span(1 << j for j in free)

def perm(v,p): return tuple(v[i] for i in p)
aff = [tuple(x^t for x in span([a,b,c])) for a,b,c in permutations(range(1,8),3)
       if c != a^b for t in range(8)]
def counts(cap,k):
    if not cap:
        if k == 0: yield ()
        return
    for i in range(max(0,k-sum(cap[1:])),min(k,cap[0])+1):
        for r in counts(cap[1:],k-i): yield (i,)+r

def placements(odd):
    for m in ((0,0,0,8,4,4,4,4),(2,2,2,2,2,2,2,10)):
        st = [p for p in aff if perm(m,p)==m]
        for t in (range(8) if odd else (-1,)):
            if odd and (m[t]<3 or min(p[t] for p in st)!=t): continue
            st1 = [p for p in st if not odd or p[t]==t]
            left = tuple(x-3*(i==t) for i,x in enumerate(m))
            for ps in counts(tuple(x//2 for x in left),7 if odd else 9):
                if any(perm(ps,p)<ps for p in st1): continue
                cols = ([i for i in range(8) for _ in range(left[i]-2*ps[i])]
                        +[i for i in range(8) for _ in range(ps[i])]+([t] if odd else []))
                yield cols,[p for p in st1 if perm(ps,p)==ps]

def smallgens(group):
    done={tuple(range(8))}; gs=[]
    for p in group:
        if p in done: continue
        gs.append(p); todo=list(done)
        while todo:
            u=todo.pop()
            for g in gs:
                v=perm(u,g)
                if v not in done: done.add(v); todo.append(v)
        if len(done)==len(group): break
    return gs

def canon(a,b,c):
    a,b,c=sorted((a,b,c),reverse=True)
    if a.bit_length()==b.bit_length(): b ^= a
    if a.bit_length()==c.bit_length(): c ^= a
    if b<c: b,c=c,b
    if b.bit_length()==c.bit_length(): c ^= b
    if a & (1<<(b.bit_length()-1)): a ^= b
    pc=1<<(c.bit_length()-1)
    return c,b^c if b&pc else b,a^c if a&pc else a

def folds(odd,w,wt):
    allow=(wt%2==0)&(wt%8!=4)
    for cols,st in placements(odd):
        rows=[32767]+[sum((x>>i&1)<<j for j,x in enumerate(cols)) for i in range(3)]
        f,reps=quotient(rows,15)
        good=set(map(int,np.flatnonzero(np.all(allow[np.array(reps)[:,None]^span(rows)],axis=1))))-{0}
        spaces=set()
        for a in good:
            pa=1<<(a.bit_length()-1)
            bs={b for b in good if b>a and not b&pa and b^a in good}
            for b in bs:
                pb=1<<(b.bit_length()-1)
                spaces.update((a,b,c) for c in bs if c>b and not c&pb and c^b in bs)
        buckets={}
        for j,key in enumerate(zip(w,cols)): buckets.setdefault(key,[]).append(j)
        perms=[]
        for inds in buckets.values():
            for i,j in zip(inds,inds[1:]):
                p=list(range(15));p[i],p[j]=j,i;perms.append(p)
        for g in smallgens(st):
            p=list(range(15))
            for (v,x),inds in buckets.items():
                for i,j in zip(inds,buckets[v,g[x]]): p[i]=j
            perms.append(p)
        maps=[span(f(1<<p[reps[1<<i].bit_length()-1]) for i in range(11)) for p in perms]
        while spaces:
            root=spaces.pop(); todo=[root]
            while todo:
                a,b,c=todo.pop()
                for g in maps:
                    v=canon(g[a],g[b],g[c])
                    if v in spaces: spaces.remove(v); todo.append(v)
            q,_=quotient(rows+[reps[i] for i in root],15)
            lab=[q(1<<i) for i in range(15)]
            lm=[m for m in range(1,256) if all(((x&m).bit_count()-v)%2==0 for x,v in zip(lab,w))]
            assert len(lm)==1
            bit=lm[0]&-lm[0]
            yield tuple((x&(bit-1))|((x>>1)&-bit) for x in lab)

def parts(n,sizes):
    def rec(left,k,prev):
        if k==len(sizes):
            yield ()
        else:
            for inds in combinations(bits(left),sizes[k]):
                m=sum(1<<i for i in inds)
                if k and sizes[k-1]==sizes[k] and m<=prev: continue
                for r in rec(left^m,k+1,m): yield (m,)+r
    return list(rec((1<<n)-1,0,0))

def pack(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")

def pre(s,n,odd,wt):
    masks=np.arange(32768)
    return [[masks[((masks&((b<<s)|(bt<<14)))==0)&((wt+b.bit_count()+bt)%8==4)]
             for bt in range(1+odd)] for b in range(1<<n)]

def xdiff(L,p):
    z=list(bits(L))
    if len(z)>64: return (1<<128)-2
    return sum(1<<d for d in {x^y^p for x in z for y in z} if d)

def compatible(D):
    A,B,C=sorted(D,key=int.bit_count)
    if not A: return False
    if B.bit_count()+C.bit_count()>128: return True
    b=list(bits(B))
    return any(C>>(x^y)&1 for x in bits(A) for y in b)

full=(1<<128)-2
for odd in (False,True):
    s,n=(7,7) if odd else (6,9)
    w=[1]*s+[2]*n+[3]*odd
    wt=np.zeros(1,dtype=np.int16)
    for v in w: wt=np.concatenate((wt,wt+v))
    ix=pre(s,n,odd,wt)
    sizeslist=[(3,3,1),(3,2,2)] if odd else [(3,3,3)]
    pinfo={}
    for sizes in sizeslist:
        arr=[]
        for p in parts(n,sizes):
            z=sum(1<<b for b in range(1<<n)
                  if len({(b&m).bit_count()%2 for m in p})==1)
            arr.append((p,z))
        pinfo[sizes]=arr
    stats={k:Counter() for k in sizeslist}
    nf=0; survivors=[]
    for h in folds(odd,w,wt):
        nf+=1
        sums=np.array(span(h),dtype=np.uint8)
        tab=[[pack(np.bincount(sums[ii],minlength=128)==0) for ii in modes] for modes in ix]
        no0=sum(1<<b for b,t in enumerate(tab) if not t[0])
        no1=sum(1<<b for b,t in enumerate(tab) if odd and not t[1])
        pc=h[s:s+n]
        edge={(i,j):xdiff(tab[(1<<i)|(1<<j)][0],pc[i]) for i,j in combinations(range(n),2)}
        gd={}
        for k in {v for sizes in sizeslist for v in sizes}:
            for inds in combinations(range(n),k):
                d=full
                for i,j in combinations(inds,2): d &= edge[i,j]
                if odd:
                    for i in inds: d &= xdiff(tab[1<<i][1],pc[i])
                gd[sum(1<<i for i in inds)]=d
        diffs={}
        def constraint(b,t,i):
            key=(b,t,i)
            if key not in diffs: diffs[key]=xdiff(tab[b][t],pc[i])
            return diffs[key]
        for sizes,arr in pinfo.items():
            hist=stats[sizes]
            for p,z in arr:
                hist["colourings"]+=1
                if no0&z or no1&~z: continue
                hist["nonempty holes"]+=1
                D=[gd[m] for m in p]
                if not compatible(D): continue
                hist["edge doubling"]+=1
                # For each applicable broken set, switching index i requires
                # that its endpoint difference pc[i]^d_colour belong to L+L.
                for b in range(1,1<<n):
                    t=1-(z>>b&1)
                    if t and not odd: continue
                    L=tab[b][t]
                    if L.bit_count()>64: continue
                    for j,m in enumerate(p):
                        for i in bits(m&b): D[j] &= constraint(b,t,i)
                    if not all(D): break
                if not compatible(D): continue
                hist["all switch differences"]+=1
                survivors.append((bytes(h),p,tuple(D)))
    print("odd",odd,"fold reps",nf,"statistics",[(k,dict(v)) for k,v in stats.items()],
          "surviving distinct folds",len(set(h for h,p,D in survivors)),flush=True)
    if survivors:
        # Compact fold labels only; colourings/tables are cheaply regenerated.
        labs=sorted(set(h for h,p,D in survivors))
        print("surviving fold labels, zlib/base85 concatenated 15-byte rows:",
              base64.b85encode(zlib.compress(b"".join(labs),9)).decode(),flush=True)
```
