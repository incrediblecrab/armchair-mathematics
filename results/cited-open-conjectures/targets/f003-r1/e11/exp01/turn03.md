```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from random import Random
from sympy.combinatorics import Permutation, PermutationGroup

I = bytes(range(24))
def tab(g): return bytes.maketrans(I,g)
def inv(g):
    v=bytearray(24)
    for i,j in enumerate(g): v[j]=i
    return bytes(v)
def mask(s): return sum(1<<j for j in s)
def pts(w): return [j for j in I if w>>j&1]
def img(w,g): return mask(g[j] for j in pts(w))
poly=mask([0,1,5,6,7,9,11])
basis=[(poly<<i)|(1<<23) for i in range(12)]
code={0}
for w in basis: code.update([w^v for v in code])
octs=sorted(w for w in code if w.bit_count()==8)
five={mask(s):w for w in octs for s in combinations(pts(w),5)}
assert len(octs)==759 and len(five)==42504
o=octs[0]
out=pts(((1<<24)-1)^o)
planes=defaultdict(list)
for w in octs:
    if (w&o).bit_count()==4: planes[w&o].append(w&~o)
def direction(i,j):
    s=(1<<i)|(1<<j)
    return tuple(k for k,bs in planes.items() if any(b&s==s for b in bs))
direction0=direction(*out[:2])
u=list(I)
for i in out:
    j,=[j for j in out if j!=i and direction(i,j)==direction0]
    u[i]=j
gens=[bytes([(i+1)%23 for i in range(23)]+[23]),
      bytes([23]+[(-pow(i,-1,23))%23 for i in range(1,23)]+[0]),bytes(u)]
assert all(img(b,g) in code for g in gens for b in basis)
G=PermutationGroup([Permutation(list(g)) for g in gens])
assert G.order()==244823040

def cycles(a):
    cs=[]
    seen=set()
    for i in I:
        if i not in seen:
            c=[]
            j=i
            while j not in seen:
                seen.add(j); c.append(j); j=a[j]
            cs.append(tuple(c))
    return sorted(cs,key=lambda c:(-len(c),c))

def powerlist(a):
    r=[I]; at=tab(a); b=a
    while b!=I: r.append(b); b=b.translate(at)
    return r

@lru_cache(None)
def constraints(a,fix):
    cs=cycles(a)
    if fix:
        cs.remove((23,)); cs.insert(0,(23,))
    src=sum(cs,())
    tests=[]
    for k,j in enumerate(src):
        avail=mask(src[k:])
        check=[]
        for fivepos in combinations(range(min(k,10)),5):
            block=five[mask(src[t] for t in fivepos)]
            if block>>j&1 and block&avail!=avail:
                check.append(fivepos)
                avail &= block
                if avail.bit_count()==1: break
        tests.append(check)
    return cs,src,tests

def transporter_count(a,b,fix,first=False):
    cs,src,tests=constraints(a,fix)
    ds=cycles(b)
    if sorted(map(len,cs))!=sorted(map(len,ds)): return 0
    opts=defaultdict(list)
    for c in ds:
        if fix and c==(23,): continue
        for s in range(len(c)):
            d=c[s:]+c[:s]
            opts[len(c)].append((mask(d),d))
    dest=[0]*24
    bits=[0]*24
    def rec(t,k,used):
        if t==len(cs):
            perm=bytearray(24)
            for x,y in zip(src,dest): perm[x]=y
            return int(all(img(v,perm) in code for v in basis))
        total=0
        for m,d in ([(1<<23,(23,))] if fix and t==0 else opts[len(cs[t])]):
            if m&used: continue
            ok=True
            for z,v in enumerate(d,k):
                bit=1<<v
                bits[z]=bit; dest[z]=v
                for i,j,l,r,s in tests[z]:
                    if not five[bits[i]|bits[j]|bits[l]|bits[r]|bits[s]]&bit:
                        ok=False; break
                if not ok: break
            if ok:
                total+=rec(t+1,k+len(d),used|m)
                if first and total: return 1
        return total
    return rec(0,0,0)

def orbit(a,gens):
    edges=[(tab(g),inv(g)) for g in gens]
    C={a}; todo=[a]
    while todo:
        b=todo.pop(); bt=tab(b)
        for t,gi in edges:
            c=gi.translate(bt).translate(t)
            if c not in C: C.add(c); todo.append(c)
    return C

def scan(name,group,fix):
    size=int(group.order())
    sel=[]
    for g in group.generators:
        if not sel or not small.contains(g):
            sel.append(g); small=PermutationGroup(sel)
            if small.order()==size: break
    gens=[bytes(g(i) for i in I) for g in sel]
    rng=Random(size)
    total=1; cls=defaultdict(list)
    trials=0
    while total<size and trials<1200:
        trials+=1
        g=group.coset_unrank(rng.randrange(size))
        a=bytes(g(i) for i in I)
        for b in powerlist(a)[1:]:
            shape=tuple(map(len,cycles(b)))
            if any((b in C if C is not None else transporter_count(v,b,fix,True))
                   for v,C,n in cls[shape]): continue
            if max(shape)==2:
                C=orbit(b,gens); n=len(C)
            else:
                C=None; cen=transporter_count(b,b,fix)
                assert cen and size%cen==0
                n=size//cen
            cls[shape].append((b,C,n)); total+=n
            assert total<=size
        if trials%100==0: print(name,"draw",trials,"covered",total,"of",size,flush=True)
    print(name,"covered",total,"of",size,"draws",trials,flush=True)
    assert total==size
    reporder=sorted((len(powerlist(b)),shape,b,n,C) for shape,vs in cls.items() for b,C,n in vs)
    letters=Counter()
    for order,shape,b,n,C in reporder:
        letter=chr(65+letters[order]); letters[order]+=1
        powers=powerlist(b)
        exps=None
        for s in range(1,order):
            for r in range(s+1,order):
                if transporter_count(powers[s],powers[r],fix,True):
                    exps=(s,r); break
            if exps: break
        if exps is None:
            if C is None: C=orbit(b,gens)
            assert len(C)==n
            cert=None
            for r,h in enumerate(powers[1:],1):
                ht=tab(h)
                k=sum(c.translate(ht) in C for c in C)
                if k:
                    cert=(r,k); break
        else: cert=None
        print(name,str(order)+letter,"shape",dict(Counter(shape)),"size",n,
              "power fusion",exps,"(h exponent,k)",cert,
              "rep","".join(chr(65+i) for i in b),flush=True)
    print(name,"DONE",len(reporder),flush=True)

scan("M23",G.stabilizer(23),True)
scan("M24",G,False)
```
