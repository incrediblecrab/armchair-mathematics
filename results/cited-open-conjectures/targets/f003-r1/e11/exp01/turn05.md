```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import prod
from random import Random
from sympy import factorint
from sympy.combinatorics import Permutation, PermutationGroup

# HS:2 on the Higman-Sims graph. No character-table library required.
rng = Random(44352000)
poly = sum(1 << i for i in (0,1,5,6,7,9,11))
code = {0}
for i in range(12):
    b = (poly << i) | (1 << 23)
    code.update([b ^ w for w in code])
hexads = sorted(w >> 2 for w in code if w.bit_count() == 8 and w & 3 == 3)
assert len(hexads) == 77
N = 100
I = bytes(range(N))
A = [0]*N
def join(i,j):
    A[i] |= 1 << j
    A[j] |= 1 << i
for j in range(22):
    join(0,1+j)
    for k,b in enumerate(hexads):
        if b >> j & 1: join(1+j,23+k)
for i,j in combinations(range(77),2):
    if not hexads[i] & hexads[j]: join(23+i,23+j)
assert all(u.bit_count() == 22 for u in A)
assert all((A[i]&A[j]).bit_count() == (0 if A[i]>>j&1 else 6)
           for i,j in combinations(I,2))

def bits(m):
    while m:
        v = m & -m
        yield v.bit_length()-1
        m -= v
def aut(parts):
    while True:
        new = []
        left, right = zip(*parts)
        for x,y in parts:
            L,R = defaultdict(int),defaultdict(int)
            for i in bits(x): L[tuple((A[i]&m).bit_count() for m in left)] |= 1<<i
            for i in bits(y): R[tuple((A[i]&m).bit_count() for m in right)] |= 1<<i
            if L.keys()!=R.keys() or any(v.bit_count()!=R[k].bit_count() for k,v in L.items()):
                return None
            new.extend((v,R[k]) for k,v in L.items())
        if len(new)==len(parts): break
        parts=new
    uns=[(x.bit_count(),k) for k,(x,y) in enumerate(parts) if x&(x-1)]
    if not uns:
        v=bytearray(N)
        for x,y in parts: v[x.bit_length()-1]=y.bit_length()-1
        assert all(sum(1<<v[j] for j in bits(A[i]))==A[v[i]] for i in I)
        return bytes(v)
    _,k=min(uns)
    x,y=parts[k]; u=x&-x
    ys=list(bits(y)); rng.shuffle(ys)
    for j in ys:
        v=1<<j
        z=aut(parts[:k]+[(u,v),(x^u,y^v)]+parts[k+1:])
        if z is not None: return z
    return None

def sym(a): return Permutation(list(a),size=N)
def raw(a): return bytes(a.array_form)
def group(gens): return PermutationGroup([sym(a) for a in gens])
def tab(a): return bytes.maketrans(I,a)
def inv(a):
    v=bytearray(N)
    for i,j in enumerate(a): v[j]=i
    return bytes(v)
def powers(a):
    at=tab(a); v=[I]; b=a
    while b!=I: v.append(b); b=b.translate(at)
    return v

Jgens=[]; full=(1<<N)-1
while True:
    g=aut([(full,full)])
    if not Jgens or not J.contains(sym(g)):
        Jgens.append(g); J=group(Jgens)
        assert 88704000 % J.order() == 0
        if J.order()==88704000: break
Tgens=[]
while True:
    g=raw(J.coset_unrank(rng.randrange(88704000)))
    h=g.translate(tab(g))
    if not Tgens or not T.contains(sym(h)):
        Tgens.append(h); T=group(Tgens)
        assert 44352000 % T.order() == 0
        if T.order()==44352000: break
print("HS, HS:2 exact orders",T.order(),J.order(),"generators",len(Tgens),len(Jgens),flush=True)

@lru_cache(1024)
def colors(a):
    # Canonical per-point invariants under graph automorphisms intertwining a,b.
    P=powers(a)
    signatures=[tuple((v[i]==i, (A[i]>>v[i])&1) for v in P) for i in I]
    def relabel(sigs):
        d={s:k for k,s in enumerate(sorted(set(sigs)))}
        return tuple(d[s] for s in sigs)
    c=relabel(signatures)
    history=[tuple(sorted(Counter(signatures).items()))]
    while True:
        masks=[0]*(1+max(c))
        for i,k in enumerate(c): masks[k]|=1<<i
        D=[(c[i],c[a[i]],tuple((A[i]&m).bit_count() for m in masks)) for i in I]
        e=relabel(D)
        history.append(tuple(sorted(Counter(D).items())))
        if max(e)==max(c): return tuple(history),e
        c=e

@lru_cache(256)
def chain(sector,a):
    G=T if sector=="T" else J
    _,cl=colors(a); freq=Counter(cl)
    base=[]; visited=set()
    for x in sorted(I,key=lambda j:(freq[cl[j]],j)):
        if x in visited: continue
        j=x
        while j not in visited:
            visited.add(j); base.append(j); j=a[j]
        if len(base)>=10: break
    base,strong=G.schreier_sims_incremental(base=base[:12])
    strong=[raw(g) for g in strong]
    levels=[]
    last={}
    for x in base:
        ts={x:I}; q=[x]
        gt=[(g,tab(g)) for g in strong if g!=I]
        for j in q:
            for g,t in gt:
                v=g[j]
                if v not in ts:
                    ts[v]=ts[j].translate(t); q.append(v)
        pred=last.get(x)
        levels.append((x,ts,pred))
        last[a[x]]=x
        strong=[g for g in strong if g[x]==x]
        if all(g==I for g in strong): break
    assert prod(len(z) for _,z,_ in levels)==G.order()
    return levels

def transport(sector,a,b,first):
    sa,ca=colors(a); sb,cb=colors(b)
    if sa!=sb: return 0
    levels=chain(sector,a)
    bt=tab(b)
    def search(k,f):
        if k==len(levels):
            return int(a.translate(tab(f))==f.translate(bt))
        x,ts,pred=levels[k]
        forced=None if pred is None else b[f[pred]]
        ft=tab(f); n=0
        for z,t in ts.items():
            dest=f[z]
            if (forced is not None and dest!=forced) or ca[x]!=cb[dest]: continue
            n+=search(k+1,t.translate(ft))
            if first and n: return 1
        return n
    return search(0,I)

def orbit(a,gens):
    edges=[(tab(g),inv(g)) for g in gens]
    C={a}; q=[a]
    while q:
        b=q.pop(); bt=tab(b)
        for gt,gi in edges:
            h=gi.translate(bt).translate(gt)
            if h not in C: C.add(h); q.append(h)
    return C

rec={}
buckets=defaultdict(list)
totals=Counter(T=1,O=0)
@lru_cache(4096)
def sector(a): return "T" if T.contains(sym(a)) else "O"
def register(a):
    sec=sector(a); n=len(powers(a)); sig=colors(a)[0]
    key=(sec,n,sig)
    for v in buckets[key]:
        size,C=rec[v]
        if (a in C if C is not None else transport(sec,v,a,True)): return
    if n==2:
        C=orbit(a,Tgens if sec=="T" else Jgens)
        size=len(C)
    else:
        C=None
        cen=transport(sec,a,a,False)
        order=44352000 if sec=="T" else 88704000
        assert cen and order%cen==0
        size=order//cen
    rec[a]=(size,C); buckets[key].append(a)
    totals[sec]+=size
    assert totals[sec]<=44352000
    print("found",sec,n,"size",size,"covered",dict(totals),flush=True)

for trial in range(2000):
    a=raw(J.coset_unrank(rng.randrange(88704000)))
    for b in powers(a)[1:]:
        if totals[sector(b)]<44352000: register(b)
    if totals["O"]==totals["T"]==44352000: break
print("coverage",dict(totals),"of 44352000 per sector; draws",trial+1,flush=True)
rows=sorted(rec,key=lambda a:(sector(a)!="T",len(powers(a)),rec[a][0],a))
L={}; counts=Counter()
for a in rows:
    idx=sector(a)+str(len(powers(a)))
    L[a]=idx+chr(65+counts[idx]); counts[idx]+=1

print("HS local labels: sector, order, then increasing class size; tied sizes use the printed representative.")
for a in rows:
    sec=sector(a); P=powers(a); size,C=rec[a]
    ex=None
    for s in range(1,len(P)):
        for r in range(s+1,len(P)):
            if transport(sec,P[s],P[r],True):
                ex=(s,r); break
        if ex: break
    cert=None
    if not ex:
        if C is None: C=orbit(a,Tgens if sec=="T" else Jgens)
        assert len(C)==size
        def k(h):
            ht=tab(h)
            return sum(c.translate(ht) in C for c in C)
        for r,h in enumerate(P[1:],1):
            if sector(h)=="T" and (v:=k(h)):
                cert=("power",r,v); break
        if not cert and totals["T"]==44352000:
            for p in sorted(factorint(44352000//size)):
                vals=[(L[h],k(h)) for h in rows if sector(h)=="T" and len(powers(h))==p]
                if vals and all(v for _,v in vals):
                    cert=("Cauchy",p,vals); break
        if not cert:
            for b in rows:
                Q=powers(b)
                m=next((m for m in range(1,len(Q)) if transport(sec,a,Q[m],True)),None)
                if m is None: continue
                hit=next(((r,v) for r,h in enumerate(Q[1:],1) if sector(h)=="T" and (v:=k(h))),None)
                if hit:
                    cert=("root",L[b],m,*hit); break
    print("HS",L[a],"size",size,"fusion",ex,"coefficient",cert if cert else ("-" if ex else "UNRESOLVED"),
          "rep",a.hex() if counts[sec+str(len(P))]>1 else "-",flush=True)
```
