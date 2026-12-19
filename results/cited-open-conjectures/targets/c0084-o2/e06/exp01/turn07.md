```python
from collections import Counter
from functools import lru_cache
import time

def mv(M,p):
    a,b,c,d=M; x,y=p
    return a*x+b*y,c*x+d*y
def mm(M,N):
    a,b,c,d=M; e,f,g,h=N
    return a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h
Id=(1,0,0,1); s1=(-1,0,3,1); s2=(1,1,0,-1); st=(1,0,-3,-1)
F=[Id]
for m in F:
    for s in (s1,s2):
        v=mm(m,s)
        if v not in F: F.append(v)
inv=[next(v for v in F if mm(v,u)==Id) for u in F]
mr=[[F.index(mm(m,s)) for m in F] for s in (st,s1,s2)]
D=[mv(m,(0,1)) for m in F]
roots=((1,0),(0,1),(1,1),(2,1),(3,1),(3,2))
refs={}
for v,vi in zip(F,inv):
    for s,c in ((s1,(2,-3)),(s2,(-1,2))):
        r=mm(mm(v,s),vi); u=mv(v,c)
        if u<(0,0): u=tuple(-i for i in u)
        refs[r]=u
def step(w,i):
    a,b,f=w; x,y=D[f] if not i else (0,0)
    return a+x,b+y,mr[i][f]
def dom(p):
    return next(t for M in F if min(t:=mv(M,p))>=0)
def bits(m):
    while m:
        b=m&-m; yield b.bit_length()-1; m-=b
def test(N):
    start=time.monotonic()
    E=(0,0,0); G=[E]; ids={E:0}; words=[""]; L=[0]; parents=[(0,0)]
    for j,w in enumerate(G):
        if L[j]==N: break
        for i in range(3):
            y=step(w,i)
            if y in ids: continue
            ids[y]=len(G); G.append(y); words.append(words[j]+str(i)); L.append(L[j]+1); parents.append((j,i))
    mult=[[ids.get(step(w,i),-1) for w in G] for i in range(3)]
    ideals=[]; down=[]; up=[0]*len(G); near=[0]*len(G); near2=[0]*len(G)
    gaps=[(2*n+m,3*n+2*m) for n,m in map(lambda w:dom(w[:2]),G)]
    for j,w in enumerate(G):
        if j==0:
            ideals.append(1); down.append([]); continue
        par,i=parents[j]
        dn=[par]+[mult[i][k] for k in down[par]]
        assert min(dn)>=0 and len(set(dn))==L[j]
        down.append(dn); bit=1<<j; I=bit
        for k in dn:
            up[k]|=bit
            if L[k]+1==L[j]: I|=ideals[k]
        ideals.append(I)
    for k,(a,b,f) in enumerate(G):
        for r,(u,v) in refs.items():
            c,d=mv(r,(a,b)); h=F.index(mm(r,F[f]))
            v0=(a-c)//u if u else (b-d)//v
            assert (c+v0*u,d+v0*v)==(a,b)
            # All downward levels lie between these two anchors or at them.
            # Locate the actual first two upward images on each exterior ray,
            # including anchors: compare lengths, not just coordinate distance.
            C,D0=sorted((0,v0))
            for anchor,sign in ((C,-1),(D0,1)):
                count=0
                for off in range(4):
                    t=anchor+sign*off
                    y=ids.get((c+t*u,d+t*v,h))
                    if y is None: continue
                    if L[y]<=L[k]: continue
                    count+=1
                    if count==1: near[k]|=1<<y
                    if count<=2: near2[k]|=1<<y
    pairs=zero=possible=fail=0; H=Counter(); minima=Counter(); maxgap=Counter()
    witnesses={}; maxdist=0; maxsmall=0; zerogap=Counter()
    for j,I in enumerate(ideals):
        ell=L[j]; P=closure=0; pairs+=I.bit_count()
        for i in bits(I):
            if L[i]+(up[i]&I).bit_count()>ell:
                P|=1<<i
                closure|=ideals[i]
        zero+=I.bit_count()-P.bit_count()
        U,V=gaps[j]
        for i in bits(I&~P):
            a,b=gaps[i]; zerogap[min(U-a,V-b)]+=1
        for i in bits(closure&~P):
            possible+=1
            det=P&up[i]; k=det.bit_count()
            fail+=not k
            key=(bool(det&near[i]),bool(det&near2[i]),bool(k))
            H[key]+=1
            if not key[0] and key not in witnesses:
                witnesses[key]=(words[j],words[i],[(words[t],L[t]-L[i]) for t in bits(det)])
            if k: minima[min(L[t]-L[i] for t in bits(det))]+=1
            a,b=gaps[i]; maxgap[min(U-a,V-b)]+=1
            maxdist=max(maxdist,U-a,V-b); maxsmall=max(maxsmall,min(U-a,V-b))
    print("length, tops, pairs, zeros, zeros below positives, failures:",N,len(G),pairs,zero,possible,fail)
    print("nearest-on-either-ray, within first two, any:",sorted(H.items()),"exceptions",witnesses)
    print("smallest detecting length jump:",sorted(minima.items()))
    print("min of dominant short/long support gaps, all zeros:",sorted(zerogap.items()))
    print("same histogram for zeros below positives:",sorted(maxgap.items()),"largest individual gap:",maxdist)
    print("seconds:",round(time.monotonic()-start,1))
test(60)
```
