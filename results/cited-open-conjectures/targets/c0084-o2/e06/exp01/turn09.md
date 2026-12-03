```python
from collections import Counter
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
def step(w,i):
    a,b,f=w; x,y=D[f] if not i else (0,0)
    return a+x,b+y,mr[i][f]
def dom(p):
    return next(t for M in F if min(t:=mv(M,p))>=0)
def bits(m):
    while m:
        b=m&-m; yield b.bit_length()-1; m-=b
refs={}
for v,vi in zip(F,inv):
    for s,c0 in ((s1,(2,-3)),(s2,(-1,2))):
        r=mm(mm(v,s),vi); c=mv(v,c0)
        if c<(0,0): c=tuple(-i for i in c)
        refs[r]=c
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
    ideals=[]; down=[]; up=[0]*len(G); near=[0]*len(G); cover=[0]*len(G)
    gaps=[(2*n+m,3*n+2*m) for n,m in map(lambda w:dom(w[:2]),G)]
    for j,w in enumerate(G):
        if not j: ideals.append(1); down.append([]); continue
        par,i=parents[j]; dn=[par]+[mult[i][k] for k in down[par]]; down.append(dn)
        bit=1<<j; I=bit
        for k in dn:
            up[k]|=bit
            if L[k]+1==L[j]:
                cover[k]|=bit; I|=ideals[k]
        ideals.append(I)
    for k,(a,b,f) in enumerate(G):
        for r,(u,v) in refs.items():
            c,d=mv(r,(a,b)); h=F.index(mm(r,F[f]))
            for aa,bb in ((a,b),(c,d)):
                for delta in (-1,0,1):
                    y=ids.get((aa+delta*u,bb+delta*v,h))
                    if y is not None and L[y]>L[k]: near[k]|=1<<y
        assert not cover[k]&~near[k]
    maximalg=Counter(); maxcold=Counter(); localg=Counter(); allbad=Counter()
    ex={}; # Successors of a cover are checked only at anchored levels 0,+1,-1.
    for j,I in enumerate(ideals):
        ell=L[j]; P=0
        for i in bits(I):
            if L[i]+(up[i]&I).bit_count()>ell: P|=1<<i
        M=P; below=0
        while M:
            i=M.bit_length()-1
            g=tuple(a-b for a,b in zip(gaps[j],gaps[i]))
            maximalg[g]+=1; maxcold[ell-L[i]]+=1
            below|=ideals[i]; M&=~ideals[i]
        one=0
        for i in bits(below&~P):
            g=tuple(a-b for a,b in zip(gaps[j],gaps[i]))
            allbad[g]+=1
            if near[i]&P: one|=1<<i
        fail=(below&~P)&~one
        if fail:
            i=next(bits(fail))
            print("anchored detector miss",words[j],words[i],flush=True); return
        for i in bits(one):
            g=tuple(a-b for a,b in zip(gaps[j],gaps[i]))
            if (P|one)&cover[i]:
                localg[g]+=1
        for name,mask in (("positive",P),("zero below positive",one)):
            if not mask: continue
            if name=="positive": continue
            for i in bits(mask):
                g=tuple(a-b for a,b in zip(gaps[j],gaps[i]))
                for dim,gap in enumerate(g):
                    if (name,dim) not in ex or gap>ex[name,dim][0]:
                        ex[name,dim]=(gap,words[j],words[i],g)
    print("tops",len(G),"length bound",N,"seconds",round(time.monotonic()-start,1))
    print("distinct dominant gaps of Bruhat-maximal positives:",sorted(maximalg.items()))
    print("colengths of Bruhat-maximal positives:",sorted(maxcold.items()))
    print("dominant gaps of every zero below a positive:",sorted(allbad.items()))
    print("extreme sources:",ex)
    print("number of anchored-detector failures and covers outside anchored family:",0,0)
test(80)
```
