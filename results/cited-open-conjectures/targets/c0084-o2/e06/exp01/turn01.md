```python
from pathlib import Path
import tempfile, os, sys, importlib.util, ctypes.util, shutil
work = Path(tempfile.mkdtemp(prefix="lookup-g2-", dir="."))
print("workspace:", work)
print("Presburger backends:", {m:bool(importlib.util.find_spec(m)) for m in ("islpy","z3","ppl","pysmt")}, {m:ctypes.util.find_library(m) for m in ("isl","z3")}, {m:shutil.which(m) for m in ("z3","barvinok","iscc","Normaliz")})
src = r'''
from collections import Counter
from functools import lru_cache

def mv(M,p):
    a,b,c,d=M
    x,y=p
    return a*x+b*y,c*x+d*y

def mm(M,N):
    a,b,c,d=M
    e,f,g,h=N
    return a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h

Id=(1,0,0,1)
S1=(-1,0,3,1)
S2=(1,1,0,-1)
St=(1,0,-3,-1)
F=[Id]
for m in F:
    for s in (S1,S2):
        n=mm(m,s)
        if n not in F: F.append(n)
assert len(F)==12
mul=[[F.index(mm(m,n)) for n in F] for m in F]
E=(0,0,0)
S=((0,1,F.index(St)),(0,0,F.index(S1)),(0,0,F.index(S2)))

def times(u,v):
    a,b,f=u
    x,y=mv(F[f],v[:2])
    return a+x,b+y,mul[f][v[2]]

def prod(seq):
    w=E
    for i in seq: w=times(w,S[int(i)])
    return w

roots=((1,0),(0,1),(1,1),(2,1),(3,1),(3,2))
@lru_cache(None)
def length(w):
    a,b,f=w
    c,d=mv(F[f],(1,1))
    X,Y=7*a+c,7*b+d
    return sum(abs((i*X+j*Y)//7) for i,j in roots)

def audit(N):
    G=[E]
    idx={E:0}
    words=[""]
    levels=[0]
    for j,w in enumerate(G):
        if levels[j]==N: break
        for i,s in enumerate(S):
            y=times(w,s)
            if y not in idx:
                idx[y]=len(G)
                G.append(y)
                words.append(words[j]+str(i))
                levels.append(levels[j]+1)
    assert all(length(w)==l for w,l in zip(G,levels))
    ideals=[]
    up=[0]*len(G)
    for j,(w,word) in enumerate(zip(G,words)):
        bit=1<<j
        ideal=bit
        suffix=[E]
        for c in reversed(word): suffix.append(times(S[int(c)],suffix[-1]))
        pre=E
        lowers=set()
        for k,c in enumerate(word):
            i=idx[times(pre,suffix[-2-k])]
            lowers.add(i)
            up[i]|=bit
            if levels[i]+1==levels[j]: ideal|=ideals[i]
            pre=times(pre,S[int(c)])
        assert len(lowers)==levels[j]
        ideals.append(ideal)
    def bits(m):
        while m:
            b=m&-m
            yield b.bit_length()-1
            m-=b
    W="12120121201212012121"
    X="20120121201212"
    w,x=idx[prod(W)],idx[prod(X)]
    def degree(i,mask):
        return levels[i]+(mask&up[i]).bit_count()
    mask=ideals[w]
    neighbors=[(words[i],levels[i],degree(i,mask)) for i in bits(mask&up[x])]
    actual={G[i] for i in bits(mask&up[x]) if degree(i,mask)>20}
    assert actual=={prod("201201201201212"),prod("212012012012012")}
    assert (levels[w],levels[x],mask.bit_count(),degree(x,mask),len(neighbors))==(20,14,328,20,6)
    print("control:",W,X,mask.bit_count(),degree(x,mask),neighbors,flush=True)
    total=zeros=below=bad=0
    detectors=Counter()
    colength=Counter()
    for j,mask in enumerate(ideals):
        ell=levels[j]
        total+=mask.bit_count()
        pos=closure=0
        for i in bits(mask):
            d=degree(i,mask)
            assert d>=ell
            if d>ell:
                pos|=1<<i
                closure|=ideals[i]
        zeros+=mask.bit_count()-pos.bit_count()
        for i in bits(closure&~pos):
            below+=1
            k=(up[i]&pos).bit_count()
            detectors[k]+=1
            colength[ell-levels[i]]+=1
            if k==0:
                bad+=1
                if bad==1:
                    z=next(h for h in bits(pos) if ideals[h]&(1<<i))
                    print("CANDIDATE",words[j],words[i],words[z],degree(z,mask),[(words[h],degree(h,mask)) for h in bits(mask&up[i])],flush=True)
    print("exhaustive bound, tops, interval pairs, zeros, zeros below positives, failures:",N,len(G),total,zeros,below,bad)
    print("detector multiplicities:",sorted(detectors.items()),"colengths:",sorted(colength.items()))
'''
(work/"g2.py").write_text(src)
sys.path.insert(0,str(work.resolve()))
import g2
g2.audit(36)
```
