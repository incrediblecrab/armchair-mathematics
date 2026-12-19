```python
from pathlib import Path
import tempfile, sys
work = Path(tempfile.mkdtemp(prefix="separator_"))
src = r'''
from functools import cache, lru_cache
from itertools import combinations
from math import comb, gcd

W = 160
Z = 1 << W
MASK = Z-1

@cache
def triang(a,b):
    if b-a <= 2:
        return ((),)
    return tuple(tuple(sorted(L+R+tuple(e for e in ((a,c),(c,b)) if e[1]-e[0]>1)))
                 for c in range(a+1,b) for L in triang(a,c) for R in triang(c,b))

def mul(f,g):
    if len(f)>len(g):
        f,g=g,f
    if len(f)==1:
        (k,v),=f.items()
        return {k+l:v*w for l,w in g.items()}
    out={}
    for k,v in f.items():
        for l,w in g.items():
            t=k+l
            out[t]=out.get(t,0)+v*w
    return out

def prod(fs):
    a={0:1}
    for f in sorted(fs,key=len):
        a=mul(a,f)
    return a

@cache
def geom(n):
    rows=[]
    for T in triang(0,n-1):
        steps={e:1<<(8*t) for t,e in enumerate(T)}
        def p(a,b):
            return arc(min(a,b),max(a,b))
        @cache
        def arc(a,b):
            if (a,b)==(0,n-1):
                return {0:Z}
            if b==a+1:
                return {0:1}
            if (a,b) in steps:
                return {steps[a,b]:1}
            c,d=next((c,d) for c,d in T if a<c<b<d or c<a<d<b)
            f=mul(p(a,c),p(b,d))
            for k,v in mul(p(a,d),p(b,c)).items():
                f[k]=f.get(k,0)+v
            return {k-steps[c,d]:v for k,v in f.items()}
        A=tuple(p(0,i) for i in range(1,n-1))
        B=tuple(p(i,n-1) for i in range(1,n-1))
        rows.append((T,A,B))
        arc.cache_clear()
    return rows

@lru_cache(32768)
def digits(p):
    a=[]
    while p:
        a.append(p&MASK)
        p >>= W
    return tuple(a)

@lru_cache(32768)
def primitive(row):
    shift=min(((v&-v).bit_length()-1)//W for v in row if v)
    row=tuple(v>>(W*shift) for v in row)
    g=0
    for v in row:
        for x in digits(v):
            g=gcd(g,x)
            if g==1:
                return row
    return tuple(v//g for v in row)

def unpack(k,d):
    v=[]
    for _ in range(d):
        x=(k+128)%256-128
        v.append(x)
        k=(k-x)//256
    assert k==0
    return tuple(v)

def records(n,r,s,H):
    lo,hi=max(0,H-s),min(r,H)
    out={}
    for T,A,B in geom(n):
        for i,j in combinations(range(n-2),2):
            common=prod([B[i]]*(r-hi)+[B[j]]*(s-H+lo))
            polys=[]
            for h in range(lo,hi+1):
                stub=prod([A[i]]*h+[B[i]]*(hi-h)+[A[j]]*(H-h)+[B[j]]*(h-lo))
                polys.append(mul(common,stub))
            for k in set().union(*polys):
                sig=primitive(tuple(f.get(k,0) for f in polys))
                old=out.get(sig)
                if old is None:
                    out[sig]=[1,(T,i+1,j+1,unpack(k,n-3))]
                else:
                    old[0]+=1
    return out

@lru_cache(65536)
def modes(p):
    a=digits(p)
    m=max(a)
    return a.index(m),len(a)-1-a[::-1].index(m)

def check(L,R,r,s,H,rank):
    weights=[comb(r,h)*comb(s,H-h) for h in range(max(0,H-s),min(r,H)+1)]
    count=mixed=nsig=triples=0
    maxsep=-1
    sepex=None
    least=None
    for l,(lc,lex) in L.items():
        for rev,(rc,rex) in R.items():
            terms=[u*v for u,v in zip(l,reversed(rev))]
            P=sum(x*w for x,w in zip(terms,weights))
            if not P:
                continue
            nsig+=1
            count+=lc*rc
            active=[x for x in terms if x]
            if len(active)>1:
                mixed+=lc*rc
                mm=[modes(x) for x in active]
                sep=max(0,max(a for a,b in mm)-min(b for a,b in mm))
                if sep>maxsep:
                    maxsep=sep
                    sepex=(lex,rex,tuple(digits(x) for x in terms))
            a=digits(P)
            start=next(i for i,x in enumerate(a) if x)
            if not all(a[start:]):
                print("GAP",rank,r,s,H,lex,rex,a,flush=True)
                return False
            for q in range(start+1,len(a)-1):
                u,v,w=a[q-1:q+2]
                triples+=1
                if v*v<u*w:
                    print("NEGATIVE",rank,r,s,H,lex,rex,a,q,flush=True)
                    return False
                if least is None or v*v*least[1]<least[0]*u*w:
                    g=gcd(v*v,u*w)
                    least=(v*v//g,u*w//g)
    print("A,H,r,s",rank,H,r,s,"half signatures",len(L),len(R),
          "full slices,mixed,signature-pairs,interior-triples",count,mixed,nsig,triples,
          "max-mode-gap",maxsep,"least-R",least,flush=True)
    if maxsep>=2:
        print("separated",sepex,flush=True)
    return True
'''
(work/"sep.py").write_text(src)
sys.path.insert(0,str(work))
import sep
print("module:",work/"sep.py",flush=True)
print("half triangulations:",len(sep.geom(6)),len(sep.geom(8)),flush=True)
for n in (6,8):
    mx=max(sum(sum(sep.digits(x)) for x in f.values())
           for T,A,B in sep.geom(n) for f in A+B)
    print("maximum anchored arc at all ones:",n,mx,flush=True)
    assert (2*mx*mx)**16 < sep.Z
for r,s in ((1,1),(1,2),(2,1),(2,2),(2,3),(3,2),(3,3)):
    L=sep.records(6,r,s,1)
    for n in (6,8):
        R=L if n==6 and r==s else sep.records(n,s,r,1)
        if not sep.check(L,R,r,s,1,n+1):
            raise SystemExit
```
