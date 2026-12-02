```python
from pathlib import Path
import tempfile, sys
work = Path(tempfile.mkdtemp(prefix="tensor_chow_", dir=".")).resolve()
print("WORK", work, flush=True)
src = r'''
from collections import Counter, defaultdict
from functools import cache, lru_cache
from itertools import combinations, combinations_with_replacement, permutations
from math import comb
import sympy as sp

def tensor(a,b):
    return (b if a&1 else 0) ^ ((b<<2) if a&2 else 0)

pairs = [(a,b) for a in (1,2,3) for b in (1,2,3)]
planes = [({tensor(a,j) for j in range(4)}, {tensor(j,b) for j in range(4)}) for a,b in pairs]
sums = [{v^w for v in A for w in B} for A,B in planes]

@cache
def points(mask):
    return tuple(i for i in range(32) if mask>>i&1)

@cache
def norm(mask):
    pts = points(mask)
    return min(sum(1<<(p^a) for p in pts) for a in pts)

shapes = []
for (A,B),S in zip(planes,sums):
    for shift in (0,next(i for i in range(16) if i not in S)):
        shapes.append(norm(sum(1<<p for p in A)+sum(1<<(16^shift^p) for p in B)))

@cache
def actions():
    group=set()
    for p in permutations((1,2,3)):
        for q in permutations((1,2,3)):
            for tr in (0,1):
                dest=[]
                for a,b in pairs:
                    c,d=p[a-1],q[b-1]
                    dest.append(pairs.index((d,c) if tr else (c,d)))
                for shift in range(16):
                    group.add(tuple(2*dest[i]+(e^(shift not in sums[dest[i]]))
                                    for i in range(9) for e in range(2)))
    return sorted(group)

def reps(m):
    rem=set(combinations_with_replacement(range(18),m))
    out=[]
    while rem:
        a=min(rem)
        orbit={tuple(sorted(g[x] for x in a)) for g in actions()}
        assert orbit<=rem
        rem-=orbit
        out.append((a,len(orbit)))
    assert sum(n for _,n in out)==comb(m+17,m)
    return out

# k=0,...,4 denotes a full core of dimension k; k=5,...,9
# also includes the transversal bit 16, which is not a core column.
def dim(k):
    return k if k<5 else k-4

@cache
def restrictions(k):
    n=k%5
    vs=tuple(range(1<<n))
    ambient=vs if k<5 else vs+tuple(16^v for v in vs)
    spaces={frozenset((0,))}
    for v in vs[1:]:
        spaces.update([U|frozenset(u^v for u in U) for U in spaces if v not in U])
    data=[]
    for U in sorted(spaces,key=lambda u: (len(u),sorted(u))):
        coord={0:0}
        for v in sorted(U):
            if v not in coord:
                bit=len(coord)
                coord.update({v^w:bit^c for w,c in coord.items()})
        d=len(U).bit_length()-1
        lifts=[(d,coord)]
        if k>=5:
            for t in vs:
                if min(t^u for u in U)==t:
                    lifts.append((5+d,dict(coord)|{16^t^u:16^c for u,c in coord.items()}))
        for j,cc in lifts:
            if j==k: continue
            cos={v:min(v^u for u in cc) for v in ambient}
            data.append((j,cc,cos))
    return data

@cache
def cuts(k,shape):
    out=[]
    for j,cc,cos in restrictions(k):
        buckets=defaultdict(list)
        for v in points(shape): buckets[cos[v]].append(v)
        types=Counter(norm(sum(1<<cc[v^l[0]] for v in l)) for l in buckets.values())
        out.append(tuple(sorted(types.items())))
    return tuple(out)

BITS=96
X=1<<BITS

@lru_cache(maxsize=90000)
def collect(k,chosen,opts):
    if not opts:
        f=values(k,chosen)[0]
        return f,f
    tail=opts[:-1]
    a,b=collect(k,chosen,tail)
    b <<= BITS
    for s,c in opts[-1]:
        p,q=collect(k,tuple(sorted(chosen+(s,))),tail)
        a+=c*p
        b+=c*q
    return a,b

@cache
def values(k,ps):
    r=dim(k)+len(ps)
    if k>=5 and not any(s>>16 for s in ps): return 0,0
    if r==0: return 1,1
    # f=(-1)^rank F*(0,flat)(X). p,w sum f and X^gap*f over proper subflats.
    p=w=0
    for l in range(len(ps)):
        a=sum(c*values(k,sub)[0] for sub,c in Counter(combinations(ps,l)).items())
        p+=a
        w+=a<<(BITS*(len(ps)-l))
    rs=restrictions(k)
    pats=Counter((j,tuple(sorted(opts))) for (j,_,_),*opts in zip(rs,*(cuts(k,s) for s in ps)))
    for (j,opts),mult in pats.items():
        a,b=collect(j,(),opts)
        p+=mult*a
        w+=(mult*b)<<(BITS*(dim(k)-dim(j)))
    f,rem=divmod(p-X*w,X-1)
    assert rem==0
    return f, (-1)**r*(w+f)

z=sp.Symbol("t")
def test(labels):
    r=5+len(labels)
    assert 2**r*(15+8*len(labels))**r<X
    packed=values(9,tuple(sorted(shapes[i] for i in labels)))[1]
    h=[]
    for _ in range(r):
        packed,c=divmod(packed,X)
        h.append(c)
    assert packed==0 and h==h[::-1] and h[0]>0
    g=[]
    for i in range((r-1)//2+1):
        g.append(h[i]-sum(c*comb(r-1-2*j,i-j) for j,c in enumerate(g)))
    assert all(c>=0 for c in g)
    P=sp.Poly.from_list(g[::-1],z,domain=sp.QQ)
    Q=P.sqf_part()
    st=Q.sturm()
    def variations(s):
        s=[int(sp.sign(a)) for a in s if a]
        return sum(a!=b for a,b in zip(s,s[1:]))
    v=variations([p.LC()*(-1)**p.degree() for p in st])
    u=variations([p.TC() for p in st])
    return tuple(g),(int(Q.degree()),v,u)
'''
(work/"engine.py").write_text(src)
sys.path.insert(0,str(work))
import engine as e
from time import monotonic
from collections import Counter
start=monotonic()
cases=e.reps(4)
print("rank 9 orbit count",len(cases),"labeled sorted multisets",sum(n for _,n in cases),flush=True)
rows=[]
for i,(labels,mult) in enumerate(cases):
    g,st=e.test(labels)
    rows.append((labels,mult,g,st))
    if i<2 or i%10==0 or st[1]-st[2]!=st[0]:
        print("case",i,labels,"orbit",mult,"gamma",g,"Sturm",st,"seconds",round(monotonic()-start,1),flush=True)
    if st[1]-st[2]!=st[0] or monotonic()-start>245: break
(work/"rank9.txt").write_text(repr(rows))
print("completed",len(rows),"distinct gamma",len({row[2] for row in rows}),
      "Sturm histogram",Counter(row[3] for row in rows),"cache",e.values.cache_info(),flush=True)
```
