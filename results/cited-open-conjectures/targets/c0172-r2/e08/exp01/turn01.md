```python
import tempfile
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="marked_seams_"))
src = r'''
from functools import lru_cache
from itertools import combinations
from collections import defaultdict, Counter
import random, numpy as np

def tri(*v):
    return tuple(sorted(v))

def incid(F):
    d = defaultdict(list)
    for f in sorted(F):
        for e in combinations(f, 2):
            d[e].append(f)
    return d

def disk(k, n, seed):
    r = random.Random(seed)
    b = r.randint(k, n-2)
    B = list(range(b))
    F = set()
    h = b
    if b < n-2 and r.randrange(2):
        F = {tri(i,(i+1)%b,h) for i in B}
        h += 1
    else:
        p = B[:]
        while len(p)>3:
            j = r.randrange(len(p))
            F.add(tri(p[j-1],p[j],p[(j+1)%len(p)]))
            p.pop(j)
        F.add(tri(*p))
    while h < n-2:
        f = r.choice(sorted(F))
        F.remove(f)
        F.update(tri(u,v,h) for u,v in combinations(f,2))
        h += 1
    for _ in range(r.randrange(4*n+1)):
        d = incid(F)
        choices = []
        for (u,v),fs in d.items():
            if len(fs)==2:
                x,y = [next(i for i in f if i!=u and i!=v) for f in fs]
                if tri(x,y) not in d:
                    choices.append((u,v,x,y,fs))
        if not choices: break
        u,v,x,y,fs = r.choice(choices)
        F.difference_update(fs)
        F.update((tri(x,y,u),tri(x,y,v)))
    j = r.randrange(k-1,b)
    u,v = B[j],B[(j+1)%b]
    # Two subdivisions of a boundary edge, joined to its incident face apex.
    for z in (n-2,n-1):
        (f,) = incid(F)[tri(u,v)]
        x = next(i for i in f if i!=u and i!=v)
        F.remove(f)
        F.update((tri(u,x,z),tri(v,x,z)))
        B.insert(B.index(u)+1,z)
        u = z
    F = tuple(sorted(F))
    d = incid(F)
    assert B[:k]==list(range(k))
    assert {e for e,fs in d.items() if len(fs)==1}=={tri(B[i-1],B[i]) for i in range(len(B))}
    assert all(len(fs) in (1,2) for fs in d.values()) and n-len(d)+len(F)==1
    assert len({x for f in F for x in f})==n
    return n,tuple(B),F

@lru_cache(None)
def words(k):
    if k==1: return ((0,),)
    return tuple(w+(i,) for w in words(k-1) for i in range(min(3,max(w)+1)+1))

@lru_cache(None)
def basis(k):
    W=words(k)
    P=[[0]*4 for _ in range(k)]
    for j,w in enumerate(W):
        for i,c in enumerate(w): P[i][c] |= 1<<j
    return (1<<len(W))-1,P

@lru_cache(None)
def lookup(k, sm, t):
    full,P=basis(k)
    tests=[]
    for S in combinations(range(4),t-1):
        a=0
        for i in range(k):
            if sm>>i&1:
                for c in range(4):
                    if c not in S: a |= P[i][c]
        tests.append((sum(1<<c for c in S),a))
    out=[]
    for used in range(16):
        z=full
        for S,a in tests:
            if used & ~S == 0: z &= a
        out.append(z)
    return tuple(out)

@lru_cache(None)
def usedcolors(q):
    if not q: return np.array(0,dtype=np.uint8)
    return usedcolors(q-1)[...,None] | np.array([1,2,4,8],dtype=np.uint8)

def solve_factors(k, factors):
    ans=basis(k)[0]
    A=[]
    for q,a in factors:
        if q: A.append((q,a))
        else: ans &= a
    while A and ans:
        vs={v for q,a in A for v in q}
        def cost(v):
            return len({w for q,a in A if v in q for w in q}),v
        x=min(vs,key=cost)
        bucket=[(q,a) for q,a in A if x in q]
        A=[(q,a) for q,a in A if x not in q]
        s=sorted({w for q,a in bucket for w in q})
        val=None
        for q,a in bucket:
            b=a.reshape(tuple(4 if w in q else 1 for w in s))
            val=b if val is None else val & b
        val=np.bitwise_or.reduce(val,axis=s.index(x))
        s.remove(x)
        if s: A.append((tuple(s),val))
        else: ans &= int(val)
    return ans

def shore(k, D):
    n,B,F=D
    E=incid(F)
    N=[tuple(sorted(w for e in E if v in e for w in e if w!=v)) for v in range(n)]
    assert N[n-2] and len(N[n-2])==len(N[n-1])==3 and n-1 in N[n-2]
    allv=(1<<n)-1
    fs=[sum(1<<v for v in f) for f in F]
    configs={}
    for u in range(1<<(n-k)):
        m=sum(1<<i for i,f in enumerate(fs) if not (f & (u<<k)))
        if m not in configs:
            t=0
            for i,f in enumerate(fs):
                if m>>i&1: t |= f
            configs[m]=t
    cache={}
    def factor(t,scope):
        key=(t,scope)
        if key not in cache:
            sm=sum(1<<v for v in scope if v<k)
            q=tuple(v for v in scope if v>=k)
            L=lookup(k,sm,t)
            a=np.take(np.array(L,dtype=object),usedcolors(len(q))) if q else L[0]
            cache[key]=q,a
        return cache[key]
    rows={}
    for m,touch in configs.items():
        edges={e for i,f in enumerate(F) if m>>i&1 for e in combinations(f,2)}
        large=[]
        for v in range(k,n):
            if touch>>v&1: continue
            if len(N[v])<=3:
                edges.update(combinations(N[v],2))
            else:
                large.append(factor(3,N[v]))
        w=solve_factors(k,large+[factor(2,e) for e in sorted(edges)])
        rows.setdefault((w,touch & ((1<<k)-1)),m)
    # A smaller language with at least as much coverage dominates for this search.
    keep=[]
    for (w,t),m in sorted(rows.items(),key=lambda z:(z[0][0].bit_count(),-z[0][1].bit_count())):
        if not any((a&w)==a and (b&t)==t for a,b,_ in keep):
            keep.append((w,t,m))
    chords=tuple(e for e in E if e[1]<k and e[1]>e[0]+1)
    return dict(D=D,C=chords,R=keep,saturated=len(configs),distinct=len(rows))

@lru_cache(None)
def reversal(k):
    W=words(k)
    ix={w:i for i,w in enumerate(W)}
    def canon(w):
        p={}
        return tuple(p.setdefault(c,len(p)) for c in w)
    return [1<<ix[canon(w[::-1])] for w in W]

def revbits(a,perm):
    b=0
    while a:
        v=a & -a
        b |= perm[v.bit_length()-1]
        a-=v
    return b

def pairtest(k, shores):
    full=(1<<k)-1
    def oriented(S,rev):
        if not rev: return set(S['C']),S['R']
        C={(k-1-j,k-1-i) for i,j in S['C']}
        rp=reversal(k)
        tp=[1<<(k-1-i) for i in range(k)]
        return C,[(revbits(w,rp),revbits(t,tp),m) for w,t,m in S['R']]
    both=[[oriented(S,rev) for rev in (0,1)] for S in shores]
    hist=Counter()
    best=None
    cores=0
    for i,A in enumerate(shores):
        for j in range(i,len(shores)):
            B=shores[j]
            if A['D'][0]+B['D'][0]-k<=14: continue
            for rev,(C,R) in enumerate(both[j]):
                if C.intersection(A['C']): continue
                cores+=1
                for a,t,ma in A['R']:
                    for b,u,mb in R:
                        if t|u != full: continue
                        x=a&b
                        h=x.bit_count()
                        hist[h]+=1
                        if best is None or h<best[0]:
                            best=(h,i,j,rev,ma,mb,a.bit_count(),b.bit_count(),
                                  None if not x else words(k)[(x & -x).bit_length()-1])
    return cores,hist,best
'''
(work/"seams.py").write_text(src)
exec(compile(src,"seams.py","exec"))
import pickle, time
print("workspace",work,flush=True)
for k in (6,7,8):
    start=time.monotonic()
    shores=[]
    for j in range(30):
        n=10+j%5
        D=disk(k,n,107000*k+j)
        shores.append(shore(k,D))
    cores,hist,best=pairtest(k,shores)
    (work/f"pilot{k}.pkl").write_bytes(pickle.dumps(shores))
    print("k",k,"shores",len(shores),"saturated/distinct/frontier",
          [sum(s[key] if key!="R" else len(s[key]) for s in shores)
           for key in ("saturated","distinct","R")],
          "eligible_core_orientations",cores,"frontier_pairs",hist.total(),
          "smallest_intersections",sorted(hist.items())[:8],"best",best,
          "seconds",round(time.monotonic()-start,2),flush=True)
    if hist[0]: break
```
