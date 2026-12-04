```python
from itertools import combinations as cb, combinations_with_replacement as cr, permutations as pm, product
from functools import lru_cache
from collections import Counter, defaultdict
from time import monotonic

def mask(it): return sum(1 << i for i in it)
def bits(m):
    while m:
        v=m&-m
        yield v.bit_length()-1
        m-=v

P=[list(cb(range(n),2)) for n in range(13)]
path={mask(P[6].index(tuple(sorted(e))) for e in zip(p,p[1:]))
      for p in pm(range(6)) if p[0]<p[-1]}
def project(m,S): return mask(i for i,s in enumerate(S) if m>>s&1)
def pattern(g,S): return mask(i for i,(u,v) in enumerate(cb(S,2)) if g[u]>>v&1)
def build(a,b,w):
    g=[0]*12
    for i,j in (list(product(range(3),range(3,6)))+[(i,i+6) for i in range(6)]+
                [(h+i,h+j) for h,k in ((0,a),(3,b)) for t,(i,j) in enumerate(P[3]) if k>>t&1]+
                [(6+i,6+j) for t,(i,j) in enumerate(P[6]) if w>>t&1]):
        g[i]|=1<<j; g[j]|=1<<i
    return g
@lru_cache(None)
def coord(n,j):
    k=1<<j
    return (((1<<(1<<n))-1)//((1<<k)+1))<<k
@lru_cache(maxsize=24000)
def cube(n,S,v):
    t=(1<<(1<<n))-1
    for j,s in enumerate(S):
        f=coord(n,s)
        t &= f if v>>j&1 else ~f
    return t

tab=defaultdict(set); pairtab=defaultdict(lambda:defaultdict(set))
for m in path:
    tab[project(m,[P[6].index(e) for e in P[5]])].add(project(m,[P[6].index((i,5)) for i in range(5)]))
    if m>>P[6].index((4,5))&1:
        s=project(m,[P[6].index(e) for e in P[4]])
        h,k=[project(m,[P[6].index((i,v)) for i in range(4)]) for v in (4,5)]
        pairtab[s][h].add(k)

def seeds(a,b):
    g=build(a,b,0)
    ok=(1<<32768)-1
    for S in cb(range(12),6):
        E=tuple(cb(S,2))
        ix=tuple(t for t,(i,j) in enumerate(E) if i>=6)
        slots=tuple(P[6].index((E[t][0]-6,E[t][1]-6)) for t in ix)
        omit=~mask(ix)
        fixed=pattern(g,S)
        for h in {project(m,ix) for m in path if m&omit==fixed}:
            ok &= ~cube(15,slots,h)
    aut=[]
    for p0,p1 in product(pm(range(3)),repeat=2):
        p=p0+tuple(v+3 for v in p1)
        for f in (p,tuple((v+3)%6 for v in p)):
            if all((g[i]>>j&1)==(g[f[i]]>>f[j]&1) for i,j in P[6]):
                aut.append([P[6].index(tuple(sorted((f[i],f[j])))) for i,j in P[6]])
    while ok:
        w=(ok&-ok).bit_length()-1
        orb={mask(f[i] for i in bits(w)) for f in aut}
        for v in orb: ok &= ~(1<<v)
        yield w

def masks(g,w):
    n=len(g); ok=((1<<(1<<n))-1)&~cube(n,tuple(range(6)),0)
    for S in cb(range(n),5):
        for h in tab.get(pattern(g,S),()):
            ok &= ~cube(n,S,h)
    M=[]
    for m in bits(ok):
        q=m&63
        if q.bit_count()==1:
            i=q.bit_length()-1
            v=mask(t for t,(j,k) in enumerate(P[6]) if
                   (m>>(6+j)&1 if k==i else m>>(6+k)&1 if j==i else w>>t&1))
            if (v.bit_count(),-v)>(w.bit_count(),-w): continue
        M.append(m)
    return M

def join(g,S):
    s=mask(S); r=1<<S[0]
    while True:
        t=r
        for i in bits(r): t|=s&~g[i]
        if t==r: return t!=s
        r=t
def small(g,seen,full):
    for k in (3,4,5):
        for S in cb(range(len(g)),k):
            z=0
            for i in S: z |= seen[i]
            if z==full and (k==3 or join(g,S)): return k
    return 0
def typeadj(g,M,seen,full):
    n=len(g); hi=full>>n
    ok=[hi]*len(M)
    masks=[s>>n for s in seen]
    for S in cb(range(n),4):
        forb=pairtab.get(pattern(g,S))
        if not forb: continue
        groups=[hi]
        for s in S:
            f=masks[s]
            groups=[x&~f for x in groups]+[x&f for x in groups]
        for h,hs in forb.items():
            group=groups[h]
            if not group: continue
            bad=0
            for j in hs: bad|=groups[j]
            if bad:
                keep=~bad
                for j in bits(group): ok[j]&=keep
    return seen+[m|((s|1<<j)<<n) for j,(m,s) in enumerate(zip(M,ok))]

def game(g,adj,full,lim):
    n=len(g)
    C=[c for c in cr(range(n),3) if sum(i>=6 for i in c)<=lim]
    ids={c:i for i,c in enumerate(C)}
    # Non-legal cop destinations impose no reply requirement.
    cop=[list(bits(s|1<<i)) for i,s in enumerate(g)]
    moves=[{ids[d] for p in product(*(cop[i] for i in c)) if (d:=tuple(sorted(p))) in ids} for c in C]
    T=[full&~(adj[i]|adj[j]|adj[k]) for i,j,k in C]
    A=ids[(0,1,2)]; B=ids[(3,4,5)]
    for depth in range(1000):
        if not all(T): return False,depth,T[A].bit_count(),T[B].bit_count()
        H={}
        for t in set(T):
            z=0
            for i in bits(t):
                z|=adj[i]
                if z==full: break
            H[t]=z
        U=[]
        for t,ds in zip(T,moves):
            u=t
            for d in ds:
                u &= H[T[d]]
                if not u: break
            U.append(u)
        if U==T: return True,depth,T[A].bit_count(),T[B].bit_count()
        T=U
    raise RuntimeError("no convergence")

tot=Counter(); survivors=[]; start=monotonic()
for a,b in cr((0,1,3,7),2):
    hist=Counter(); left=[]
    for w in seeds(a,b):
        g=build(a,b,w)
        M=masks(g,w); n=len(g); full=(1<<(n+len(M)))-1
        seen=[s|1<<i|mask(n+j for j,m in enumerate(M) if m>>i&1) for i,s in enumerate(g)]
        k=small(g,seen,full)
        if k:
            hist[f"guaranteed{k}"]+=1
            continue
        adj=typeadj(g,M,seen,full)
        for lim in (0,1,3):
            live,d,ra,rb=game(g,adj,full,lim)
            if not live:
                hist[f"empty-limit{lim}-T{d}"]+=1
                break
        else:
            hist["survive"]+=1
            left.append((w,len(M),ra,rb))
            survivors.append((a,b,w))
    tot.update(hist)
    print("shape",a,b,dict(hist),"survivors (edge mask,allowed types,A starts,B starts)",left,flush=True)
print("totals",dict(tot),"seconds",round(monotonic()-start,2))
```
