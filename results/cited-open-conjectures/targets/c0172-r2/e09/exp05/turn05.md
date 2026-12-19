```python
from pathlib import Path
src = r'''
from itertools import product, combinations
from functools import lru_cache
from collections import defaultdict, Counter
from time import monotonic
from pysat.solvers import Solver

def ed(u,v): return (u,v) if u<v else (v,u)
def sides(f): return [ed(v,f[(i+1)%len(f)]) for i,v in enumerate(f)]
def split(w,e):
    i,=[i for i,x in enumerate(sides(w)) if x==e]
    return w[i+1:]+w[:i+1]

def shores(K,depth):
    # The disk junction splits along 0-1-2 after the central three edges
    # are removed. A shore is the pentagon 01234, entered across 23.
    F=[]; t=0
    for z,k in enumerate(K):
        for l in range(k): F.append((z,5+(t+l)%5,5+(t+l+1)%5))
        t+=k; F.append((z,(z+1)%5,5+t%5))
    F.extend((10,5+i,5+(i+1)%5) for i in range(5))
    inc=defaultdict(list)
    for j,f in enumerate(F):
        for e in sides(f): inc[e].append(j)
    assert {e for e,l in inc.items() if len(l)==1}==set(sides(tuple(range(5))))
    def rec(j,D,js,w):
        faces=[f for i,f in enumerate(F) if i not in js]
        cnt=Counter(e for f in faces+[w] for e in sides(f))
        assert set(cnt)==set(inc)-set(D) and set(cnt.values())=={2}
        ns=[[] for _ in range(11)]
        for a,b in cnt: ns[a].append(b); ns[b].append(a)
        assert 11-len(cnt)+len(faces)+1==2 and all(ns)
        assert (0,2) not in cnt and (0,1) in cnt and (1,2) in cnt
        yield D,ns,faces
        if len(D)<depth:
            for e in sides(F[j]):
                for k in inc[e]:
                    if k not in js:
                        a=split(w,e); b=split(F[k],e)
                        if b[0]!=a[-1]: b=b[::-1]
                        assert (a[-1],a[0])==(b[0],b[-1])
                        yield from rec(k,D+(e,),js|{k},a+b[1:-1])
    e=(2,3); j,=inc[e]
    a=split(tuple(range(5)),e); b=split(F[j],e)
    if a[-1]!=b[0]: b=b[::-1]
    yield from rec(j,(e,),{j},a+b[1:-1])

@lru_cache(None)
def variables(m):
    full=(1<<(1<<m))-1
    H=[(full//((1<<(1<<i))+1))<<(1<<i) for i in range(m)]
    return full,H

# For endpoints of shore degree 2 that are untouched, require their
# unique private neighbor to have the specified shade. Two shores fit
# if they have the same seam word and can use different private shades.
# With <=2 seam colors, exchange the two unused shades on one shore.
contracts=[((0,0,1),2),((0,1,1),2),((0,1,0),2),((0,0,0),2),
           ((0,1,2),0),((0,1,2),2),((0,1,2),3)]
def fits(x,y):
    if x&y&15: return True
    a=x>>4; b=y>>4
    return bool(a and b and (a|b).bit_count()>=2)

def classify(ns,fs):
    n=len(ns); m=len(fs); full,H=variables(m)
    U=[full]*n
    for t,f in zip(H,fs):
        for v in f: U[v]&=~t
    x=lambda v,c: 1+4*v+c
    q=[4*n+1+v for v in range(n)]
    r=[5*n+1+j for j in range(m)]
    p=[5*n+m+1+c for c in range(4)]
    private=[(v,next(w for w in ns[v] if w!=1)) for v in (0,2) if len(ns[v])==2]
    with Solver(name='g4') as S:
        add=S.add_clause
        for v,N in enumerate(ns):
            add([x(v,c) for c in range(4)])
            for a,b in combinations(range(4),2): add([-x(v,a),-x(v,b)])
            for P in combinations(range(4),min(3,len(N))-1):
                add([-q[v]]+[x(w,c) for w in N for c in range(4) if c not in P])
        for h,f in zip(r,fs):
            for u,v in combinations(f,2):
                for c in range(4): add([-h,-x(v,c),-x(u,c)])
        for c in range(4):
            for v,w in private: add([-p[c],-q[v],x(w,c)])
        activation=dict(zip(q+r,U+H))
        classes={0:full}; cache={}
        for i,(word,c) in enumerate(contracts):
            ck=(word,c if private else -1)
            if ck in cache: good=cache[ck]
            else:
                fixed=[x(v,d) for v,d in enumerate(word)]+[p[c]]
                def accepted():
                    model=set(S.get_model())
                    w=tuple(next(d for d in range(4) if x(v,d) in model) for v in range(n))
                    assert w[:3]==word
                    bad={v for v,N in enumerate(ns) if len({w[z] for z in N})<min(3,len(N))}
                    bad.update(v for v,z in private if w[z]!=c)
                    allowed=full
                    for v in bad: allowed&=~U[v]
                    for j,f in enumerate(fs):
                        if len({w[v] for v in f})<3: allowed&=~H[j]
                    return allowed
                if S.solve(assumptions=fixed+q+r):
                    good=accepted(); assert good==full
                else:
                    good=0; left=full
                    while left:
                        bit=left&-left; mark=bit.bit_length()-1
                        ass=[z for z in q if activation[z]&bit]+[z for j,z in enumerate(r) if mark>>j&1]
                        if S.solve(assumptions=fixed+ass):
                            covered=accepted(); good|=covered
                        else:
                            covered=full
                            for z in S.get_core():
                                if z in activation: covered&=activation[z]
                                else: assert z in fixed
                            assert not good&covered
                        assert bit&covered
                        left&=~covered
                cache[ck]=good
            new={}
            for a,h in classes.items():
                if h&good: new[a|(1<<i)]=h&good
                if h&~good: new[a]=h&~good
            classes=new
        return classes

def scan(depth=6,limit=235):
    start=monotonic(); last=start
    shapes=sorted((K for K in product(range(5),repeat=5) if sum(K)==5),
                  key=lambda K:(K!=(1,1,1,1,1),K))
    hist=Counter(); ex={}; cuts=0; done=0; hardtypes=Counter(); sizes=Counter()
    for K in shapes:
        for D,ns,fs in shores(K,depth):
            cs=classify(ns,fs); cuts+=1
            assert sum(h.bit_count() for h in cs.values())==1<<len(fs)
            sizes[len(D)]+=1
            for a,h in cs.items():
                hist[a]+=h.bit_count()
                if a not in ex:
                    mask=(h&-h).bit_length()-1
                    ex[a]=(K,D,[f for j,f in enumerate(fs) if mask>>j&1])
            hardtypes[tuple(sorted(cs))]+=1
        done+=1
        if monotonic()-last>55:
            print("progress",done,"shapes",cuts,"shores",len(hist),"languages",flush=True)
            last=monotonic()
        if monotonic()-start>limit: break
    N=sum(hist.values()); matched=sum(na*nb for a,na in hist.items() for b,nb in hist.items() if fits(a,b))
    cutpass=sum(na*nb for A,na in hardtypes.items() for B,nb in hardtypes.items()
                if all(fits(a,b) for a in A for b in B))
    small=[a for a in hist if not any(b!=a and a&b==b for b in hist)]
    print("depth",depth,"scanned shapes",done,"of",len(shapes),"last",K,
          "local cuts by depth",sorted(sizes.items()),"marked shores",N,
          "distinct contract languages",len(hist),"minimal",sorted(small),flush=True)
    print("ordered joint cuts",cuts**2,"all markings certified on",cutpass,
          "ordered joint cut-markings",N*N,"certified",matched,"unresolved",N*N-matched,flush=True)
    print("minimal-language examples (shape, deleted edges, guard triangles)",
          [(a,hist[a],ex[a]) for a in sorted(small)][:8],
          "seconds",round(monotonic()-start,1),flush=True)
    return hist,ex
'''
Path("coordinated_shores5.py").write_text(src)
exec(src)
hist,ex=scan()
```
