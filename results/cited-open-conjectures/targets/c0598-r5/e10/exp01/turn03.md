```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache, reduce
from operator import or_
from collections import Counter, defaultdict
from time import monotonic

start = monotonic()
A, B = (0,1), (2,3,4)
shore = ((0,1),(2,3),(2,4),(3,4))
pairs = tuple(combinations(range(5),2))
p4 = tuple(combinations(range(4),2))
group = tuple(a+b for a in permutations(A) for b in permutations(B))

def bits(x):
    while x:
        b=x & -x
        yield b.bit_length()-1
        x^=b

def Hseed(s,p):
    H=[0]*10
    for i,j in [*product(A,B), *((i,i+5) for i in range(5)),
                *(shore[k] for k in bits(s)), *((i+5,j+5) for k in bits(p) for i,j in [pairs[k]])]:
        H[i]|=1<<j
        H[j]|=1<<i
    return tuple(H)

def add(H,m):
    return tuple(x|(((m>>i)&1)<<len(H)) for i,x in enumerate(H))+(m,)

def no6(H):
    def ok(i,free,L):
        return L==1 or all(ok(j,free&~H[i]&~(1<<i),L-1) for j in bits(free&H[i]))
    return all(ok(i,((1<<len(H))-1)^(1<<i),6) for i in range(len(H)))

def transform(g,ee):
    d=[ee.index(tuple(sorted((g[i],g[j])))) for i,j in ee]
    return [sum(1<<d[k] for k in bits(m)) for m in range(1<<len(ee))]

def seeds():
    ts=[(transform(g,shore),transform(g,pairs)) for g in group]
    for s,p in product(range(16),range(1024)):
        orbit={(u[s],v[p]) for u,v in ts}
        if (s,p)==min(orbit):
            H=Hseed(s,p)
            if no6(H):
                yield s,p,len(orbit),H

single=defaultdict(set)
double=defaultdict(lambda:defaultdict(set))
for path in permutations(range(6)):
    if path[0]>path[-1]: continue
    E={tuple(sorted(ij)) for ij in zip(path,path[1:])}
    e=sum(1<<i for i,ij in enumerate(pairs) if ij in E)
    single[e].add(sum(1<<i for i in range(5) if (i,5) in E))
    if (4,5) in E:
        e=sum(1<<i for i,ij in enumerate(p4) if ij in E)
        a,b=(sum(1<<i for i in range(4) if (i,j) in E) for j in (4,5))
        double[e][a].add(b)
assert sum(map(len,single.values()))==360
assert sum(len(b) for d in double.values() for b in d.values())==120

@lru_cache(None)
def cols(n):
    full=(1<<(1<<n))-1
    return tuple((full//((1<<(1<<i))+1))<<(1<<i) for i in range(n))

@lru_cache(maxsize=6000)
def ranges(n,S):
    v=[(1<<(1<<n))-1]
    for i in S:
        c=cols(n)[i]
        v=[x&~c for x in v]+[x&c for x in v]
    return v

def edgecode(H,S,ee):
    return sum(1<<k for k,(i,j) in enumerate(ee) if H[S[i]]&(1<<S[j]))

def types(H,prior=None):
    n=len(H)
    if prior is None:
        t=reduce(or_,cols(n)[:5])
        subsets=combinations(range(n),5)
    else:
        t=prior|(prior<<(1<<(n-1)))
        subsets=(S+(n-1,) for S in combinations(range(n-1),4))
    for S in subsets:
        bad=single.get(edgecode(H,S,pairs))
        if bad:
            v=ranges(n,S)
            for x in bad: t&=~v[x]
    return t

def pairadj(H,t):
    n=len(H)
    adj=[t]*(1<<n)
    for S in combinations(range(n),4):
        d=double.get(edgecode(H,S,p4))
        if d:
            v=ranges(n,S)
            for a,bs in d.items():
                ban=reduce(or_,(v[b] for b in bs))
                for m in bits(t&v[a]):
                    adj[m]&=~ban
    return adj

@lru_cache(None)
def triples(n):
    cc=list(combinations_with_replacement(range(n),3))
    return cc,{C:i for i,C in enumerate(cc)}

def game(H,t,check=False):
    n=len(H)
    N=[(x|(1<<i))|((t&cols(n)[i])<<n) for i,x in enumerate(H)]
    adj=pairadj(H,t)
    if check:
        ms=list(bits(t))
        for m in ms[::max(1,len(ms)//10)]:
            assert adj[m]==(types(add(H,m),t)>>(1<<n))
            assert adj[m]&(1<<m)
    N.extend(m|(adj[m]<<n) if (t>>m)&1 else 0 for m in range(1<<n))
    cc,ix=triples(n)
    allv=((1<<n)-1)|(t<<n)
    T=[allv&~(N[i]|N[j]|N[k]) for i,j,k in cc]
    cl=[tuple(bits(x|(1<<i))) for i,x in enumerate(H)]
    dst=[tuple({ix[tuple(sorted(d))] for d in product(cl[i],cl[j],cl[k])}) for i,j,k in cc]
    sizes=[sum(map(int.bit_count,T))]
    def dil(x):
        y=0
        for j in bits(x):
            y|=N[j]
            if y==allv: break
        return y
    while sizes[-1]:
        cache={x:dil(x) for x in set(T)}
        D=[cache[x] for x in T]
        out=[]
        for x,ds in zip(T,dst):
            for j in ds:
                x&=D[j]
                if not x: break
            out.append(x)
        T=out
        sizes.append(sum(map(int.bit_count,T)))
        if sizes[-1]==sizes[-2]: break
    return T,sizes

def biclique(H,S):
    for i in S:
        if all(j==i or H[i]&(1<<j) for j in S): return True
    for j in S[1:]:
        if all(H[i]&(1<<k) for i in (S[0],j) for k in S if k not in (S[0],j)): return True
    return False

def hardest4(H,t):
    n=len(H)
    named=(1<<n)-1
    cl=[x|(1<<i) for i,x in enumerate(H)]
    best=None
    for S in combinations(range(n),4):
        if reduce(or_,(cl[i] for i in S))!=named or not biclique(H,S): continue
        opts=t&~reduce(or_,(cols(n)[i] for i in S))
        key=(opts.bit_count(),S,opts)
        if best is None or key<best: best=key
    return best

ss=list(seeds())
assert (len(ss),sum(row[2] for row in ss))==(135,526)
print("seeds verified: 135 representatives / 526 labeled",flush=True)
rows=[]
summary=defaultdict(Counter)
small=[]
for s,p,w,H in ss:
    if monotonic()-start>215: break
    t=types(H)
    T,h=game(H,t,not rows)
    cc,ix=triples(10)
    r=T[ix[B]]
    b=hardest4(H,t)
    rows.append((s,p,H,t,T,h,b))
    d=summary[s]
    d["seeds"]+=1
    d["B"]+=bool(r)
    d["every"]+=all(T)
    d["named"]+=(r&1023).bit_count()
    d["fresh"]+=(r>>10).bit_count()
    d["forced4"]+=bool(b is not None and b[0]==0)
    if all(T) and (b is None or b[0]):
        choices=[(x.bit_count(),C,x) for x,C in zip(T,cc)]
        count,C,rr=min(choices)
        small.append((s,p,count,C,rr.bit_count(),None if b is None else b[:2]))
print("shore : seeds, surviving B openings, all openings surviving, B-named, B-fresh, forced dominating four")
for s,d in sorted(summary.items()):
    print(s,*(d[k] for k in ("seeds","B","every","named","fresh","forced4")))
print("fixed-point iterations:",sorted(Counter(len(h)-1 for *_,h,b in rows).items()))
print("isolated seed cutoffs:",len(ss)-len(rows),"seconds:",round(monotonic()-start,2))
print("survive both tests:",len(small),"first ten (s,p,min opening size,C,size,min four-witness count and set):",small[:10],flush=True)

# Name the opening robber before branching on replies. A required state lost
# in this new overestimate cannot be winning in any extension with that start.
stat=Counter()
by=defaultdict(Counter)
examples=[]
for s,p,H,t,T,h,b in rows:
    if monotonic()-start>260: break
    if not all(T) or (b is not None and b[0]==0): continue
    rset=T[triples(10)[1][B]]
    for opt in bits(rset):
        if monotonic()-start>260: break
        if opt<10:
            J,u,r=H,t,opt
            F=T
        else:
            J=add(H,opt-10)
            u=types(J,t)
            r=10
            f=hardest4(J,u)
            if f is not None and f[0]==0:
                stat["forced4"]+=1
                continue
            F,_=game(J,u)
        stat["tested_in_game"]+=1
        n=len(J)
        cc,ix=triples(n)
        if not (F[ix[B]]&(1<<r)) or not all(F):
            stat["closed_fp"]+=1
            continue
        cl=J[r]|(1<<r)|((u&cols(n)[r])<<n)
        opts=[F[ix[(0,1,j)]]&cl for j in B]
        assert all(opts)
        key=tuple(x.bit_count() for x in opts)
        stat["live"]+=1
        by[s][min(key)]+=1
        if len(examples)<5: examples.append((s,p,opt,key))
print("named B-start refinement (time cutoff, partial counts):",dict(stat))
print("surviving examples (shore,private,opening option,three winning-overestimate reply counts):",examples)
print("least pair-switch branching, by shore:",{s:dict(v) for s,v in by.items()})
print("elapsed:",round(monotonic()-start,2),flush=True)
```
