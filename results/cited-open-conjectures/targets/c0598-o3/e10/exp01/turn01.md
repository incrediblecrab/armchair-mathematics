```python
import tempfile, pathlib, sys, json, time
from collections import Counter

work = pathlib.Path(tempfile.mkdtemp(prefix="p6-six-"))
print("WORK", work, flush=True)
src = r'''
import itertools as it
import networkx as nx
from functools import lru_cache
from collections import defaultdict, Counter

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def pairs(n):
    return [(i,j) for j in range(n) for i in range(j)]

def ei(i,j):
    if i>j: i,j=j,i
    return j*(j-1)//2+i

def code(A,Q):
    return sum(1<<ei(i,j) for i,j in pairs(len(Q)) if (A[Q[i]]>>Q[j])&1)

def mask(Q):
    return sum(1<<i for i in Q)

def union(xs):
    a=0
    for x in xs: a |= x
    return a

@lru_cache(None)
def columns(n):
    out=[]
    for i in range(n):
        k=1<<i
        x=((1<<k)-1)<<k
        span=2*k
        while span < 1<<n:
            x |= x<<span
            span *= 2
        out.append(x)
    return out

@lru_cache(10000)
def match(n,coords,pattern):
    x=(1<<(1<<n))-1
    cols=columns(n)
    for i,j in enumerate(coords):
        x &= cols[j] if pattern>>i&1 else ~cols[j]
    return x

paths={sum(1<<ei(i,j) for i,j in zip(p,p[1:]))
       for p in it.permutations(range(6)) if p[0]<p[-1]}
assert len(paths)==360

# All induced P6 obstructions on six specified vertices, indexed by
# the fixed edges. Only edges inside the final 6-c vertices are unknown.
forbid=[defaultdict(set) for _ in range(7)]
bad1=defaultdict(set)
bad2=defaultdict(lambda:defaultdict(set))
for e in paths:
    for c in range(7):
        coord=[ei(i,j) for i,j in pairs(6) if i>=c]
        pattern=sum(((e>>j)&1)<<i for i,j in enumerate(coord))
        forbid[c][e & ~mask(coord)].add(pattern)
    bad1[e&1023].add(e>>10)
    if e>>14&1:
        bad2[e&63][(e>>6)&15].add((e>>10)&15)

atlas={i:g for i,g in enumerate(nx.graph_atlas_g())
       if len(g)==6 and nx.is_connected(g)}
assert len(atlas)==111

@lru_cache(None)
def skeleton(i):
    g=atlas[i]
    priv=tuple(sorted(set(g)-set(nx.articulation_points(g))))
    A=[mask(g[v]) for v in range(6)]+[0]*len(priv)
    for j,v in enumerate(priv,6):
        A[j]=1<<v
        A[v] |= 1<<j
    return tuple(A),priv

def pinned(i,w):
    A,priv=skeleton(i)
    A=list(A)
    for b in bits(w):
        x,y=pairs(len(priv))[b]
        A[6+x] |= 1<<(6+y)
        A[6+y] |= 1<<(6+x)
    return tuple(A)

def enumerate_cores():
    records=[]
    stats=Counter()
    for i,g in atlas.items():
        if g.number_of_edges()==15:
            continue
        A,priv=skeleton(i)
        q=len(priv)
        d=q*(q-1)//2
        endpoints={tuple(sorted((p[0],p[-1]))) for p in it.permutations(range(6),4)
                   if p[0]<p[-1] and code(A,p)==(1+4+32)}
        tag="P4" if endpoints else "cograph"
        stats[tag,"D"]+=1
        # Independently enumerate even the branches predicted impossible
        # by a cut endpoint, then verify the endpoint rule.
        good=(1<<(1<<d))-1
        for Q in it.combinations(range(6+q),6):
            c=sum(v<6 for v in Q)
            pats=forbid[c].get(code(A,Q))
            if pats:
                tail=[v-6 for v in Q[c:]]
                coord=tuple(ei(tail[x],tail[y]) for x,y in pairs(len(tail)))
                for p in pats:
                    good &= ~match(d,coord,p)
            if not good: break
        if any(x not in priv or y not in priv for x,y in endpoints):
            assert not good
            stats[tag,"cut_endpoint"]+=1
        if not good: continue
        for x,y in endpoints:
            assert not (good & ~columns(d)[ei(priv.index(x),priv.index(y))])
        stats[tag,"admitting_D"]+=1
        stats[tag,"labeled_private_graphs"]+=good.bit_count()
        autos=[]
        for f in nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter():
            perm=[priv.index(f[v]) for v in priv]
            autos.append(tuple(ei(perm[x],perm[y]) for x,y in pairs(q)))
        rem=set(bits(good))
        for w in sorted(rem):
            if w not in rem: continue
            ones=tuple(bits(w))
            orbit={sum(1<<p[b] for b in ones) for p in autos}
            assert orbit<=rem
            rem-=orbit
            records.append((i,w,len(orbit),tag))
            stats[tag,"rooted_orbits"]+=1
    return records,stats

def types(A):
    n=len(A)
    V=((1<<(1<<n))-1) ^ match(n,tuple(range(6)),0)
    for Q in it.combinations(range(n),5):
        for p in bad1.get(code(A,Q),()):
            V &= ~match(n,Q,p)
    return V

def connected(A,S):
    seen=S&-S
    while True:
        t=seen | (S & union(A[v] for v in bits(seen)))
        if t==seen: return t==S
        seen=t

def obligations(A,V):
    # Every listed five-set is connected and dominates all pins.
    # Since gamma_c=6, some actual outside trace must miss each such set.
    n=len(A)
    full=(1<<n)-1
    for Q in it.combinations(range(n),5):
        s=mask(Q)
        if (s|union(A[i] for i in Q))==full and connected(A,s):
            yield Q,V & match(n,Q,0)

def typegame(A,V):
    n=len(A)
    ts=list(bits(V))
    full=(1<<(n+len(ts)))-1
    outside=full ^ ((1<<n)-1)
    inc=[sum(1<<(n+h) for h,t in enumerate(ts) if t>>i&1) for i in range(n)]
    R=[A[i]|(1<<i)|inc[i] for i in range(n)]+[outside|t for t in ts]
    C=list(it.combinations_with_replacement(range(n),3))
    S=[full & ~(R[a]|R[b]|R[c]) for a,b,c in C]
    hist=[sum(s.bit_count() for s in S)]
    if not all(S): return C,S,hist
    # Delete a type-to-type edge only if that edge plus four specified
    # pins induces P6. A type is never deleted merely for being duplicated.
    for Q in it.combinations(range(n),4):
        rows=bad2.get(code(A,Q))
        if not rows: continue
        groups=[outside]
        for i in Q:
            groups=[x & ~inc[i] for x in groups]+[x & inc[i] for x in groups]
        for a,bs in rows.items():
            drop=union(groups[b] for b in bs)
            if drop:
                for h in bits(groups[a]):
                    R[h] &= ~drop
    assert all(r>>h&1 for h,r in enumerate(R))  # passing
    index={c:i for i,c in enumerate(C)}
    step=[list(bits(A[i]|1<<i)) for i in range(n)]
    moves=[{index[tuple(sorted(t))] for t in it.product(step[a],step[b],step[c])}
           for a,b,c in C]
    while True:
        back={s:union(R[h] for h in bits(s)) for s in set(S)}
        B=[back[s] for s in S]
        new=[]
        for s,opts in zip(S,moves):
            for j in opts:
                s &= B[j]
                if not s: break
            new.append(s)
        hist.append(sum(s.bit_count() for s in new))
        if not all(new) or new==S: return C,new,hist
        S=new

def classify(i,w):
    A=pinned(i,w)
    V=types(A)
    for Q,m in obligations(A,V):
        if not m: return ("smaller_CDS",Q,V.bit_count())
    C,S,h=typegame(A,V)
    if 0 in S: return ("empty_opening",C[S.index(0)],V.bit_count(),h)
    return ("survives_relaxation",min(x.bit_count() for x in S),V.bit_count(),h)
'''
(work/"six.py").write_text(src)
sys.path.insert(0,str(work))
import six as possibly_preloaded
# NetworkX or another dependency can already have imported the unrelated PyPI "six".
import importlib.util
spec=importlib.util.spec_from_file_location("p6sixcore",work/"six.py")
mod=importlib.util.module_from_spec(spec)
# Do not shadow the unrelated package while loading NetworkX.
sys.path.pop(0)
spec.loader.exec_module(mod)

start=time.monotonic()
records,stats=mod.enumerate_cores()
(work/"records.json").write_text(json.dumps(records))
print("ENUMERATION", sorted(stats.items()), flush=True)
results=[]
for i,w,sz,tag in records:
    if time.monotonic()-start>235: break
    ans=mod.classify(i,w)
    results.append((i,w,tag,ans))
(work/"results.json").write_text(json.dumps(results))
print("CLASSIFIED",len(results),"of",len(records),
      sorted(Counter((tag,ans[0]) for i,w,tag,ans in results).items()))
surv=[(i,w,tag,ans[1:]) for i,w,tag,ans in results if ans[0]=="survives_relaxation"]
print("SURVIVING D COUNTS",sorted(Counter(i for i,w,tag,a in surv).items()))
print("FIRST SURVIVORS (atlas id, private-edge mask, class, min row / types / state history)",surv[:15])
print("SECONDS",round(time.monotonic()-start,2))
```
