```python
import itertools as it
import time
from collections import Counter
from functools import cache
import networkx as nx

# Rings of 2--4 blocks. The actual incoming and outgoing port sets in a
# block are disjoint, but their enclosing heptagons may overlap arbitrarily,
# or be the SAME heptagon. The ports need not be connected arcs.
clock = time.monotonic
start = clock()
D = [tuple((a+s*x)%7 for x in range(7)) for s in (1,-1) for a in range(7)]
I = [m for m in range(128) if all(not (m>>j & m>>((j+1)%7) & 1) for j in range(7))]
trip = [sum(1<<((i+j)%7) for j in (0,2,4)) for i in range(7)]
ix = {m:i for i,m in enumerate(I)}
def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b
def subs(s):
    v = s
    while True:
        yield v
        if not v:
            break
        v = (v-1)&s

def blocks():
    g = nx.cycle_graph(5)
    for t,a in enumerate((0,2,5,8),1):
        x,y = g[a]
        n = len(g)
        g.remove_node(a)
        nx.add_path(g,(a,n,n+1,n+2))
        g.add_edges_from(it.product((x,y),(a,n+2)))
        def pent(p):
            if len(p)==5:
                if p[0] in g[p[-1]] and p[1]<p[-1]:
                    yield p
            else:
                for v in g[p[-1]]:
                    if v>p[0] and v not in p:
                        yield from pent(p+(v,))
        faces = sorted(f for u in g for f in pent((u,)))
        ps = [frozenset(tuple(sorted((v,f[i-1]))) for i,v in enumerate(f)) for f in faces]
        H = set()
        def visit(s):
            miss = next((p for p in ps if p.isdisjoint(s)), None)
            if miss is None:
                assert len(s)==t+1
                H.add(tuple(sorted(s)))
            elif len(s)<=t:
                for e in miss:
                    visit(s|{e})
        visit(set())
        for F in sorted(H):
            h = g.copy()
            add = {}
            for u,v in F:
                n = len(h)
                h.remove_edge(u,v)
                nx.add_path(h,(u,n,n+1,v))
                add[u,v],add[v,u]=(n,n+1),(n+1,n)
            fs = [tuple(w for i,v in enumerate(f) for w in (v,)+add.get((v,f[(i+1)%5]),()))
                  for f in faces]
            adj = [sum(1<<j for j in h[i]) for i in range(len(h))]
            @cache
            def alpha(s):
                if not s:
                    return 0
                x=s&-s
                r=s^x
                return max(alpha(r),1+alpha(r&~adj[x.bit_length()-1]))
            def gen(s,m):
                if not s:
                    yield m
                    return
                x=s&-s
                r=s^x
                q=r&~adj[x.bit_length()-1]
                if alpha(r)==alpha(s):
                    yield from gen(r,m)
                if 1+alpha(q)==alpha(s):
                    yield from gen(q,m|x)
            n=(1<<len(h))-1
            assert 2*len(h)-5*alpha(n)==-1
            ms=list(gen(n,0))
            alpha.cache_clear()
            vm=[sum(1<<i for i,m in enumerate(ms) if m>>v&1) for v in range(len(h))]
            tabs=[]
            for f in fs:
                tb={0:(1<<len(ms))-1}
                for j,v in enumerate(f):
                    nxt={}
                    for k,m in tb.items():
                        z=m&vm[v]
                        if z:
                            nxt[k|(1<<j)]=z
                        if m^z:
                            nxt[k]=m^z
                    tb=nxt
                tabs.append({ix[s]:v for s,v in tb.items()})
            yield t,F,fs,tabs

profiles = {}
for t,F,fs,tabs in blocks():
    for i,j in it.product(range(len(fs)),repeat=2):
        f,e=fs[i],fs[j]
        ov=tuple(e.index(v) if v in e else -1 for v in f)
        r=[0]*29
        for u,x in tabs[i].items():
            r[u]=sum(1<<v for v,y in tabs[j].items() if x&y)
        profiles.setdefault((tuple(r),ov),(t,F,f,e))
assert len(profiles)==1202

# Transfer entries have seven indices at either end (the seven canonical
# triples). Only their restrictions to actual ports must be realized.
allowed = [[sum(1<<j for j,v in enumerate(I) if not ((v^u)&mask)) for u in trip]
           for mask in range(128)]
@cache
def right(mask,states):
    return sum(bool(states & w)<<j for j,w in enumerate(allowed[mask]))
@cache
def left(r,mask):
    ans = []
    for w in allowed[mask]:
        a=0
        for i in bits(w):
            a |= r[i]
        ans.append(a)
    return tuple(ans)

primitive={}
counts=Counter()
for (r,ov),b in profiles.items():
    u=sum(1<<i for i,j in enumerate(ov) if j>=0)
    # Inclusion-maximal disjoint pairs suffice: each common vertex belongs
    # to exactly one chosen port. Shrinking either port only adds entries.
    for z in subs(u):
        a=127^z
        c=127^sum(1<<ov[i] for i in bits(u^z))
        m=sum(right(c,v)<<(7*j) for j,v in enumerate(left(r,a)))
        primitive.setdefault(m,(b,a,c))
        counts[u.bit_count()]+=1
print("distinct full profiles, maximal-disjoint refinements per rim overlap, "
      "distinct 7x7 transfers:",len(profiles),dict(sorted(counts.items())),len(primitive),
      "elapsed",round(clock()-start,1),flush=True)

perm=[[sum(((m>>v)&1)<<i for i,v in enumerate(p)) for m in range(128)] for p in D]
def rows(m):
    return tuple((m>>(7*i))&127 for i in range(7))
def orbit(m):
    r=rows(m)
    out=set()
    for col in perm:
        v=[col[x] for x in r]
        for p in D:
            out.add(sum(v[j]<<(7*i) for i,j in enumerate(p)))
    return out
# A transfer may be a strict superset of an oriented minimal transfer.
# Keeping just the latter suffices for the monotone Boolean product test.
def antichain(seq):
    chosen=[]
    turned=set()
    for m in sorted(set(seq), key=lambda m:(m.bit_count(),m)):
        if not any((o&m)==o for o in turned):
            chosen.append(m)
            turned.update(orbit(m))
    return chosen,turned

def compose(a,b):
    v=rows(b)
    unions=[0]*128
    for i,x in enumerate(v):
        n=1<<i
        unions[n:n*2]=[s|x for s in unions[:n]]
    return sum(unions[x]<<(7*j) for j,x in enumerate(rows(a)))

A,O = antichain(primitive)
print("primitive inclusion-minimal classes, oriented minima, support-size histogram:",
      len(A),len(O),dict(sorted(Counter(a.bit_count() for a in A).items())),flush=True)
products={compose(a,b) for a in A for b in O}
B,Q=antichain(products)
print("half-path raw products, minimal classes, oriented minima:",
      len(products),len(B),len(Q),flush=True)

def transpose(m):
    return sum(((m>>(7*i+j))&1)<<(7*j+i) for i in range(7) for j in range(7))
assert all(transpose(a) in O for a in A)
assert all(transpose(b) in Q for b in B)
for h,x,y in [(2,A,O),(3,A,Q),(4,B,Q)]:
    worst=min((a&b).bit_count() for a in x for b in y)
    print("h, minimum joint outer signature pairs over the relaxed ring library:",
          h,worst,flush=True)
    if not worst:
        a,b=next((a,b) for a in x for b in y if not a&b)
        print("first zero (rows as 7-bit integers), only a failed sufficient condition:",
              rows(a),rows(b),flush=True)
```
