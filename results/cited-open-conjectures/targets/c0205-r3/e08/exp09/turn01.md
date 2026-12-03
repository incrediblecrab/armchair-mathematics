```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
from bisect import bisect_right
from random import Random

# Vertex 5*c+i has survivor label labels[i]. Degree pairs are (out,in).
labels = (3,11,6,7,12)
gadget = (2054,261,4099,2068,3080,4672,657,5216,2120,2096,392,776,1186)
V = range(15)
fixed = {(5*c+i,5*c+j) for c in range(3) for i in range(5) for j in range(5)
         if gadget[labels[i]] >> labels[j] & 1}
orig = [(gadget[v].bit_count(),sum(row >> v & 1 for row in gadget)) for v in labels]
assert orig == [(3,4),(3,5),(4,3),(4,3),(4,3)]
deg = orig*2 + [(b,a) for a,b in orig]
out = [a-sum(x==v for x,y in fixed) for v,(a,b) in enumerate(deg)]
inc = [b-sum(y==v for x,y in fixed) for v,(a,b) in enumerate(deg)]
lo = [a==3 for a,b in deg]
li = [b==3 for a,b in deg]
K = range(5)
rng = Random(26014979)

# State s_j gives incoming column sums at copy j from copy j+1 (mod 3).
# Equivalent columns may be permuted only if both their class and full
# residual indegree agree. Keep the full labeled multiplicity of each state.
states = []
for j in range(3):
    cap = inc[5*j:5*j+5]
    groups = {}
    for i,d in enumerate(cap):
        groups.setdefault((d,li[5*j+i]),[]).append(i)
    orbit = {}
    for s in product(*(range(d+1) for d in cap)):
        key = tuple(tuple(sorted(s[i] for i in ix)) for ix in groups.values())
        orbit.setdefault(key,[]).append(s)
    states.append(list(orbit.values()))

@lru_cache(None)
def options(t,k):
    counts = Counter()
    for I in combinations([i for i,v in enumerate(t) if v],k):
        a = list(t)
        for i in I: a[i] -= 1
        counts[tuple(sorted(a))] += 1
    return tuple(counts.items())

# Fill five labeled rows toward ten labeled columns. Only for evaluating
# this subproblem, remaining capacities within a head class are exchangeable.
@lru_cache(None)
def ways(c,r,H,L):
    if r==5: return (int(not any(H+L)),0,0,0,0)
    if max(H+L,default=0)>5-r: return (0,)*5
    v=5*c+r
    z=[0]*5
    for b in range(out[v]+1):
        shift=b if lo[v] else 0
        for H1,nH in options(H,out[v]-b):
            for L1,nL in options(L,b):
                w=ways(c,r+1,H1,L1)
                for k in range(5-shift):
                    z[k+shift] += nH*nL*w[k]
    return tuple(z)

def block(c,sj,sl):
    j,l=(c-1)%3,(c+1)%3
    heads=list(range(5*j,5*j+5))+list(range(5*l,5*l+5))
    cap=sj+tuple(inc[5*l+i]-sl[i] for i in K)
    return heads,cap

def key(heads,cap):
    return tuple(tuple(sorted(d for v,d in zip(heads,cap) if li[v]==b))
                 for b in (False,True))

F = []
for c in range(3):
    tab={}
    for a,orbit1 in enumerate(states[(c-1)%3]):
        for b,orbit2 in enumerate(states[(c+1)%3]):
            heads,cap=block(c,orbit1[0],orbit2[0])
            if sum(cap)!=sum(out[5*c:5*c+5]): continue
            w=ways(c,0,*key(heads,cap))
            if any(w): tab[a,b]=w
    F.append(tab)

parts={q:[(i,j,q-i-j) for i in range(q+1) for j in range(q-i+1)] for q in (3,4)}
cdf={3:[],4:[]}
choices={3:[],4:[]}
total={3:0,4:0}
for (s2,s1),w0 in F[0].items():
    for s0,orb in enumerate(states[0]):
        w1=F[1].get((s0,s2)); w2=F[2].get((s1,s0))
        if w1 is None or w2 is None: continue
        mult=len(orb)*len(states[1][s1])*len(states[2][s2])
        for q in (3,4):
            w=sum(w0[i]*w1[j]*w2[k] for i,j,k in parts[q])*mult
            if w:
                total[q]+=w
                cdf[q].append(total[q])
                choices[q].append((s0,s1,s2))
print("exact labeled degree-compatible cross-only output counts",total,flush=True)

def choose(opts):
    t=rng.randrange(sum(w for _,w in opts))
    for value,w in opts:
        if t<w: return value
        t-=w
    raise AssertionError

def draw(q):
    s=choices[q][bisect_right(cdf[q],rng.randrange(total[q]))]
    vec=[rng.choice(states[j][s[j]]) for j in range(3)]
    p=[F[c][s[(c-1)%3],s[(c+1)%3]] for c in range(3)]
    charge=choose([((i,j,k),p[0][i]*p[1][j]*p[2][k]) for i,j,k in parts[q]])
    edges=set(fixed)
    for c in range(3):
        heads,cap=block(c,vec[(c-1)%3],vec[(c+1)%3])
        left=charge[c]
        for r in K:
            v=5*c+r
            opts=[]
            for I in combinations([a for a,d in enumerate(cap) if d],out[v]):
                z=left-int(lo[v])*sum(li[heads[a]] for a in I)
                if z<0: continue
                new=list(cap)
                for a in I: new[a]-=1
                w=ways(c,r+1,*key(heads,new))[z]
                if w: opts.append(((I,new,z),w))
            I,cap,left=choose(opts)
            edges.update((v,heads[a]) for a in I)
        assert left==sum(cap)==0
    return tuple(sorted(edges))

# Bit j represents deletion set cuts[j]. Propagate actual reachability,
# independently in all 121 scenarios, including the empty and singleton cuts.
cuts=[S for z in range(3) for S in combinations(V,z)]
allbits=(1<<len(cuts))-1
live=[sum(1<<j for j,S in enumerate(cuts) if v not in S) for v in V]
root=[sum(1<<j for j,S in enumerate(cuts) if v==next(i for i in V if i not in S))
      for v in V]
def propagate(E,start):
    a=start.copy()
    while True:
        orig=a.copy()
        for u,v in E:
            a[v] |= a[u]&live[v]
        if a==orig: return a

def forest(H):
    par=list(V)
    def rep(i):
        while par[i]!=i: i=par[i]
        return i
    for u,v in H:
        u,v=rep(u),rep(v)
        if u==v: return False
        par[u]=v
    return True

for q in (3,4):
    hist=Counter(); fhist=Counter(); seen=set(); best=None
    for _ in range(256):
        E=draw(q)
        if E in seen: continue
        seen.add(E)
        assert len(E)==54 and all((sum(x==v for x,y in E),sum(y==v for x,y in E))==deg[v] for v in V)
        H=[(u,v) for u,v in E if not lo[u] and not li[v]]
        assert sum(lo[u] and li[v] for u,v in E)==q and len(H)==q+9
        f=forest(H)
        if propagate(E,root)!=live or propagate([(v,u) for u,v in E],root)!=live:
            hist["not strong"]+=1
            if f: fhist["not strong"]+=1
            continue
        cert=[]
        for u,v in H:
            start=[0]*15; start[u]=live[u]
            got=propagate([e for e in E if e!=(u,v)],start)[v]
            missing=live[u]&live[v]&~got
            if missing:
                ix=(missing&-missing).bit_length()-1
                cert.append((u,v,cuts[ix]))
        h=len(cert)
        hist[h]+=1
        if f: fhist[h]+=1
        if best is None or h>best[0]:
            best=(h,[sum(1<<y for x,y in E if x==v) for v in V],cert)
    print("q,h",q,q+9,"distinct",len(seen),"all sampled",dict(hist),
          "forest subsample",dict(fhist),"best (count,rows,witness cuts)",best,flush=True)
```
