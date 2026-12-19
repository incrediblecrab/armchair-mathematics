```python
import itertools as it
import math, time
from functools import lru_cache
from collections import Counter
import networkx as nx
import numpy as np

start=time.monotonic()
G=nx.icosahedral_graph()
E=sorted(tuple(sorted(e)) for e in G.edges())
ix={e:i for i,e in enumerate(E)}
A=np.array([[ix[tuple(sorted((f[a],f[b])))] for a,b in E]
            for f in nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter()])
choose=np.array([[math.comb(i,j) if i>=j else 0 for i in range(30)] for j in range(9)])
def reps(k):
    size=math.comb(30,k); seen=bytearray(size); mask=(1<<k)-1
    for rank in range(size):
        if not seen[rank]:
            ids=tuple(i for i in range(30) if mask>>i&1)
            images=np.sort(A[:,ids],axis=1)
            ranks=np.unique(choose[np.arange(1,k+1),images].sum(axis=1))
            for z in ranks: seen[z]=1
            yield ids,len(ranks)
        x=mask&-mask; y=mask+x; mask=y+(((y^mask)//x)>>2)

# Keep the least residual cost in each switched parity between components.
# States: neutral (both costs >=3), or parity 0/1 at cost 1/2.
@lru_cache(None)
def group(n0,n1):
    bag={(5,5):1}
    for sig in [0]*n0+[1]*n1:
        nxt=Counter()
        for (c,d),mult in bag.items():
            for a,b in ((1,6),(3,4),(5,2)):
                if sig: a,b=b,a
                x,y=min(c,a),min(d,b)
                if x+y>=5: nxt[x,y]+=mult
        bag=nxt
    w=[0]*5
    for (x,y),z in bag.items():
        state=0 if min(x,y)>=3 else (1 if x<=2 else 2)+2*(min(x,y)-1)
        w[state]+=z
    return tuple(w)
cost=[5,1,1,2,2]; odd=[0,0,1,0,1]
tabs={}
for n in (3,4):
    a=np.ones((5,)*n,dtype=np.int64)
    for t in it.product(range(5),repeat=n):
        if sum(cost[x] for x in t)<5 and sum(odd[x] for x in t)%2: a[t]=0
    tabs[n]=a

@lru_cache(None)
def geometry(es):
    ix2={e:i for i,e in enumerate(es)}
    vs=sorted({x for e in es for x in e})
    cs=set()
    for n in (3,4):
        for nodes in it.combinations(vs,n):
            for tail in it.permutations(nodes[1:]):
                cyc=(nodes[0],)+tail
                if cyc[1]>cyc[-1]: continue
                pairs=[tuple(sorted(e)) for e in zip(cyc,cyc[1:]+cyc[:1])]
                if all(e in ix2 for e in pairs): cs.add(tuple(sorted(ix2[e] for e in pairs)))
    return tuple(sorted(cs))

@lru_cache(None)
def restricted(dom):
    return tabs[len(dom)][np.ix_(*dom)]
def evaluate(dom,w,cs):
    # Positive entries count label assignments of disjoint eliminated groups.
    fac=[((i,),np.array(a,dtype=np.int64)) for i,a in enumerate(w)]
    for sc in cs:
        a=restricted(tuple(dom[i] for i in sc))
        if not np.all(a): fac.append((sc,a))
    scalar=1
    while fac:
        vs={i for sc,a in fac for i in sc}
        hood={i:set() for i in vs}
        for sc,a in fac:
            for i in sc: hood[i].update(sc)
        v=min(vs,key=lambda i:(math.prod(len(dom[j]) for j in hood[i]),i))
        bag=sorted(hood[v])
        if math.prod(len(dom[j]) for j in bag)>500000:
            j=max(bag,key=lambda i:(len(dom[i]),len(hood[i])))
            z=0
            for state,mass in zip(dom[j],w[j]):
                dd=list(dom); ww=list(w)
                dd[j]=(state,); ww[j]=(mass,)
                z+=evaluate(dd,ww,cs)
            return z
        val=1; nf=[]
        for sc,a in fac:
            if v in sc: val=val*a.reshape(tuple(len(dom[j]) if j in sc else 1 for j in bag))
            else: nf.append((sc,a))
        out=val.sum(axis=bag.index(v),dtype=np.int64)
        if not np.any(out): return 0
        bag.remove(v)
        if bag: nf.append((tuple(bag),out))
        else: scalar*=int(out)
        fac=nf
    return scalar

def setup(U):
    I=set(U); adj=[[] for _ in range(12)]
    for i in U:
        a,b=E[i]; adj[a].append(b); adj[b].append(a)
    sig=[-1]*12; comp=[-1]*12; n=0
    for root in range(12):
        if sig[root]>=0: continue
        st=[root]; sig[root]=0; comp[root]=n; n+=1
        while st:
            a=st.pop()
            for b in adj[a]:
                if sig[b]<0: sig[b]=1-sig[a]; comp[b]=comp[a]; st.append(b)
                elif sig[b]==sig[a]: return None
    groups={}; loops={}
    for i,(a,b) in enumerate(E):
        if i in I: continue
        key=tuple(sorted((comp[a],comp[b]))); z=sig[a]^sig[b]
        if key[0]==key[1]: loops[i]=3 if z else 1
        else: groups.setdefault(key,[]).append((i,z))
    return groups,loops

@lru_cache(maxsize=20000)
def solve(es,ns):
    w=[group(*k) for k in ns]
    dom=[tuple(j for j,m in enumerate(a) if m) for a in w]
    if not all(dom): return 0
    return evaluate(dom,[tuple(a[j] for j in d) for a,d in zip(w,dom)],geometry(es))

def count(U):
    g=setup(U)
    if g is None: return 0
    groups,loops=g
    es=tuple(sorted(groups))
    return solve(es,tuple(tuple(sum(s==z for i,s in groups[e]) for z in (0,1)) for e in es))

# Independent parity double-cover check on random full profiles, biased
# toward admissible loops so that positive and negative cases are tested.
u,v=np.array(E).T
rng=np.random.default_rng(34936)
def verify(U):
    groups,loops=setup(U); es=tuple(sorted(groups)); cs=geometry(es)
    checks=Counter()
    for _ in range(400):
        p=rng.integers(1,4,30); p[list(U)]=4
        for i,z in loops.items(): p[i]=z
        states=[]
        valid=True
        for e in es:
            low=[5,5]
            for i,sig in groups[e]:
                low[sig]=min(low[sig],2*p[i]-1)
                low[1-sig]=min(low[1-sig],8-2*p[i])
            x,y=low
            if x+y<5: valid=False; break
            states.append(0 if min(x,y)>=3 else (1 if x<=2 else 2)+2*(min(x,y)-1))
        if valid: valid=all(tabs[len(c)][tuple(states[i] for i in c)] for c in cs)
        d=np.full((24,24),999); np.fill_diagonal(d,0)
        for x in (0,12):
            for y,w in ((x,2*p-1),(12-x,8-2*p)):
                d[u+x,v+y]=w; d[v+x,u+y]=w
        for j in range(24): d=np.minimum(d,d[:,j,None]+d[j,None,:])
        assert bool(valid)==(min(d[np.arange(12),np.arange(12)+12])>=5)
        checks[bool(valid)]+=1
    return dict(checks)
for U,a,b in [
    ((1,3,6,10,11),624190365,624190365-515837214),
    ((1,3,5,9,13,17),123373614,123373614-114002539),
    ((1,2,9,11,13,17,24),19310548,19310548-18835827),
    ((3,4,7,9,11,16,18,20),2380536,19000)]:
    z=count(U); assert 0<z<=b<=a
    print("extreme skeleton",U,"eligible / flexible / proper",a,b,z,
          "parity-check sample",verify(U),flush=True)

for k,flex in ((8,2011860720375),(7,10199397925620),(6,38996762547405),(5,105259051181988)):
    nrep=ntot=proper=0; finished=True
    for U,m in reps(k):
        if time.monotonic()-start>244: finished=False; break
        proper+=m*count(U); ntot+=m; nrep+=1
    print("unit count",k,"complete",finished,"skeleton orbits/labeled",nrep,ntot,
          "proper residual passes",proper,"additionally recovered by changing classes",flex-proper if finished else None,
          "seconds",round(time.monotonic()-start,1),flush=True)
    if finished: assert ntot==math.comb(30,k) and proper<=flex
    else: break
```
