```python
from pathlib import Path
import sys
work = Path("/tmp/theta14_ck9tq06w")
sys.path.insert(0, str(work))
from theta import *

(work / "exterior.py").write_text(r'''
from theta import *
from itertools import combinations_with_replacement
from hashlib import blake2b

# Attach a strip along q consecutive rim edges. The remainder of the old
# rim stays on the new rim. Optionally insert a pendant edge in the strip.
def strips(rim,start,q,pend,n):
    r=rim[start:]+rim[:start]
    w=r[:q+1]
    if pend is not None:
        w=w[:pend+1]+[n,w[pend]]+w[pend+1:]
        n+=1
    t=(n,n+1,n+2)
    L=len(w)-1
    for a,b in combinations_with_replacement(range(L+1),2):
        j=0
        used=defaultdict(set)
        F=[]
        for i,x in enumerate(w):
            h=j+(a==i)+(b==i)
            incident=set(t[j:h+1])
            if used[x] & incident:
                break
            used[x].update(incident)
            while j<h:
                F.append((x,t[j],t[j+1]))
                j+=1
            if i<L:
                F.append((x,w[i+1],t[j]))
        else:
            yield (a,b),F+[t],t,[r[0],t[0],t[2]]+r[q:]

def rank(key):
    return int.from_bytes(blake2b(repr(key).encode(),digest_size=8).digest(),'big')

def plan(A,fixed):
    scopes=[set(N)-fixed for N in A]
    free=set(range(len(A)))-fixed
    order=[]
    peak=0
    while free:
        choices=[]
        for v in free:
            S=set().union(*(s for s in scopes if v in s))
            choices.append((len(S),v,S))
        k,v,S=min(choices,key=lambda x:x[:2])
        peak=max(peak,k)
        order.append(v)
        scopes=[s for s in scopes if v not in s]
        scopes.append(S-{v})
        free.remove(v)
    return peak,order

def safecount(F,M):
    A=centered(F,M)
    assert len(A)<32
    peak,t,order=min((plan(A,set(t))[0],t,plan(A,set(t))[1]) for t in M)
    fixed=dict(zip(t,(0,1,2)))
    extra=[]
    while peak>9:
        peak,x,order=min((p,v,o) for v in order
                         for p,o in [plan(A,set(fixed)|set(extra)|{v})])
        extra.append(x)
    bits=np.array([1,2,4,8],dtype=np.uint8)
    pop=np.array([i.bit_count() for i in range(16)],dtype=np.uint8)
    total=0
    for row in product(range(4),repeat=len(extra)):
        fx={**fixed,**dict(zip(extra,row))}
        fs=[]
        const=1
        for N in A:
            m=0
            for v in N & fx.keys(): m|=1<<fx[v]
            d=min(3,len(N))
            if m.bit_count()>=d: continue
            s=tuple(sorted(N-fx.keys()))
            z=np.array(m,dtype=np.uint8)
            for i in range(len(s)):
                z=z|bits.reshape((1,)*i+(4,)+(1,)*(len(s)-i-1))
            fs.append((s,(pop[z]>=d).astype(np.uint64)))
        for v in order:
            B=[(s,tbl) for s,tbl in fs if v in s]
            if not B:
                const*=4
                continue
            fs=[(s,tbl) for s,tbl in fs if v not in s]
            S=tuple(sorted(set().union(*(s for s,_ in B))))
            z=np.uint64(1)
            for s,tbl in B:
                z=z*tbl.reshape(tuple(4 if x in s else 1 for x in S))
            fs.append((tuple(x for x in S if x!=v),
                       z.sum(axis=S.index(v),dtype=np.uint64)))
        for s,z in fs:
            assert not s
            const*=int(z)
        total+=const
    return 24*total

# Independent reconstruction: replace the marked faces by their three
# subfaces, then evaluate the literal neighborhood condition on label words.
def direct(F,M):
    n=max(max(t) for t in F)+1
    faces=[t for t in F if t not in M]
    for i,t in enumerate(M):
        faces.extend((t[j-1],t[j],n+i) for j in range(3))
    n+=len(M)
    N=[set() for _ in range(n)]
    for t in faces:
        for x in t: N[x].update(set(t)-{x})
    free=sorted(set(range(n))-set(M[0]))
    ans=prop=0
    witness=None
    for a in range(0,4**len(free),16384):
        u=np.arange(a,min(a+16384,4**len(free)),dtype=np.uint64)
        c=np.zeros((n,len(u)),dtype=np.uint8)
        for x,k in zip(M[0],range(3)): c[x]=k
        for j,x in enumerate(free): c[x]=(u>>(2*j))&3
        ok=np.ones(len(u),dtype=bool)
        proper=ok.copy()
        for x,nb in enumerate(N):
            vals=c[sorted(nb)]
            seen=sum(np.any(vals==k,axis=0).astype(np.uint8) for k in range(4))
            ok&=seen>=min(3,len(nb))
            proper&=np.all(vals!=c[x],axis=0)
        ans+=int(ok.sum())
        prop+=int((proper&ok).sum())
        if witness is None and np.any(ok):
            witness=''.join(map(str,c[:,np.flatnonzero(ok)[0]].tolist()))
    return 24*ans,24*prop,witness
''')
from exterior import *
key,F,M,rim,core=next(geometries((1,2,3),0))
print("Independent check of previous minimum:",key,direct(F,M),flush=True)
assert safecount(F,M)==679776

# Use a reproducible stratified sample so every combination of path lengths,
# contact length, start type, and presence of an exterior leaf gets tested.
lengths_list=[(1,2,2),(2,1,2),(2,2,2),(1,2,3),(2,1,3),(2,3,2),(2,2,3),(1,3,3)]
stat=Counter()
mins=None
for lens in lengths_list:
    groups=defaultdict(list)
    for key,F,M,rim,core in geometries(lens,0):
        n=core+6
        for start in range(len(rim)):
            for q in range(1,len(rim)):
                for pend in [None]+list(range(1,q)):
                    group=(q,rim[start]<2,pend is not None)
                    for cuts,H,t,r in strips(rim,start,q,pend,n):
                        k=(key,start,q,pend,cuts)
                        entry=(rank(k),k,F+H,M+[t],r)
                        g=groups[group]
                        if len(g)<3 or entry[0]<g[-1][0]:
                            g.append(entry)
                            g.sort(key=lambda e:e[0])
                            del g[3:]
    local=Counter()
    for g in groups.values():
        for _,k,F,M,r in g:
            b=k[-2] is not None
            local["tested",b]+=1
            if flip(F,M,r) is not None:
                local["flip",b]+=1
            else:
                x=safecount(F,M)
                local["counted",b]+=1
                local["zero",b]+=int(x==0)
                if mins is None or x<mins[0]:
                    mins=(x,k,F,[F.index(t) for t in M],r)
                if x==0:
                    print("ZERO needing independent verification",mins,flush=True)
    stat.update(local)
    print(lens,dict(local),flush=True)
print("EXTERIOR TOTAL",dict(stat),"minimum uncertified",mins,flush=True)
```
