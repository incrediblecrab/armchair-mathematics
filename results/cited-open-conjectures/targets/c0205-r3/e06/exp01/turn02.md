```python
from pathlib import Path
import sys, pickle
work = Path("/home/runner/work/_temp/w/branch13_4l9bu092")
sys.path.insert(0,str(work))
from branch import *
src = r'''
from branch import *
N=13
ALL=(1<<N)-1
bits=lambda m: (i for i in range(N) if m>>i&1)
def mask(it): return sum(1<<i for i in it)
def trans(rows): return [mask(i for i,row in enumerate(rows) if row>>j&1) for j in range(N)]

def instance(forest):
    adj,side,d,z,comps=unpack(forest)
    physical={}; named={}
    for i in range(len(adj)):
        name=-1 if z[i] else i
        if name not in named: named[name]=len(named)
        physical[i]=named[name]
    assert len(named)==N
    out=[3]*N; inc=[3]*N; H=[0]*N; interval={}
    _,lb=leafscreen(forest)
    for T in comps:
        total=sum(d[i]+lb[i] for i in T)
        assert total<=9
        for i in T:
            x=physical[i]
            (inc if side[i] else out)[x]=3+d[i]
            if side[i]: continue
            for j in adj[i]:
                y=physical[j]
                assert x!=y
                H[x]|=1<<y
                P={i}; todo=[i]
                while todo:
                    for w in adj[todo.pop()]:
                        if w!=j and w not in P: P.add(w);todo.append(w)
                # The slack on the tail branch is |U|-1-sum_P(delta).
                low=1+sum(d[w]+lb[w] for w in P)
                interval[x,y]=low,low+9-total
    F=[mask(j for j in range(N) if i!=j and (out[i]==3 or inc[j]==3)) for i in range(N)]
    hi=trans(H); fi=trans(F)
    needout=[out[i]-H[i].bit_count() for i in range(N)]
    needin=[inc[i]-hi[i].bit_count() for i in range(N)]
    assert sum(out)==sum(inc)
    return H,hi,F,fi,needout,needin,interval

def makecuts():
    groups=[[] for _ in range(1<<N)]
    for s1,s2 in combinations(range(N),2):
        rem=ALL^(1<<s1)^(1<<s2)
        u=(rem-1)&rem
        while u:
            if 2<=u.bit_count()<=9: groups[u].append(rem^u)
            u=(u-1)&rem
    return groups
CUTS=makecuts()

def cutdomains(forest):
    H,hi,F,fi,needout,needin,interval=instance(forest)
    if any(n>row.bit_count() for n,row in zip(needout+needin,F+fi)):
        return {},'base-degree'
    domain={e:[] for e in interval}
    badrow=[0]*(1<<N); badcol=badrow.copy()
    once=badrow.copy(); twice=badrow.copy()
    for M in range(1,1<<N):
        i=(M&-M).bit_length()-1; prev=M&(M-1)
        once[M]=once[prev]|H[i]
        twice[M]=twice[prev]|(once[prev]&H[i])
        if not CUTS[M]: continue
        badrow[M]=mask(v for v in range(N) if (F[v]&~M).bit_count()<needout[v])
        badcol[M]=mask(v for v in range(N) if (fi[v]&~M).bit_count()<needin[v])
    for U,ws in enumerate(CUTS):
        if not ws or not once[U]: continue
        common=twice[U]|badcol[U]
        size=U.bit_count()
        for W in ws:
            if common&W or badrow[W]&U: continue
            ybit=once[U]&W
            if not ybit or ybit&(ybit-1): continue
            y=ybit.bit_length()-1
            x=(hi[y]&U).bit_length()-1
            lo,hi_size=interval[x,y]
            if lo<=size<=hi_size: domain[x,y].append((U,W))
    return domain,('empty-domain' if any(not L for L in domain.values()) else 'live')
'''
(work/"cuts13.py").write_text(src)
from cuts13 import *
with (work/"forests.pkl").open("rb") as f: survivors=pickle.load(f)
living={}
for p,fs in survivors.items():
    cnt=Counter(); hist=Counter(); size=Counter()
    for idx,forest in enumerate(fs):
        dom,reason=cutdomains(forest)
        cnt[reason]+=1
        hist[sum(not v for v in dom.values())]+=1
        if reason=="live":
            living[p,idx]=dom
            size.update([min(map(len,dom.values()))])
    print(p,"rejections/status",sorted(cnt.items()),"empty heavy domains per forest",sorted(hist.items()),
          "minimum live domain sizes",sorted(size.items()),flush=True)
with (work/"domains.pkl").open("wb") as f: pickle.dump(living,f)
print("live forests",len(living),"retained cuts",sum(len(L) for dom in living.values() for L in dom.values()))
```
