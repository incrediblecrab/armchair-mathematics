```python
from itertools import combinations as C, combinations_with_replacement as CR, product
from collections import defaultdict, Counter
from functools import lru_cache
import networkx as nx
import numpy as np

# Independent size-six audit. Recognize P6 by degrees and connectivity,
# not by the previously used table of path permutations. Allow all three
# cops to leave Q and let the robber occupy pinned clique vertices.
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def mask(xs):
    return sum(1<<i for i in xs)

def pack(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")

def code(A,S):
    return sum(((A[S[i]]>>S[j])&1)<<(i*(i-1)//2+j)
               for i in range(len(S)) for j in range(i))

def proj(T,S):
    a=np.zeros(len(T),np.uint8)
    for j,i in enumerate(S):
        a|=(((T>>i)&1)<<j).astype(np.uint8)
    return a

def comps(A,M):
    while M:
        c=M&-M; f=c
        while f:
            u=0
            for i in bits(f): u|=A[i]
            f=u&M&~c; c|=f
        yield c
        M^=c

p6=np.zeros(32768,bool)
for h in range(32768):
    if h.bit_count()!=5: continue
    a=[0]*6
    for i in range(6):
        for j in range(i):
            if h>>(i*(i-1)//2+j)&1: a[i]|=1<<j; a[j]|=1<<i
    p6[h]=sorted(x.bit_count() for x in a)==[1,1,2,2,2,2] and next(comps(a,63))==63
assert p6.sum()==360
ok1={}
for h in range(1024):
    ok=~p6[h+(np.arange(32)<<10)]
    if not ok.all(): ok1[h]=ok
rules=defaultdict(list)
for h in range(64):
    for e,i in product(range(2),range(16)):
        bad=np.flatnonzero(p6[h+(i<<6)+(np.arange(16)<<10)+(e<<14)])
        if len(bad): rules[h].append((e,i,bad.tolist()))

def single(A,T,sets):
    for S in sets:
        ok=ok1.get(code(A,S))
        if ok is not None: T=T[ok[proj(T,S)]]
    return T

def build(P):
    return [(63^(1<<i))|(64<<i) for i in range(6)]+[(1<<i)|(p<<6) for i,p in enumerate(P)]

def add(A,t):
    return [a|((t>>i&1)<<len(A)) for i,a in enumerate(A)]+[t]

def ds(A):
    k=len(A); U=(1<<k)-1
    for S in C(range(k),5):
        b=mask(S); z=b
        for i in S: z|=A[i]
        if z==U and next(comps(A,b))==b: yield S,b

def order(A,sel):
    d=[sum(A[v]>>w&1 for w in sel) for v in sel]
    pos=[v for v in d if v]
    return len(pos) if all(v==len(pos)-1 for v in pos) else -1

# Count the 26 roots and independently close every non-cluster root
# using only a connected dominating five-set (possibly after one pin).
census=Counter()
for g in nx.graph_atlas_g():
    if len(g)!=6: continue
    P=[mask(g[i]) for i in range(6)]
    A=build(P)
    if any(p6[code(A,S)] for S in C(range(12),6)): continue
    s=order(A,range(6,12))
    if s>=0:
        census["clique plus isolates"]+=1
        continue
    T=np.arange(4096,dtype=np.uint32); T=single(A,T[(T&63)!=0],C(range(12),5))
    _,S,b=min((np.count_nonzero((T&b)==0),S,b) for S,b in ds(A))
    missed=T[(T&b)==0]
    for t in map(int,missed):
        B=add(A,t)
        V=single(B,np.concatenate((T,T|4096)),(s+(12,) for s in C(range(12),4)))
        assert any(not np.any((V&b2)==0) for _,b2 in ds(B))
    census["one extra pin" if len(missed) else "direct connected five"]+=1
print("independent P6 and connected-domination census",dict(census),flush=True)

def reps(A,T,orders):
    k=len(A)
    priv=[[i for i in range(6,k) if (A[i]&63)==1<<c] for c in range(6)]
    assert all(order(A,z) in orders for z in product(*priv))
    def sig(t):
        c=(t&63).bit_length()-1
        return (t&63)|(t&mask(v for j,xs in enumerate(priv) if j!=c for v in xs))
    @lru_cache(None)
    def good(t):
        c=(t&63).bit_length()-1; z=priv.copy(); z[c]=[k]
        B=add(A,t)
        return all(order(B,sel) in orders for sel in product(*z))
    T=np.array([t for t in map(int,T) if (t&63).bit_count()!=1 or good(sig(t))],np.uint32)
    group=defaultdict(list)
    for i,t in enumerate(map(int,T)):
        if (t&63).bit_count()==1: group[sig(t)].append(i)
    def pairs(L):
        for (t,it),(u,iu) in C(group.items(),2):
            c=(t&63).bit_length()-1; d=(u&63).bit_length()-1
            if c==d: continue
            z=priv.copy(); z[c]=[k]; z[d]=[k+1]
            for e in (0,1):
                B=add(add(A,t),u|(e<<k))
                if any(order(B,sel) not in orders for sel in product(*z)):
                    a=~mask(it); b=~mask(iu)
                    for i in it: L[e][i]&=b
                    for i in iu: L[e][i]&=a
    return T,pairs

def relations(A,T,orders):
    T,extra=reps(A,T,orders); n=len(T)
    L=[[(1<<n)-1]*n for _ in range(2)]
    for S in C(range(len(A)),4):
        rr=rules.get(code(A,S))
        if not rr: continue
        x=proj(T,S); bb=[pack(x==i) for i in range(16)]
        js=[np.flatnonzero(x==i).tolist() for i in range(16)]
        for e,i,bad in rr:
            b=~sum(bb[j] for j in bad)
            if b!=-1:
                for v in js[i]: L[e][v]&=b
    extra(L)
    return A,T,L

def root(s,orders):
    A=build([((1<<s)-1)^(1<<i) if i<s else 0 for i in range(6)])
    T=np.arange(4096,dtype=np.uint32)
    return relations(A,single(A,T[(T&63)!=0],C(range(12),5)),orders)

def extend(G,live,t,orders):
    A,T,L=G; k=len(A); i=np.flatnonzero(T==t).item()
    assert live>>i&1
    V=np.array([int(T[j])|(e<<k) for e in range(2) for j in bits(L[e][i]&live)],np.uint32)
    return relations(add(A,t),V,orders)

def obligations(A,T):
    k=len(A); U=(1<<k)-1
    pos={pack((T&b)==0) for _,b in ds(A)}; cond=set()
    for S in C(range(k),4):
        b=mask(S); z=b
        for i in S: z|=A[i]
        miss=U&~z
        applies=(T&miss)==miss
        for u in comps(A,b): applies&=(T&u)!=0
        if applies.any(): cond.add((pack(applies),pack((T&b)==0),0))
    # Only delete potential folded vertices outside Q.
    for i in range(6,k):
        for j in range(k):
            if i!=j and not A[i]&~(A[j]|1<<j):
                pos.add(pack(((T&(1<<i))!=0)&((T&(1<<j))==0)))
        cond.add((pack((T&A[i])==A[i]),pack((T&(1<<i))!=0),0))
    for j in range(k):
        miss=U&~(A[j]|1<<j)
        cond.add((pack((T&miss)==0),pack((T&(1<<j))==0),1))
    return pos,cond

def game(G,live,d,r):
    A,T,L=G; k=len(A); n=len(T); U=live|(((1<<k)-1)<<n)
    cover=[pack((T&(1<<i))!=0)|((A[i]|1<<i)<<n) for i in range(k)]
    adj=[(L[1][i]&live)|(1<<i)|(int(t)<<n) for i,t in enumerate(T)]+cover
    ts=list(CR(range(k),3)); idx={c:i for i,c in enumerate(ts)}
    qq=[j for j,c in enumerate(ts) if c[2]<6]
    large=pack(np.array([(int(t)&63).bit_count()>=d for t in T],bool))
    large|=mask(n+j for j in range(6,k) if (A[j]&63).bit_count()>=d)
    row=[(large if c<6 else U)&U&~(cover[a]|cover[b]|cover[c]) for a,b,c in ts]
    step=[list(bits(A[i]|1<<i)) for i in range(k)]
    opt=[sorted({idx[tuple(sorted(v))] for v in product(step[a],step[b],step[c])})
         for a,b,c in ts]
    hist=[]
    while True:
        hist.append(sum(x.bit_count() for x in row))
        if 0 in row: return "win",ts[row.index(0)],hist,set(),0
        act=0
        for j in qq: act|=row[j]
        if r is not None and not act>>(n+r)&1: return "inactive",r,hist,set(),0
        @lru_cache(None)
        def pred(z):
            v=0
            for i in bits(z):
                v|=adj[i]
                if v&U==U: break
            return v&U
        nxt=[pred(x) for x in row]; new=[]
        pred.cache_clear()
        for v,js in zip(row,opt):
            for j in js:
                v&=nxt[j]
                if not v: break
            new.append(v)
        if new==row:
            req={v for v in row if not v>>n}
            if r is not None:
                req.update(row[j]&cover[r] for j in qq if not (row[j]&cover[r])>>n)
            return "open",None,hist,req,act
        row=new

def unsupported(a,w,L):
    if a.bit_count()<=w.bit_count():
        return mask(i for i in bits(a) if not L[i]&w)
    for i in bits(w):
        a&=~L[i]
        if not a: break
    return a

def solve(G,d,r):
    A,T,L=G; live=(1<<len(T))-1
    co=[a|b for a,b in zip(*L)]; pos,cond=obligations(A,T)
    while True:
        while True:
            old=live
            for m in sorted(pos,key=int.bit_count):
                w=m&live
                if not w: return "no witness",None,live,[],set(),0
                live&=~unsupported(live&~w,w,co)
            for a,w,e in cond:
                live&=~unsupported(a&live,w&live,L[e])
            if old==live: break
        out,detail,h,req,act=game(G,live,d,r)
        if out!="open" or req<=pos: return out,detail,live,h,pos,act
        pos|=req

# Independent certificate checker: a specified split is accepted ONLY
# if it covers an entire mandatory witness set, up to color permutations
# fixing every pin. No existential branch is silently discarded.
mixed={2:(376,504),3:(1,1009),4:(1,3),5:(1,3),6:(3,)}
indep={
    (1,()):(70,78,504,1010,2022,4046),
    (2,()):(3,67,70,195),
    (3,()):(7,71,78,199,455,504,1009,2019,4039),
    (2,(3,)):(4108,4124,4408),
    (2,(3,4408)):(60,),
    (2,(3,4408,60)):(4474,),
    (3,(7,)):(4107,)
}
stats=Counter(); unresolved=[]
def walk(s,orders,d,pins,G):
    r=(6 if d==1 else 12 if pins else None) if s==0 else None
    out,detail,live,h,pos,act=solve(G,d,r)
    stats[out]+=1
    print("audit",s,d,pins,out,detail,"live",live.bit_count(),"states",h,flush=True)
    if out!="open": return
    T=G[1]; n=len(T); blocks=defaultdict(list)
    for i in range(6):
        blocks[i<s,r==6+i,tuple((t>>i&1,t>>(6+i)&1) for t in pins)].append(i)
    def canon(t):
        u=(t>>12)<<12
        for vs in blocks.values():
            labels=sorted(((t>>i&1)+2*(t>>(6+i)&1) for i in vs),reverse=True)
            for i,v in zip(vs,labels): u|=(v&1)<<i|(v>>1)<<(6+i)
        return u
    orb={i:canon(int(T[i])) for i in bits(live)}
    bs=(indep.get((d,pins)) if s==0 else mixed.get(s) if not pins else None)
    if s==0 and not pins and d>1:
        pos={mask(i for i in bits(act&live) if (int(T[i])&63).bit_count()==d)}
    if not pos:
        unresolved.append((s,d,pins,"no mandatory set"))
        return
    opts=sorted({tuple(sorted({orb[i] for i in bits(w&live)})) for w in pos},
                key=lambda u:(len(u),u))
    matches=[u for u in opts if bs is not None and set(u)<=set(bs)]
    if matches:
        chosen=matches[0]
    elif len(pins)<=5 and len(opts[0])<=6:
        chosen=opts[0]
        print("alternative verified split",chosen,flush=True)
    else:
        unresolved.append((s,d,pins,opts[0]))
        return
    print("verified full split",chosen,flush=True)
    for t in chosen:
        walk(s,orders,d,pins+(t,),extend(G,live,t,orders))

allorders={0,2,3,4,5,6}
for s in (2,3,4,5):
    walk(s,allorders,0,(),root(s,allorders))
# If none of the intermediate orders can occur, all selections are
# independent or all complete: one-coordinate replacements connect them.
walk(6,{6},0,(),root(6,{6}))
G=root(0,{0})
for d in (1,2,3): walk(0,{0},d,(),G)
print("independent size-six certificate totals",dict(stats),"unresolved",unresolved,flush=True)
```
