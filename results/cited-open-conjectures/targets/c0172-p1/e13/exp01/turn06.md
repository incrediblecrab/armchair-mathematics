```python
from itertools import permutations, product, combinations
from functools import lru_cache
from collections import Counter
import networkx as nx
import numpy as np
import time

start_time=time.monotonic()
K=4  # independent interior-vertex budget for EACH nontriangular bounded face
pc=np.array([i.bit_count() for i in range(16)],np.uint8)

def edge(a,b): return (min(a,b),max(a,b))
def cycle(f): return min(s[i:]+s[:i] for s in (f,f[::-1]) for i in range(len(f)))

def places(g):
    ro=[]
    for v in range(len(g)):
        ns=sorted(g[v])
        ro.append([(ns[0],)+p for p in permutations(ns[1:])])
    v=next(i for i,r in enumerate(ro) if len(r)>1)
    ro[v]=[r for r in ro[v] if r[1]<r[-1]]
    out=set()
    for rot in product(*ro):
        nxt={(a,v):(v,r[(j+1)%len(r)]) for v,r in enumerate(rot) for j,a in enumerate(r)}
        fs=[]
        while nxt:
            d=s=next(iter(nxt)); walk=[]
            while True:
                walk.append(d[0]); d=nxt.pop(d)
                if d==s: break
            fs.append(tuple(walk))
        if len(fs)!=2-len(g)+g.number_of_edges(): continue
        for i,f in enumerate(fs):
            others=fs[:i]+fs[i+1:]
            if all(len(h)==len(set(h)) and len(h)>=3 for h in others):
                out.add((cycle(f),tuple(sorted(map(cycle,others)))))
    return sorted(out)

@lru_cache(None)
def disks(k,t):
    # Peel the triangle at the root edge. When its tip is new, deleting
    # the root exposes a (k+1)-gon; the old root cannot also be its chord.
    if k==2: return ((),) if not t else ()
    out=[]
    for j in range(1,k-1):
        split=([(0,j)] if j>1 else [])+([(j,k-1)] if j<k-2 else [])
        for s in range(t+1):
            A=tuple(range(j+1))+tuple(range(k,k+s))
            B=tuple(range(j,k))+tuple(range(k+s,k+t))
            for a in disks(j+1,s):
                ea=[edge(A[x],A[y]) for x,y in a]
                for b in disks(k-j,t-s):
                    out.append(tuple(sorted(split+ea+[edge(B[x],B[y]) for x,y in b])))
    if t:
        for d in disks(k+1,t-1):
            if (0,k-1) not in d:
                out.append(tuple(sorted(d+((0,k),(k-1,k)))))
    return tuple(out)

def pack(a): return int.from_bytes(np.packbits(a,bitorder='little').tobytes(),'little')

@lru_cache(None)
def inner(t):
    # Bit j retains the joint colors of ALL t internal vertices in lift j.
    N=4**t; L=(N+63)//64
    colors=(np.arange(N)[:,None]>>(2*np.arange(t)))&3
    vals=np.ones((1<<t,N),np.uint8)*0
    for m in range(1,1<<t):
        b=m&-m
        vals[m]=vals[m^b] | (1<<colors[:,b.bit_length()-1])
    table=np.zeros((4,16,1<<t,L),np.uint64)
    for d in (0,1,2,3):
        for a in range(16):
            raw=np.packbits(pc[a|vals]>=d,axis=1,bitorder='little')
            padded=np.zeros((1<<t,8*L),np.uint8)
            padded[:,:raw.shape[1]]=raw
            table[d,a]=padded.view('<u8')
    return table

class Face:
    def __init__(self,f,base):
        k=len(f); self.f=f; self.groups=[]; self.ch=[]; self.offset=[0]
        self.spec=[]
        for t in range(K+1):
            aa=[]; ii=[]; deg=[]; rr=[]
            for disk in disks(k,t):
                if any(j<k and base[f[i]]>>f[j]&1 for i,j in disk): continue
                nbr=[0]*(k+t); chords=0
                for i,j in disk:
                    nbr[i]|=1<<j; nbr[j]|=1<<i
                    if j<k:
                        a,b=edge(f[i],f[j]); chords |= 1<<(7*a+b)
                aa.append([m&((1<<k)-1) for m in nbr])
                ii.append([m>>k for m in nbr])
                deg.append([min(3,base[v].bit_count()+nbr[h].bit_count()) for h,v in enumerate(f)])
                rr.append(chords); self.spec.append((t,disk))
            self.ch.extend(rr)
            self.groups.append((t,np.array(aa,dtype=np.int32).reshape(-1,k+t),
                np.array(ii,dtype=np.int32).reshape(-1,k+t),np.array(deg,dtype=np.uint8).reshape(-1,k)))
            self.offset.append(len(self.ch))
        self.classes={}
        for i,m in enumerate(self.ch): self.classes.setdefault(m,[]).append(i)

    def supports(self,w,old,dem,subsets):
        # The same interior-assignment bits are intersected at every assigned
        # corner: distinct corners cannot borrow incompatible center colors.
        k=len(self.f)
        bc=np.zeros(1<<k,np.uint8)
        for m in range(1,1<<k):
            b=m&-m; bc[m]=bc[m^b] | 1<<w[self.f[b.bit_length()-1]]
        pieces={s:[] for s in subsets}
        for t,aa,ii,degs in self.groups:
            if not len(aa): continue
            tab=inner(t); bw=bc[aa]
            full=np.broadcast_to(tab[0,0,0],(len(aa),tab.shape[-1])).copy()
            for h in range(k,k+t): full &= tab[3,bw[:,h],ii[:,h]]
            req={}
            for s in subsets:
                bits=full.copy()
                for v in s:
                    if v not in self.f:
                        bits[:]=0; break
                    if v not in req:
                        h=self.f.index(v)
                        req[v]=tab[dem[v],bw[:,h]|old[v],ii[:,h]]
                    bits &= req[v]
                pieces[s].append(np.any(bits!=0,axis=1))
        return {s:np.concatenate(p) for s,p in pieces.items()}

class NoFace:
    f=(); ch=[0]; spec=[(0,())]; classes={0:[0]}
    def supports(self,w,old,dem,subsets):
        return {s:np.array([not s]) for s in subsets}

def exact_one(g,faces,ix):
    from pysat.solvers import Solver
    G=g.copy(); extra=[]
    for f,i in zip(faces,ix):
        t,disk=f.spec[i]; lab=f.f+tuple(range(len(G),len(G)+t))
        G.add_nodes_from(lab)
        for a,b in disk:
            x,y=lab[a],lab[b]; assert not G.has_edge(x,y)
            G.add_edge(x,y); extra.append(edge(x,y))
    with Solver(name='g3') as S:
        X=lambda v,c:4*v+c+1
        for v in G:
            S.add_clause([X(v,c) for c in range(4)])
            for a,b in combinations(range(4),2): S.add_clause([-X(v,a),-X(v,b)])
            for forbidden in combinations(range(4),min(3,len(G[v]))-1):
                S.add_clause([X(u,c) for u in G[v] for c in range(4) if c not in forbidden])
        if not S.solve(): return None,extra
        model=set(x for x in S.get_model() if x>0)
        w=tuple(next(c for c in range(4) if X(v,c) in model) for v in range(len(G)))
        assert all(len({w[u] for u in G[v]})>=min(3,len(G[v])) for v in G)
        return w,extra

words=[(0,)]
for _ in range(6): words=[w+(c,) for w in words for c in range(min(4,max(w)+2))]
assert len(words)==715
for code in (b"FxeHo",b"Ffwhg"):
    g=nx.from_graph6_bytes(code)
    base=[sum(1<<u for u in g[v]) for v in range(7)]
    old_by_word={w:tuple(sum(1<<c for c in {w[u] for u in g[v]}) for v in range(7)) for w in words}
    cache={}; stats=Counter(); hardest=None
    for outer,bounded in sorted(places(g),key=lambda p:(len(p[0])==3,p)):
        holes=sorted((f for f in bounded if len(f)>3),key=len)
        assert 1<=len(holes)<=2
        for f in holes:
            if f not in cache: cache[f]=Face(f,base)
        A=cache[holes[0]]
        B=cache[holes[1]] if len(holes)>1 else NoFace()
        nb=len(B.ch)
        allowed={}
        for m in A.classes:
            allowed[m]=pack(np.array([not (m&h) for h in B.ch],bool))
        pending=[allowed[m] for m in A.ch]
        legal=sum(v.bit_count()*len(A.classes[m]) for m,v in allowed.items())
        big=sum(sum((allowed[m]>>B.offset[max(0,7-t)]).bit_count()
                    if max(0,7-t)<=K and isinstance(B,Face) else 0
                    for m in A.ch[A.offset[t]:A.offset[t+1]]) for t in range(K+1))
        # big counts assembled orders >13. Only two-hole placements contribute.
        demand=[min(3,len(g[v])+int(any(v in f for f in holes))) for v in range(7)]
        menu=[]
        for w,old in old_by_word.items():
            bad=tuple(v for v in range(7) if old[v].bit_count()<demand[v])
            if any(not any(v in f for f in holes) for v in bad): continue
            mono=sum(w[x]==w[y] for f in holes for x,y in zip(f,f[1:]+f[:1]))
            menu.append((len(bad),mono,-len(set(w)),w,bad))
        used=0
        for _,_,_,w,bad in sorted(menu):
            allocations=[]
            for take in range(1<<len(bad)):
                a=tuple(v for i,v in enumerate(bad) if take>>i&1)
                b=tuple(v for i,v in enumerate(bad) if not take>>i&1)
                if all(v in A.f for v in a) and all(v in B.f for v in b): allocations.append((a,b))
            if not allocations: continue
            ap=A.supports(w,old_by_word[w],demand,{a for a,b in allocations})
            bp=B.supports(w,old_by_word[w],demand,{b for a,b in allocations})
            changed=False
            for a,b in allocations:
                block=pack(bp[b])
                if not block: continue
                memo={0:0}
                for i in np.flatnonzero(ap[a]):
                    p=pending[i]
                    if p not in memo: memo[p]=p&~block
                    q=memo[p]; changed|=q!=p; pending[i]=q
            if changed: used+=1
            if not any(pending): break
        left=sum(p.bit_count() for p in pending)
        satcalls=0
        for i,p in enumerate(pending):
            while p:
                bit=p&-p; j=bit.bit_length()-1; p^=bit
                w,extra=exact_one(g,(A,B),(i,j)); satcalls+=1
                if w is None:
                    print("ZERO independent one-hot SAT; core",code,"outer",outer,
                          "bounded",bounded,"extra edges",extra,flush=True)
                    raise SystemExit
        stats['placements']+=1; stats['legal']+=legal; stats['orders>13']+=big
        stats['exact SAT fallback']+=satcalls; stats['rectangle words']+=used
        if hardest is None or (left,used)>hardest[:2]:
            hardest=(left,used,outer,holes,legal,big)
        if time.monotonic()-start_time>245:
            print("partial",code,dict(stats),"hardest",hardest,flush=True)
            raise SystemExit
    print("core",code,"per-hole budget",K,"counts",dict(stats),
          "hardest (fallback,words,outer,holes,legal,orders>13)",hardest,
          "elapsed",round(time.monotonic()-start_time,2),flush=True)
```
