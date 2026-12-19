```python
from itertools import combinations as C, permutations, product
from collections import Counter, defaultdict
from functools import lru_cache
import time
import networkx as nx
from pysat.solvers import Minisat22

# Audit the four-set premise with *winning robber positions*, not just
# arbitrary private representatives. Any vacancy can move to any other
# in one turn by shifting along a core path. Each winning private vertex
# therefore has winning neighbors in each of the other three colors.
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def U(seq):
    z=0
    for v in seq: z|=v
    return z

def add(A,t):
    n=len(A)
    return [q|((t>>i&1)<<n) for i,q in enumerate(A)]+[t]

def inner(A,S):
    return sum((A[a]>>b&1)<<j for j,(a,b) in enumerate(C(S,2)))

def change(x,p):
    return sum(1<<p[j] for j in bits(x))

T={k:defaultdict(set) for k in (4,5)}
paths=set()
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    A=[sum(1<<j for j in range(6) if abs(p[i]-p[j])==1) for i in range(6)]
    paths.add(inner(A,range(6)))
    for k in T:
        T[k][inner(A,range(k))].add(tuple(A[j]&((1<<k)-1) for j in range(k,6))
                                   +((A[4]>>5&1,) if k==4 else ()))

@lru_cache(None)
def parts(n,S):
    free=((1<<n)-1)^sum(1<<j for j in S)
    s=free; a=1
    while s:
        a|=1<<s
        s=(s-1)&free
    return [a<<sum(1<<S[j] for j in bits(i)) for i in range(1<<len(S))]

class Probe:
    def __init__(self,B,must,prev=None):
        self.B=B; self.must=set(must)
        self.n=n=len(B); full=(1<<n)-1
        valid=sum(1<<t for t in range(1,1<<n) if t&15)
        if prev is not None:
            pmask,psafe,pin=prev
            valid &= pmask|(pmask<<(1<<(n-1)))
        for S in C(range(n),5):
            for t, in T[5][inner(B,S)]: valid&=~parts(n,S)[t]
        self.tr=tr=list(bits(valid))
        index={t:i for i,t in enumerate(tr)}
        nt=len(tr); allT=(1<<nt)-1
        self.rel=rel=[[allT for _ in tr] for _ in (0,1)]
        for S in C(range(n),4):
            pat=T[4][inner(B,S)]
            if pat:
                g=[sum(1<<index[t] for t in bits(a&valid)) for a in parts(n,S)]
                for u,v,e in pat:
                    if g[v]:
                        keep=~g[v]
                        for i in bits(g[u]): rel[e][i]&=keep
        self.hit=hit=[sum(1<<i for i,t in enumerate(tr) if t>>v&1) for v in range(n)]
        cl=[q|1<<v for v,q in enumerate(B)]
        self.top=top=set()
        self.sl=sl=Minisat22()
        for u,v in permutations(range(n),2):
            if not B[u]&~cl[v]: top.add(hit[u]&~hit[v])
        cs=self.cs=list(C(range(n),3)); idx=self.idx={c:i for i,c in enumerate(cs)}
        for a,b,c in cs:
            if cl[a]|cl[b]|cl[c]==full:
                top.add(allT&~(hit[a]|hit[b]|hit[c]))
        for s in top: sl.add_clause([i+1 for i in bits(s)])
        for i,t in enumerate(tr):
            for j in bits(((1<<i)-1)&~(rel[0][i]|rel[1][i])):
                sl.add_clause([-i-1,-j-1])
            demand=set()
            for u in range(n):
                if not t&~cl[u]: demand.add(rel[1][i]&~hit[u])
                if not B[u]&~t: demand.add(rel[0][i]&hit[u])
            for a,b in C(range(n),2):
                if cl[a]|cl[b]|t==full:
                    demand.add(rel[0][i]&~(hit[a]|hit[b]))
            kept=[]
            for z in sorted(demand,key=int.bit_count):
                if z>>i&1 or any(b&z==b for b in kept): continue
                kept.append(z)
                sl.add_clause([-i-1]+[j+1 for j in bits(z)])
        nb=[list(bits(q)) for q in cl]
        moves=self.moves=[{idx[z] for p in product(*(nb[u] for u in c))
                           if (z:=tuple(sorted(p))) in idx} for c in cs]
        closed=self.closed=[a|(b<<n) for a,b in zip(cl,hit)]
        closed.extend(t|((a|1<<i)<<n) for i,(t,a) in enumerate(zip(tr,rel[1])))
        safe=[(full|(allT<<n))&~U(closed[v] for v in c) for c in cs]
        if prev is not None:
            for c,(bank,types) in psafe.items():
                s=bank|(((types>>pin)&1)<<(n-1))
                s|=sum(1<<(n+i) for i,t in enumerate(tr) if types>>(t&((1<<(n-1))-1))&1)
                safe[idx[c]]&=s
        used=set()
        while True:
            if not sl.solve(): self.why='SAT contradiction'; return
            live=0; todo=allT
            while todo:
                b=todo&-todo
                if sl.solve(assumptions=[b.bit_length()]):
                    s=sum(1<<(j-1) for j in sl.get_model() if 0<j<=nt)
                    live|=s; todo&=~s
                else: todo^=b
            safe=[s&(full|(live<<n)) for s in safe]
            while all(safe) and all(safe[idx[c]]>>v&1 for c,v in self.must):
                pred={s:U(closed[v] for v in bits(s)) for s in set(safe)}
                nxt=[]
                for s,js in zip(safe,moves):
                    for j in js:
                        s&=pred[safe[j]]
                        if not s: break
                    nxt.append(s)
                if nxt==safe: break
                safe=nxt
            if not all(safe) or any(not safe[idx[c]]>>v&1 for c,v in self.must):
                self.why='capture'; return
            req={s>>n:None for s in safe if not s&full}
            old=None
            while old!=len(self.must):
                old=len(self.must)
                for c,v in tuple(self.must):
                    for j in moves[idx[c]]:
                        a=safe[j]&closed[v]
                        if not a&full: req[a>>n]=cs[j]
                        elif a.bit_count()==1: self.must.add((cs[j],a.bit_length()-1))
            for s in req: top.add(s)
            ex=set(req)-used
            if not ex: break
            for s in ex: sl.add_clause([i+1 for i in bits(s)])
            used|=ex
        self.why='open'; self.live=live; self.reply=req
        self.rawsup=sum(1<<tr[i] for i in bits(live))
        self.rawsafe={c:(s&full,sum(1<<tr[i] for i in bits(s>>n))) for c,s in zip(cs,safe)}

    def alternatives(self):
        opts=sorted(self.top,key=lambda z:((z&self.live).bit_count(),z))
        best=None
        for z in opts[:18]:
            s=z&self.live
            assert not self.sl.solve(assumptions=[-i-1 for i in bits(s)])
            core=self.sl.get_core()
            for x in core[:]:
                if len(core)<=1: break
                if x in core and not self.sl.solve(assumptions=[y for y in core if y!=x]):
                    core=self.sl.get_core()
            b=sum(1<<(-x-1) for x in core)
            # If minimization removed some types, presence of the remaining
            # types is necessary, but an actual winning reply need not use one
            # of them. Pin its status only when the original list is unchanged.
            c=self.reply.get(z) if b==s else None
            if best is None or (b.bit_count(),c is None)<best[:2]:
                best=b.bit_count(),c is None,b,c
            if best[:2]==(1,False): break
        return best[2:]

pairs=list(C(range(4),2)); budget=time.monotonic()+253
hist=Counter()
for ix,G in enumerate(nx.graph_atlas_g()):
    if len(G)!=4 or not nx.is_connected(G): continue
    D=[sum(1<<j for j in G[i]) for i in range(4)]
    rawautos=[tuple(a[j] for j in range(4)) for a in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
    roots=[]
    for d in range(4):
        syms=[p for p in rawautos if p[d]==d]
        maps=[[pairs.index(tuple(sorted((p[u],p[v])))) for u,v in pairs] for p in syms]
        stars=[]
        for m in range(64):
            if any(not (m>>j&1) for j,p in enumerate(pairs) if d in p): continue
            if min(change(m,p) for p in maps)!=m: continue
            B=D[:]
            for i in range(4): B=add(B,1<<i)
            for j,(u,v) in enumerate(pairs):
                if m>>j&1: B[4+u]|=1<<(4+v); B[4+v]|=1<<(4+u)
            if any(inner(B,s) in paths for s in C(range(8),6)): continue
            a=[p+tuple(4+j for j in p) for p,q in zip(syms,maps) if change(m,q)==m]
            stars.append((m,B,a))
        roots.append((len(stars),d,stars))
    _,d,stars=min(roots,key=lambda a:a[:2])
    must={(tuple(i for i in range(4) if i!=v),4+v) for v in range(4)}
    for m,B,aut in stars:
        H=Probe(B,must)
        ct=Counter(); remaining=[]
        def rec(H,aut,pins,depth):
            ct[depth,H.why]+=1
            if H.why!='open': return
            if depth>=3 or time.monotonic()>budget:
                remaining.append(pins); return
            cover,c=H.alternatives()
            reps={}
            for i in bits(cover):
                t=H.tr[i]
                # A designated winning reply has a cop placement: only use
                # automorphisms preserving it and all previously forced states.
                autos=[p for p in aut if c is None or tuple(sorted(p[v] for v in c))==c]
                reps.setdefault(min(change(t,p) for p in autos),t)
            for t in reps.values():
                if time.monotonic()>budget:
                    remaining.append(pins+(t,)); continue
                n=H.n
                Q=Probe(add(H.B,t),H.must|({(c,n)} if c is not None else set()),
                        (H.rawsup,H.rawsafe,t))
                rec(Q,[p+(n,) for p in autos if change(t,p)==t],pins+(t,),depth+1)
                Q.sl.delete()
        rec(H,aut,(),0); H.sl.delete()
        print(ix,'center',d,'mask',m,dict(ct),'remaining',len(remaining),remaining[:4],flush=True)
        hist['roots']+=1; hist['closed_roots']+=not remaining
    print('center alternatives per d',ix,[k for k,d,s in roots],flush=True)
print('totals',dict(hist))
```
