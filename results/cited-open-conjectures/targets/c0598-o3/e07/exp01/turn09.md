```python
from itertools import combinations as C, permutations, product
from collections import defaultdict, Counter
from functools import lru_cache
import time
from pysat.solvers import Minisat22

# Normalize the last case before pinning further. For ANY private vertex p_i,
# suppose it sees x missing d_i, with |N_D(x)|=2 or 3. For each j != i
# the connected nonclique (D-d_j)+x cannot dominate: choose a private p_j
# missing x. These p_j together with p_i give exactly mask 515 or 519
# up to permutation. Both were closed in turn 8. Therefore every such
# neighbor of p_i must have D-trace D-{i} (different private colors are
# anticomplete). A private robber cannot survive a move vacating two other
# colors. Hence an unrestricted evader on D must use doubletons, and from
# each surviving doubleton it needs a surviving neighbor of EVERY other
# doubleton color. Pin two disjoint colors 01,23 joined by such an edge.
# Choose one private of each color missing both vertices: outside a
# doubleton's colors this is automatic; inside use the nonclique exchange.
def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s^=b

def un(it):
    v=0
    for z in it: v|=z
    return v

def add(A,t):
    n=len(A)
    return [v|((t>>i&1)<<n) for i,v in enumerate(A)]+[t]

def inner(A,S):
    return sum((A[u]>>v&1)<<j for j,(u,v) in enumerate(C(S,2)))

def privbad(p,t):
    return p.bit_count()==1 and not p&t and t!=(31^p)

def comps(A,s):
    out=[]
    while s:
        z=s&-s
        while True:
            w=z|(s&un(A[u] for u in bits(z)))
            if w==z: break
            z=w
        out.append(z); s^=z
    return out

TM={k:defaultdict(set) for k in (4,5)}
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    for k in TM:
        key=sum(1<<j for j,(a,b) in enumerate(C(range(k),2)) if abs(p[a]-p[b])==1)
        vals=tuple(sum(1<<a for a in range(k) if abs(p[a]-p[b])==1) for b in range(k,6))
        TM[k][key].add(vals+((int(abs(p[4]-p[5])==1),) if k==4 else ()))

def project(S,hits,allT):
    g=[allT]
    for v in S:
        b=hits[v]
        g=[a&~b for a in g]+[a&b for a in g]
    return g

def countpath(A,k):
    def go(v,m,d):
        return 1 if d==1 else sum(go(w,m&~A[v],d-1) for w in bits(A[v]&m))
    return sum(go(v,((1<<len(A))-1)^(1<<v),k) for v in range(len(A)))//2

class Test:
    def __init__(self,B,forced,parent=None,pin=None):
        self.B=B; self.forced=forced
        n=self.n=len(B); full=(1<<n)-1
        if parent is None:
            raw=range(1,1<<n)
        else:
            raw=[t|(e<<(n-1)) for e in (0,1) for i,t in enumerate(parent.tr)
                 if parent.live>>i&1 and parent.rel[e][pin]>>i&1]
        raw=[t for t in raw if t&31 and not any(
            t>>i&1 and (privbad(t&31,B[i]&31) or privbad(B[i]&31,t&31))
            for i in range(5,n))]
        def mkhits(tr):
            return [sum(1<<i for i,t in enumerate(tr) if t>>v&1) for v in range(n)]
        allT=(1<<len(raw))-1; live=allT; hits=mkhits(raw)
        for S in C(range(n),5):
            if parent and n-1 not in S: continue
            pat=TM[5][inner(B,S)]
            if pat:
                g=project(S,hits,allT)
                for (u,) in pat: live&=~g[u]
        self.tr=tr=[raw[i] for i in bits(live)]
        self.index={t:i for i,t in enumerate(tr)}
        nt=self.nt=len(tr); hits=self.hits=mkhits(tr); allT=(1<<nt)-1
        rel=[[allT for t in tr] for _ in (0,1)]
        if parent:
            old=[parent.index[t&((1<<(n-1))-1)] for t in tr]
            copies=[0]*parent.nt
            for i,j in enumerate(old): copies[j]|=1<<i
            for e in (0,1):
                cache={}
                for i,j in enumerate(old):
                    v=parent.rel[e][j]
                    if v not in cache: cache[v]=un(copies[k] for k in bits(parent.live&~v))
                    rel[e][i]&=~cache[v]
        for S in C(range(n),4):
            if parent and n-1 not in S: continue
            pat=TM[4][inner(B,S)]
            if pat:
                g=project(S,hits,allT)
                for u,v,e in pat:
                    if g[v]:
                        keep=~g[v]
                        for i in bits(g[u]): rel[e][i]&=keep
        color=defaultdict(int)
        for i,t in enumerate(tr): color[t&31]|=1<<i
        self.color=color
        for t,g in list(color.items()):
            no=un(h for u,h in color.items() if privbad(t,u) or privbad(u,t))
            for i in bits(g): rel[1][i]&=~no
        self.rel=rel
        sl=self.sl=Minisat22()
        for i in range(nt):
            for j in bits(((1<<i)-1)&~(rel[0][i]|rel[1][i])):
                sl.add_clause([-i-1,-j-1])
        self.cl=cl=[a|1<<v for v,a in enumerate(B)]
        avoid=[allT]*(1<<n)
        for z in range(1,1<<n):
            b=z&-z; avoid[z]=avoid[z^b]&~hits[b.bit_length()-1]
        self.top=top=set()
        ds=[set() for _ in tr]
        for u,v in permutations(range(n),2):
            if not B[u]&~cl[v]: top.add(hits[u]&~hits[v])
        for i,t in enumerate(tr):
            for u in range(n):
                if not t&~cl[u]: ds[i].add(rel[1][i]&~hits[u])
                if not B[u]&~t: ds[i].add(rel[0][i]&hits[u])
        for k in (2,3,4,5):
            for S in C(range(n),k):
                z=sum(1<<v for v in S); miss=full&~un(cl[u] for u in S)
                cc=comps(B,z)
                clique=all(B[v]&z==z^(1<<v) for v in S)
                if k==5:
                    if miss or len(cc)!=1: continue
                    if not clique:
                        top.add(avoid[z]); continue
                    # Exact analog of the normalized private-neighbor rule
                    # for this alternative clique, conditional on domination.
                    other=list(bits(full^z))
                    wrong=any(B[u]>>v&1 and ((B[u]&z).bit_count()==1 and
                        not B[u]&B[v]&z and (B[v]&z)!=(z^(B[u]&z)))
                        for u,v in permutations(other,2))
                    if wrong:
                        top.add(avoid[z]); continue
                    for i,t in enumerate(tr):
                        p=t&z
                        if any(t>>u&1 and not (p&B[u]) and
                               ((p.bit_count()==1 and B[u]&z!=z^p) or
                                ((B[u]&z).bit_count()==1 and p!=z^(B[u]&z)))
                               for u in other):
                            ds[i].add(avoid[z])
                    continue
                if not miss and (k==3 or k==4 and len(cc)==1): top.add(avoid[z])
                for i,t in enumerate(tr):
                    if miss&~t: continue
                    if k==2 or (all(t&a for a in cc) and
                                (k==3 or not clique or t&z!=z)):
                        ds[i].add(rel[0][i]&avoid[z])
        for z in top: sl.add_clause([i+1 for i in bits(z)])
        for i,ls in enumerate(ds):
            keep=[]
            for s in sorted(ls,key=int.bit_count):
                if s>>i&1 or any(b&s==b for b in keep): continue
                keep.append(s)
                sl.add_clause([-i-1]+[j+1 for j in bits(s)])
        self.cs=cs=list(C(range(n),3)); self.idx=idx={c:i for i,c in enumerate(cs)}
        nb=[list(bits(q)) for q in cl]
        self.moves=[{idx[z] for p in product(*(nb[v] for v in c))
                     if (z:=tuple(sorted(p))) in idx} for c in cs]
        self.closed=[q|(a<<n) for q,a in zip(cl,hits)]
        self.closed.extend(t|((a|1<<i)<<n) for i,(t,a) in enumerate(zip(tr,rel[1])))
        self.safe=[(full|(allT<<n))&~un(self.closed[v] for v in c) for c in cs]
        self.Drows={}
        for c in C(range(5),3):
            p=31^sum(1<<v for v in c); h=idx[c]; self.Drows[p]=h
            self.safe[h]&=(color[p]<<n)|sum(1<<i for i in range(5,n) if B[i]&31==p)
        self.must={(self.Drows[B[v]&31],v) for v in forced}
        self.why=''
        self.refresh()

    def refresh(self):
        n=self.n; full=(1<<n)-1; nt=self.nt; sl=self.sl
        seen=set()
        while True:
            if not sl.solve(): self.why='UNSAT'; return
            todo=(1<<nt)-1; live=0
            while todo:
                b=todo&-todo
                if sl.solve(assumptions=[b.bit_length()]):
                    s=sum(1<<(x-1) for x in sl.get_model() if 0<x<=nt)
                    live|=s; todo&=~s
                else: todo^=b
            self.live=live
            safe=[s&(full|(live<<n)) for s in self.safe]
            while all(safe) and all(safe[h]>>v&1 for h,v in self.must):
                pre={s:un(self.closed[v] for v in bits(s)) for s in set(safe)}
                new=[]
                for s,js in zip(safe,self.moves):
                    for j in js:
                        s&=pre[safe[j]]
                        if not s: break
                    new.append(s)
                if new==safe: break
                safe=new
            self.safe=safe
            if not all(safe) or any(not safe[h]>>v&1 for h,v in self.must):
                self.why='pinned capture'; return
            required={s>>n for s in safe if not s&full}
            old=None
            while old!=len(self.must):
                old=len(self.must)
                for h,v in tuple(self.must):
                    for j in self.moves[h]:
                        a=self.closed[v]&safe[j]
                        if not a&full: required.add(a>>n)
                        elif a.bit_count()==1: self.must.add((j,a.bit_length()-1))
            self.top.update(required)
            extra=required-seen
            if not extra:
                self.why='open'; return
            seen|=extra
            for s in extra: sl.add_clause([i+1 for i in bits(s)])

    def cover(self):
        lists=sorted({m&self.live for m in self.top},key=lambda m:(m.bit_count(),m))
        best=lists[0]
        for m in lists[:32]:
            if best.bit_count()<=1: break
            assert not self.sl.solve(assumptions=[-i-1 for i in bits(m)])
            a=self.sl.get_core()
            for v in a[:]:
                if len(a)<=1: break
                alt=[i for i in a if i!=v]
                if not self.sl.solve(assumptions=alt): a=self.sl.get_core()
            s=sum(1<<(-i-1) for i in a)
            if s.bit_count()<best.bit_count(): best=s
        return best
    def dispose(self): self.sl.delete()

B=[31^(1<<d) for d in range(5)]
for d in range(5): B=add(B,1<<d)
B=add(add(B,3),12|(1<<10))
assert countpath(B,6)==0
start=time.monotonic()
R=Test(B,[10,11])
print('normalized disjoint doubletons',R.why,'palette',R.nt,
      'time',round(time.monotonic()-start,1),flush=True)

def pm(t,p): return sum(1<<p[j] for j in bits(t))
def orbitreps(R,cover,autos):
    reps={}
    for i in bits(cover): reps.setdefault(min(pm(R.tr[i],p) for p in autos),i)
    return list(reps.values())
if R.why=='open':
    autos=[]
    for p in permutations(range(5)):
        if {pm(3,p),pm(12,p)}!={3,12}: continue
        autos.append(p+tuple(5+j for j in p)+((10,11) if pm(3,p)==3 else (11,10)))
    cover=R.cover()
    reps=orbitreps(R,cover,autos)
    print('supported',R.live.bit_count(),'must states',len(R.must),'minimum cover',
          cover.bit_count(),'orbits',len(reps),[R.tr[i] for i in reps][:35],flush=True)
    leaves=[]
    for i in reps:
        if time.monotonic()-start>244: break
        t=R.tr[i]; H=Test(add(B,t),R.forced,R,i)
        if H.why=='open':
            a=[p+(12,) for p in autos if pm(t,p)==t]
            s=H.cover(); sub=orbitreps(H,s,a)
            leaves.append((i,H,sub))
            print('pinned',t,H.why,'supported',H.live.bit_count(),'next',s.bit_count(),len(sub),flush=True)
        else:
            print('pinned',t,H.why,flush=True)
            H.dispose()
    for i,H,sub in sorted(leaves,key=lambda a:len(a[2])):
        ct=Counter(); rem=[]
        for j in sub:
            if time.monotonic()-start>247: break
            G=Test(add(H.B,H.tr[j]),H.forced,H,j)
            ct[G.why]+=1
            if G.why=='open': rem.append((H.tr[j],G.cover().bit_count()))
            G.dispose()
        print('depth 2',R.tr[i],dict(ct),'of',len(sub),'remaining',rem[:12],flush=True)
        H.dispose()
        if time.monotonic()-start>247: break
R.dispose()
```
