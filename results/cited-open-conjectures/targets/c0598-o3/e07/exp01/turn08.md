```python
from itertools import combinations as C, permutations, product
from collections import Counter, defaultdict
from functools import lru_cache
from pysat.solvers import Minisat22
import time

# Remaining maximum: a dominating K5, with every pair of private
# vertices of different colors nonadjacent. Use the other core exclusions
# at EVERY connected five-set, including one containing a new vertex.
def bits(a):
    while a:
        b=a&-a
        yield b.bit_length()-1
        a^=b

def un(it):
    z=0
    for a in it: z|=a
    return z

def add(B,t):
    n=len(B)
    return [a|((t>>i&1)<<n) for i,a in enumerate(B)]+[t]

def inner(B,S):
    return sum((B[a]>>b&1)<<j for j,(a,b) in enumerate(C(S,2)))

def components(B,s):
    out=[]
    while s:
        z=s&-s
        while True:
            w=z|(s&un(B[i] for i in bits(z)))
            if w==z: break
            z=w
        out.append(z); s^=z
    return out

T={h:defaultdict(set) for h in (4,5)}
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    for h in (4,5):
        S=range(h)
        key=sum(1<<j for j,(u,v) in enumerate(C(S,2)) if abs(p[u]-p[v])==1)
        vals=tuple(sum(1<<u for u in S if abs(p[u]-p[v])==1) for v in range(h,6))
        T[h][key].add(vals+((int(abs(p[4]-p[5])==1),) if h==4 else ()))

def subgroups(S,hits,allT):
    g=[allT]
    for v in S:
        b=hits[v]
        g=[a&~b for a in g]+[a&b for a in g]
    return g

class Node:
    def __init__(self,B,parent=None,pin=None):
        self.B=B
        self.n=n=len(B); full=(1<<n)-1
        if parent is None:
            raw=[t for t in range(1,1<<n) if t&31]
        else:
            raw=[t|(e<<(n-1)) for e in (0,1) for j,t in enumerate(parent.tr)
                 if parent.live>>j&1 and parent.rel[e][pin]>>j&1]
        priv=[(i,B[i]&31) for i in range(5,n) if (B[i]&31).bit_count()==1]
        raw=[t for t in raw if (t&31).bit_count()>1 or
             all(not(t>>i&1) or (t&31)==p for i,p in priv)]
        def hits_for(tr):
            return [sum(1<<i for i,t in enumerate(tr) if t>>v&1) for v in range(n)]
        hits=hits_for(raw); allT=(1<<len(raw))-1; live=allT
        for S in C(range(n),5):
            if parent and n-1 not in S: continue
            pat=T[5][inner(B,S)]
            if pat:
                g=subgroups(S,hits,allT)
                for (u,) in pat: live&=~g[u]
        self.tr=tr=[raw[i] for i in bits(live)]
        self.index={t:i for i,t in enumerate(tr)}
        self.hits=hits=hits_for(tr); self.nt=nt=len(tr); allT=(1<<nt)-1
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
            pat=T[4][inner(B,S)]
            if pat:
                g=subgroups(S,hits,allT)
                for u,v,e in pat:
                    if g[v]:
                        keep=~g[v]
                        for i in bits(g[u]): rel[e][i]&=keep
        sing=un(hits[d]&~un(hits[j] for j in range(5) if j!=d) for d in range(5))
        for i,t in enumerate(tr):
            if (t&31).bit_count()==1:
                rel[1][i]&=~(sing&~hits[(t&31).bit_length()-1])
        self.rel=rel
        sl=self.sl=Minisat22()
        for i in range(nt):
            for j in bits(((1<<i)-1)&~(rel[0][i]|rel[1][i])):
                sl.add_clause([-i-1,-j-1])
        self.cl=cl=[a|1<<v for v,a in enumerate(B)]
        avoid=[allT]*(1<<n)
        for z in range(1,1<<n):
            b=z&-z
            avoid[z]=avoid[z^b]&~hits[b.bit_length()-1]
        self.top=top=set()
        cond=[set() for _ in tr]
        for u,v in permutations(range(n),2):
            if not B[u]&~cl[v]: top.add(hits[u]&~hits[v])
        for i,t in enumerate(tr):
            for u in range(n):
                if not t&~cl[u]: cond[i].add(rel[1][i]&~hits[u])
                if not B[u]&~t: cond[i].add(rel[0][i]&hits[u])
        for k in range(2,6):
            for S in C(range(n),k):
                z=sum(1<<u for u in S)
                cc=components(B,z)
                dom=un(cl[v] for v in S)
                miss=full^dom
                clique=all(B[v]&z==z^(1<<v) for v in S)
                private=[sum(1<<u for u in bits(full^z) if B[u]&z==1<<v) for v in S]
                wrong=any(un(B[v] for v in bits(l))&r for l,r in C(private,2))
                if not miss:
                    if k==3 or (len(cc)==1 and (k==4 or k==5 and (not clique or wrong))):
                        top.add(avoid[z])
                    if k==5 and clique and not wrong:
                        for j,W in enumerate(private):
                            if not W:
                                forbid=(z^(1<<S[j]))|un(private[d] for d in range(k) if d!=j)
                                top.add(avoid[z]|(hits[S[j]]&avoid[forbid]))
                        for i,t in enumerate(tr):
                            p=t&z
                            if p.bit_count()==1:
                                d=S.index(p.bit_length()-1)
                                if t&un(private[j] for j in range(k) if j!=d):
                                    cond[i].add(avoid[z]&rel[0][i] if not p else avoid[z])
                                    # Escape may see the pinned private vertex since it is outside S.
                if k==5: continue
                for i,t in enumerate(tr):
                    if miss&~t: continue
                    if k==2 or (all(t&a for a in cc) and
                        (k==3 or not clique or t&z!=z)):
                        cond[i].add(rel[0][i]&avoid[z])
                    elif k==4 and clique and t&z==z:
                        # S plus the representative is a clique. A bank
                        # private for its fifth color sees only that representative.
                        parts=[w&~t for w in private]+[miss&t]
                        if any(un(B[v] for v in bits(l))&r for l,r in C(parts,2)):
                            cond[i].add(rel[0][i]&avoid[z])
        for s in top: sl.add_clause([i+1 for i in bits(s)])
        for i,ds in enumerate(cond):
            keep=[]
            for s in sorted(ds,key=int.bit_count):
                if s>>i&1 or any(b&s==b for b in keep): continue
                keep.append(s)
                sl.add_clause([-i-1]+[j+1 for j in bits(s)])
        self.cs=cs=list(C(range(n),3)); self.idx=idx={c:i for i,c in enumerate(cs)}
        self.moves=[{idx[z] for p in product(*(bits(cl[u]) for u in c))
                     if (z:=tuple(sorted(p))) in idx} for c in cs]
        self.closed=[q|(a<<n) for q,a in zip(cl,hits)]
        self.closed.extend(t|((a|1<<i)<<n) for i,(t,a) in enumerate(zip(tr,rel[1])))
        self.safe=[(full|(allT<<n))&~un(self.closed[v] for v in c) for c in cs]
        self.why=''
        self.refresh()
    def refresh(self):
        sl=self.sl; nt=self.nt; full=(1<<self.n)-1
        used=set()
        while True:
            if not sl.solve():
                self.live=0; self.why='UNSAT'
                return False
            todo=(1<<nt)-1; live=0
            while todo:
                b=todo&-todo
                if sl.solve(assumptions=[b.bit_length()]):
                    s=sum(1<<(x-1) for x in sl.get_model() if 0<x<=nt)
                    live|=s; todo&=~s
                else: todo^=b
            self.live=live
            safe=[s&(full|(live<<self.n)) for s in self.safe]
            while all(safe):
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
            if not all(safe):
                self.why='capture'
                return False
            req={s>>self.n for s in safe if not s&full}
            self.top.update(req)
            extra=req-used
            if not extra:
                self.why='open'
                return True
            used|=extra
            for s in extra: sl.add_clause([i+1 for i in bits(s)])
    def branch(self):
        lists=sorted({m&self.live for m in self.top},key=lambda m:(m.bit_count(),m))
        best=lists[0]
        if best.bit_count()<=1: return best
        for m in lists[:24]:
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

def pm(t,p):
    return sum(1<<p[i] for i in bits(t))
def orbitreps(node,mask,autos):
    out={}
    for i in bits(mask):
        t=node.tr[i]
        key=min(pm(t,p) for p in autos)
        out.setdefault(key,i)
    return list(out.values())
def child(R,i):
    return Node(add(R.B,R.tr[i]),R,i)

D=[31^(1<<d) for d in range(5)]
for d in range(5): D=add(D,1<<d)
root=Node(D)
autos=[p+tuple(5+u for u in p) for p in permutations(range(5))]
start=time.monotonic()
print('root',root.why,root.nt,root.live.bit_count(),flush=True)
if root.why=='open':
    b=root.branch()
    reps=orbitreps(root,b,autos)
    print('required traces',b.bit_count(),'orbits',len(reps),flush=True)
    jobs=[]
    for i in reps:
        h=child(root,i)
        t=root.tr[i]
        if h.why=='open':
            a=[p+(10,) for p in autos if pm(t,p)==t]
            b=h.branch(); second=orbitreps(h,b,a)
            jobs.append((i,h,second))
            print('first',t,h.why,'supported',h.live.bit_count(),'required',b.bit_count(),
                  'orbits',len(second),flush=True)
        else:
            print('first',t,h.why,flush=True)
            h.dispose()
    for i,h,second in sorted(jobs,key=lambda z:len(z[2])):
        ct=Counter(); survivors=[]
        for j in second:
            if time.monotonic()-start>252: break
            g=child(h,j)
            ct[g.why]+=1
            if g.why=='open':
                survivors.append((h.tr[j],g.live.bit_count(),g.branch().bit_count()))
            g.dispose()
        print('second',root.tr[i],dict(ct),'of',len(second),
              'survivors (trace,supported,next cover)',survivors[:8],flush=True)
        h.dispose()
        if time.monotonic()-start>252: break
root.dispose()
```
