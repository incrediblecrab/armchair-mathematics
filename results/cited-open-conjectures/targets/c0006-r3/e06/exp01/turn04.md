```python
from itertools import combinations
from functools import lru_cache
import hashlib, threading, time, shutil
import numpy as np
from pysat.solvers import Cadical195, Minisat22

N=25
V=range(N)
pairs=list(combinations(V,2))
def edge(i,j): return (i,j) if i<j else (j,i)

def tables():
    tab={}
    for q in (14,13,12):
        W=np.array([w for w in range(1<<q) if max(w.bit_count(),q-w.bit_count())<=7],dtype=np.uint16)
        O=[((W>>i)&1).astype(bool) for i in range(q)]
        for c in range(q+1):
            order=list(range(c,q))+list(range(c))
            one=np.ones(len(W),dtype=np.int8)
            L,R=[one]*q,[one]*q
            bad=np.zeros(len(W),dtype=bool)
            for d in range(1,q):
                ll,rr=[],[]
                for i in range(q-d):
                    a,b=sorted((order[i],order[i+d]))
                    blue=~(O[a] & ~O[b])
                    ll.append(np.maximum(L[i],blue*(1+R[i+1])))
                    rr.append(np.maximum(R[i+1],blue*(1+L[i])))
                    bad |= ll[-1]>=8
                L,R=ll,rr
            tab[q,c]=tuple(map(int,W[~bad]))
    return tab

class Base:
    def __init__(self):
        self.nv=1
        self.C=[[1]]
        self.cache={}
        self.B={e:self.new() for e in pairs}
        self.A={(v,w):self.new() for v in V for w in V if w!=v}
        self.lines={}
        for op in "TRLB":
            g={}
            for e in sorted(pairs,reverse=op in "RB"):
                g.setdefault(e[1] if op in "TB" else e[0],[]).append(e)
            self.lines[op]=list(g.values())

    def new(self):
        self.nv+=1
        return self.nv

    def c(self,*l):
        if 1 not in l: self.C.append([x for x in l if x!=-1])

    def both(self,a,b):
        if -1 in (a,b) or a==-b: return -1
        if a==1 or a==b: return b
        if b==1: return a
        k=(a,b) if a<b else (b,a)
        if k not in self.cache:
            z=self.cache[k]=self.new()
            self.C.extend(([-z,a],[-z,b],[z,-a,-b]))
        return self.cache[k]

    def either(self,a,b): return -self.both(-a,-b)
    def advance(self,h,x): return [1]+[self.either(h[k],self.both(x,h[k-1])) for k in range(1,len(h))]
    def count(self,X,k):
        h=[1]+[-1]*k
        for x in X: h=self.advance(h,x)
        return h

    def step(self,S,op,dp=False):
        child,hit={},[]
        for line in self.lines[op]:
            h=-1
            for e in line:
                old=S.get(e,-1)
                z=self.both(self.B[e] if dp else old,h)
                if z!=-1: child[e]=z
                h=self.either(h,old)
            if h!=-1: hit.append(h)
        return child,hit

    def build(self,m,tab):
        B=lambda i,j:self.B[edge(i,j)]
        A=self.A
        D=m-125
        for a,b,c,d in combinations(V,4): self.c(B(a,b),B(b,c),B(c,d),B(a,d))
        P=self.B
        for op in "TRTRTR": P=self.step(P,op,True)[0]
        for x in P.values(): self.c(-x)
        budget=129-m
        def rec(S,o,i,h):
            if o+i==6:
                for x in S.values(): self.c(-x)
                self.c(h[-1])
                return
            for op,p,q in (("TR"[o%2],o+1,i),("LB"[i%2],o,i+1)):
                child,hit=self.step(S,op)
                assert len(hit)==24-o-i
                hh=h
                for z in hit:
                    self.c(z,-hh[-1])
                    if budget: hh=self.advance(hh,-z)
                rec(child,p,q,hh)
        rec(self.B,0,0,[1]+[-1]*budget)

        # Free-arc choice for EVERY pair, including blue pairs. Two red
        # detours on opposite arcs would themselves form a red MC4.
        F={}
        for (i,j),b in self.B.items():
            f=self.new()
            F[i,j],F[j,i]=f,-f
            for v,w in ((i,j),(j,i)):
                x=A[v,w]
                self.c(-x,-b)
                self.c(-x,F[v,w])
                self.c(x,b,-F[v,w])
                for t in range(1,(w-v)%N):
                    k=(v+t)%N
                    self.c(-F[v,w],B(v,k),B(k,w))

        redprefix={}
        redsuffix={}
        classes={}
        ex={}
        deficits=[[],[]]
        for v in V:
            order=[(v+t)%N for t in range(1,N)]
            for side in (0,1):
                arcs=[A[v,j] if side==0 else A[j,v] for j in order]
                for a,b in combinations(range(24),2):
                    self.c(-arcs[a],-arcs[b],B(order[a],order[b]))
                h=self.count(arcs,8)
                self.c(-h[8])
                classes[v,side]=h
                deficits[side].extend(-h[k] for k in range(1,8))

            h=[1]+[-1]*15
            cut=h if v==24 else None
            bits=[self.new() for _ in range(14)]
            for j in order:
                redprefix[v,j]=h
                for k in range(14):
                    if h[k]==-1: break
                    self.c(-h[k],h[k+1],-A[v,j],bits[k])
                    self.c(-h[k],h[k+1],-A[j,v],-bits[k])
                h=self.advance(h,-B(v,j))
                if j==24: cut=h
            self.c(-h[15])
            ex[v]=[1]+[-h[k] for k in range(14,max(-1,14-2*D),-1)]
            @lru_cache(None)
            def trie(k,q,words):
                if not words: return -1
                if len(words)==1<<(q-k): return 1
                lo=trie(k+1,q,tuple(w>>1 for w in words if not w&1))
                hi=trie(k+1,q,tuple(w>>1 for w in words if w&1))
                if lo==hi: return lo
                return self.either(self.both(-bits[k],lo),self.both(bits[k],hi))
            for q in (14,13,12):
                g=self.both(h[q],-h[q+1])
                cuts=range(max(0,q-v),min(q,24-v)+1)
                words=tuple(sorted(set().union(*(tab[q,c] for c in cuts))))
                self.c(-g,trie(0,q,words))
                for c in cuts: self.c(-g,-cut[c],cut[c+1],trie(0,q,tab[q,c]))
            trie.cache_clear()
            h=[1]+[-1]*15
            for j in reversed(order):
                redsuffix[v,j]=h
                h=self.advance(h,-B(v,j))
        for seq in deficits:
            h=self.count(seq,D+1)
            self.c(h[D]); self.c(-h[D+1])
        h=self.count([x for row in ex.values() for x in row[1:]],2*D+1)
        self.c(h[2*D]); self.c(-h[2*D+1])
        for (v,w),f in F.items():
            # In a detour-free arc, the interior red-neighbour sets at
            # its ends are disjoint, not merely individually bounded.
            size=(w-v)%N-1
            p=redprefix[v,w]; q=redsuffix[w,v]
            for k in range(max(1,size+1-14),min(size,14)+1):
                self.c(-f,-p[k],-q[size+1-k])

        # Suppose x,y belong to one red-orientation clique of pivot v,
        # in that clockwise order after v. On the x..y arc every vertex
        # outside this clique costs a blue incidence at x or y: v is a
        # red common neighbour on the opposite arc. A clique of size q
        # already costs q-1 blue incidences at EACH endpoint.
        # Thus (#nonmembers in open arc) <= 22-2q+excess(x)+excess(y).
        for v in V:
            order=[(v+t)%N for t in range(1,N)]
            for side in (0,1):
                arcs=[A[v,j] if side==0 else A[j,v] for j in order]
                for a,x in enumerate(order):
                    h=[1]+[-1]*19
                    for b in range(a+1,24):
                        y=order[b]
                        if b-a>=10:
                            for q in (7,6):
                                fixed=22-2*q
                                for need in range(1,min(2*D+1,b-a-1-fixed,18-fixed)+1):
                                    core=(-arcs[a],-arcs[b],-classes[v,side][q],-h[fixed+need])
                                    for u in range(need):
                                        self.c(*core,
                                               ex[x][u+1] if u+1<=2*D else -1,
                                               ex[y][need-u] if need-u<=2*D else -1)
                        h=self.advance(h,-arcs[b])

def check(C,proof):
    with Minisat22() as ck:
        for c in C:
            if not ck.add_clause(c,no_return=False): return 0
        count=0
        for line in [*proof,"0"]:
            t=line.split()
            if not t or t[0]=="d": continue
            assert t[-1]=="0"
            c=list(map(int,t[:-1]))
            ok,_=ck.propagate(assumptions=[-x for x in c])
            if ok: raise ValueError(("not RUP",count+1,c[:12]))
            count+=1
            if not c or not ck.add_clause(c,no_return=False): return count
    raise ValueError("no contradiction")

def run(m,limit,tab):
    f=Base()
    f.build(m,tab)
    dig=hashlib.sha256()
    for c in f.C: dig.update((" ".join(map(str,c))+" 0\n").encode())
    print(m,"base",f.nv,len(f.C),dig.hexdigest(),flush=True)
    with Cadical195(with_proof=True) as s:
        s.configure(dict(elim=0,block=0,cover=0,condition=0,lucky=0))
        s.append_formula(f.C)
        s.conf_budget(limit)
        ans=s.solve_limited()
        print(m,"result",ans,"conflicts",s.accum_stats()["conflicts"],flush=True)
        if ans is None: return
        if ans:
            positive=set(s.get_model())
            blue={e for e,x in f.B.items() if x in positive}
            bits="".join("0" if e in blue else "1" for e in pairs)
            print("lex red=1, MSB first, 300 bits:",f"{int(bits,2):075x}",flush=True)
            red=sum(not any(e in blue for e in ((a,b),(b,c),(c,d),(a,d)))
                    for a,b,c,d in combinations(V,4))
            paths=sum(all(x in blue for x in ((a,h),(b,h),(b,g),(c,g),(c,f),(d,f),(d,e)))
                      for a,b,c,d,e,f,g,h in combinations(V,8))
            print("exact recount",len(blue),red,"/12650",paths,"/1081575",flush=True)
            assert (len(blue),red,paths)==(m,0,0)
            return
        proof=s.get_proof() or []
    count=check(f.C,proof)
    print("PROOF-CHECKED",m,"RUP additions",count,"proof SHA256",
          hashlib.sha256(("\n".join(proof)+"\n").encode()).hexdigest(),flush=True)

from multiprocessing import Process
tab=tables()
for m,limit,seconds in ((129,200000,143),(128,115000,70),(127,115000,70)):
    p=Process(target=run,args=(m,limit,tab))
    p.start(); p.join(seconds)
    if p.is_alive():
        p.terminate(); p.join()
        print(m,"timeout; no exclusion",flush=True)
    elif p.exitcode:
        print(m,"incomplete; no exclusion",flush=True)
```
