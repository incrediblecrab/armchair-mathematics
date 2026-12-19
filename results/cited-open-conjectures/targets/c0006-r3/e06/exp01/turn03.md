```python
from itertools import combinations
from functools import lru_cache
import hashlib, time, threading
import numpy as np
from pysat.solvers import Glucose4, Minisat22

N = 25
V = range(N)
pairs = list(combinations(V, 2))
def key(a,b): return (a,b) if a<b else (b,a)
def path(v):
    a,b,c,d,e,f,g,h = v
    return ((a,h),(b,h),(b,g),(c,g),(c,f),(d,f),(d,e))

def word_tables():
    out = {}
    for q in (14,13,12):
        W = np.array([w for w in range(1<<q) if q-7 <= w.bit_count() <= 7], dtype=np.uint16)
        O = [((W>>i)&1).astype(bool) for i in range(q)]
        for cut in range(q+1):
            order = list(range(cut,q))+list(range(cut))
            one = np.ones(len(W),dtype=np.int8)
            L,R = [one]*q,[one]*q
            bad = np.zeros(len(W),dtype=bool)
            for d in range(1,q):
                ll,rr = [],[]
                for i in range(q-d):
                    a,b = sorted((order[i],order[i+d]))
                    blue = ~(O[a] & ~O[b])
                    ll.append(np.maximum(L[i],blue*(1+R[i+1])))
                    rr.append(np.maximum(R[i+1],blue*(1+L[i])))
                    bad |= ll[-1]>=8
                L,R = ll,rr
            out[q,cut] = tuple(map(int,W[~bad]))
        print("q",q,"cut-marked words",sum(len(out[q,c]) for c in range(q+1)),
              "distinct",len(set().union(*(out[q,c] for c in range(q+1)))),flush=True)
    return out

class CNF:
    def __init__(self):
        self.nv=1
        self.C=[[1]]
        self.cache={}
        self.E={e:self.new() for e in pairs}
        self.A={(a,b):self.new() for a in V for b in V if a!=b}
        self.lines={}
        for op in "TRLB":
            g={}
            for e in sorted(pairs,reverse=op in "RB"):
                g.setdefault(e[1] if op in "TB" else e[0],[]).append(e)
            self.lines[op]=list(g.values())

    def new(self):
        self.nv+=1
        return self.nv

    def clause(self,*l):
        if 1 in l: return
        self.C.append([x for x in l if x!=-1])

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

    def advance(self,h,x):
        return [1]+[self.either(h[k],self.both(x,h[k-1])) for k in range(1,len(h))]

    def step(self,S,op,dp=False):
        child,hit={},[]
        for line in self.lines[op]:
            h=-1
            for e in line:
                old=S.get(e,-1)
                z=self.both(self.E[e] if dp else old,h)
                if z!=-1: child[e]=z
                h=self.either(h,old)
            if h!=-1: hit.append(h)
        return child,hit

    def peels(self,m):
        budget=129-m
        def rec(S,o,i,h):
            if o+i==6:
                for z in S.values(): self.clause(-z)
                self.clause(h[-1])
                return
            for op,p,q in (("TR"[o%2],o+1,i),("LB"[i%2],o,i+1)):
                child,hit=self.step(S,op)
                assert len(hit)==24-o-i
                hh=h
                for z in hit:
                    self.clause(z,-hh[-1])
                    if budget: hh=self.advance(hh,-z)
                rec(child,p,q,hh)
        rec(self.E,0,0,[1]+[-1]*budget)

    def build(self,m,tables):
        E,A=self.E,self.A
        def B(i,j): return E[key(i,j)]
        for a,b,c,d in combinations(V,4): self.clause(B(a,b),B(b,c),B(c,d),B(a,d))
        P=[E]
        for op in "TRTRTR": P.append(self.step(P[-1],op,True)[0])
        for z in P[6].values(): self.clause(-z)
        self.peels(m)

        for (i,j),b in E.items():
            x,y=A[i,j],A[j,i]
            self.C.extend(([b,x,y],[-x,-y],[-x,-b],[-y,-b]))
        for (i,j),x in A.items():
            for d in range(1,(j-i)%N):
                k=(i+d)%N
                self.clause(-x,B(i,k),B(k,j))

        # In each of the two directions the sum of deficiencies from 7 is m-125.
        deficits=[[],[]]
        for v in V:
            for side in range(2):
                arcs=[(-1 if i==v else (A[v,i] if side==0 else A[i,v])) for i in V]
                pref=[[1]+[-1]*8]
                for x in arcs: pref.append(self.advance(pref[-1],x))
                self.clause(-pref[-1][8])
                deficits[side].extend(-pref[-1][k] for k in range(1,8))

                # A t-step unrestricted outer path ends at b for even t,
                # a for odd t. If that endpoint is in this blue clique,
                # 6-t clique members strictly between a and b finish AP8.
                for t in range(6):
                    need=6-t
                    for (a,b),z in P[t].items():
                        end=a if t%2 else b
                        if arcs[end]==-1 or b-a-1<need: continue
                        for j in range(8-need):
                            self.clause(-z,-arcs[end],-pref[b][j+need],pref[a+1][j+1])

            bits=[self.new() for _ in range(14)]
            @lru_cache(None)
            def trie(k,q,words):
                if not words: return -1
                if len(words)==1<<(q-k): return 1
                lo=trie(k+1,q,tuple(w>>1 for w in words if not w&1))
                hi=trie(k+1,q,tuple(w>>1 for w in words if w&1))
                if lo==hi: return lo
                return self.either(self.both(-bits[k],lo),self.both(bits[k],hi))
            h=[1]+[-1]*15
            cut=h if v==24 else None
            for d in range(1,N):
                j=(v+d)%N
                for k in range(14):
                    if h[k]==-1: break
                    self.clause(-h[k],h[k+1],-A[v,j],bits[k])
                    self.clause(-h[k],h[k+1],-A[j,v],-bits[k])
                h=self.advance(h,-B(v,j))
                if j==24: cut=h
            self.clause(-h[15])
            for q in (14,13,12):
                g=self.both(h[q],-h[q+1])
                cuts=range(max(0,q-v),min(q,24-v)+1)
                union=tuple(sorted(set().union(*(tables[q,c] for c in cuts))))
                self.clause(-g,trie(0,q,union))
                for c in cuts:
                    self.clause(-g,-cut[c],cut[c+1],trie(0,q,tables[q,c]))
            trie.cache_clear()
        D=m-125
        for seq in deficits:
            h=[1]+[-1]*(D+1)
            for x in seq: h=self.advance(h,x)
            self.clause(h[D])
            self.clause(-h[D+1])

def verify(C,proof):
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
            if ok: raise ValueError(("not RUP",count+1,c[:10]))
            count+=1
            if not c or not ck.add_clause(c,no_return=False): return count
    raise ValueError("no contradiction")

def run(m,tables,seconds):
    start=time.monotonic()
    f=CNF()
    f.build(m,tables)
    digest=hashlib.sha256()
    for c in f.C: digest.update((" ".join(map(str,c))+" 0\n").encode())
    print(m,"variables",f.nv,"clauses",len(f.C),"CNF",digest.hexdigest(),
          "build",round(time.monotonic()-start,1),flush=True)
    with Glucose4(bootstrap_with=f.C,with_proof=True) as s:
        timer=threading.Timer(seconds,s.interrupt)
        timer.start()
        try: ans=s.solve_limited(expect_interrupt=True)
        finally: timer.cancel(); timer.join()
        print(m,"result",ans,"conflicts",s.accum_stats()["conflicts"],flush=True)
        if ans is None: return
        if ans:
            positive=set(s.get_model())
            blue={e for e,x in f.E.items() if x in positive}
            bits="".join("0" if e in blue else "1" for e in pairs)
            print("lex red=1, MSB first, 300 bits:",f"{int(bits,2):075x}",flush=True)
            red=sum(not any(e in blue for e in ((a,b),(b,c),(c,d),(a,d)))
                    for a,b,c,d in combinations(V,4))
            paths=sum(all(e in blue for e in path(v)) for v in combinations(V,8))
            print("exact recount",len(blue),red,"/12650",paths,"/1081575",flush=True)
            assert (len(blue),red,paths)==(m,0,0)
            return
        proof=s.get_proof() or []
    count=verify(f.C,proof)
    print("PROOF-CHECKED",m,"RUP additions",count,"proof SHA256",
          hashlib.sha256(("\n".join(proof)+"\n").encode()).hexdigest(),flush=True)

tables=word_tables()
for m,seconds in ((129,130),(128,45),(127,45)):
    run(m,tables,seconds)
```
