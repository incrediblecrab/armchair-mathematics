```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
import time, numpy as np
from pysat.solvers import Solver

start=time.monotonic()
k=7
words=[(3,a,b,2,3,2) for a,b in
       [(0,0),(0,1),(0,2),(0,3),(1,0),(1,2),(1,3),(2,2),(2,3),(3,2)]]
bases=[tuple(tuple(map(int,f)) for f in w.split()) for w in
       ("065 076 017 167 126 236 346 486 458 568",
        "065 076 017 167 126 286 258 235 345 568")]
def bits(x):
    while x:
        b=x&-x; x-=b
        yield b.bit_length()-1
@lru_cache(None)
def disks(b,i):
    if b==2: return ((),) if not i else ()
    out=[]
    for j in range(1,b-1):
        for h in range(i+1):
            for A in disks(j+1,h):
                a=tuple(tuple(v if v<=j else b+v-j-1 for v in f) for f in A)
                for B in disks(b-j,i-h):
                    z=tuple(tuple(v+j if v<b-j else b+h+v-(b-j) for v in f) for f in B)
                    out.append(((0,j,b-1),)+a+z)
    if i: out.extend(((0,b-1,b),)+D for D in disks(b+1,i-1) if not any(0 in f and b-1 in f for f in D))
    return tuple(out)
T=[(0,)]
for _ in range(k-1):
    T=[t+(c,) for t in T for c in range(min(3,max(t)+1)+1) if c!=t[-1]]
caps={}
for i in range(3):
    h=4**i; n=len(T)
    C=[np.repeat(row,h) for row in np.array(T).T]+[np.tile(np.arange(h)//4**j%4,n) for j in range(i)]
    @lru_cache(None)
    def tri(f):
        a,b,c=f
        return int.from_bytes(np.packbits((C[a]!=C[b])&(C[b]!=C[c])&(C[a]!=C[c]),bitorder="little").tobytes(),"little")
    for D in disks(k,i):
        w=(1<<(n*h))-1
        for f in D: w&=tri(tuple(sorted(f)))
        if i==0: c=w
        elif i==1: c=sum(1<<j for j in range(n) if (w>>(4*j))&15)
        else:
            q=np.frombuffer(w.to_bytes(n*h//8,"little"),np.uint8).reshape(n,h//8)
            c=int.from_bytes(np.packbits(q.any(axis=1),bitorder="little").tobytes(),"little")
        assert c
        caps.setdefault(c,D)
mins=[]
for c in sorted(caps,key=lambda x:(x.bit_count(),x)):
    if not any(u&c==u for u in mins): mins.append(c)

def ring(w):
    F=[]; rim=[]; n=len(w)
    for j,u in enumerate(w):
        a,b=(j,(j+1)%n) if u%2==0 else ((j+1)%n,j)
        h=1+2*n+4*j
        p={0:0,1:1+2*a,2:2+2*a,5:1+2*b,4:2+2*b,3:h,6:h+1,7:h+2,8:h+3}
        F.extend(tuple(p[z] for z in f) for f in bases[u//2])
        rim.extend((2+2*j,h))
    return F,tuple(rim[1:1+k])

def actual(F,M):
    out=[]; n=max(map(max,F))+1
    for j,(a,b,c) in enumerate(F):
        if M>>j&1:
            out.extend([(a,b,n),(b,c,n),(c,a,n)]); n+=1
        else: out.append((a,b,c))
    return out

class Side:
    def __init__(self,F,P):
        self.F=F; self.P=P
        self.n=n=1+max(map(max,F)); self.N=[set() for _ in range(n)]
        self.inc=[0]*n
        self.rain=[]; self.dyn={}; self.base=[]
        for j,f in enumerate(F):
            self.rain.append([[-1-4*a-c,-1-4*b-c] for a,b in combinations(f,2) for c in range(4)])
            for a,b in combinations(f,2):
                self.N[a].add(b); self.N[b].add(a)
            for v in f: self.inc[v]|=1<<j
        for v,N in enumerate(self.N):
            self.base.append([1+4*v+c for c in range(4)])
            self.base.extend([[-1-4*v-c,-1-4*v-d] for c,d in combinations(range(4),2)])
            if v not in P:
                self.dyn[v]=[[1+4*u+c for u in N for c in range(4) if c not in ban]
                             for ban in combinations(range(4),min(3,len(N))-1)]
    def solver(self,M,allrain=False):
        s=Solver(name="g4",bootstrap_with=self.base)
        for v,rows in self.dyn.items():
            if not self.inc[v]&M: s.append_formula(rows)
        for j in (range(len(self.F)) if allrain else bits(M)): s.append_formula(self.rain[j])
        return s
    def witness(self,mdl):
        c=[next(x for x in range(4) if mdl[4*v+x]>0) for v in range(self.n)]
        bf=[j for j,f in enumerate(self.F) if len({c[v] for v in f})<3]
        bv=[v for v in self.dyn if len({c[u] for u in self.N[v]})<min(3,len(self.N[v]))]
        return c,bf,bv

def test(word):
    F,P=ring(word); Z=Side(F,P); nf=len(F)
    ass=[[1+4*v+c for v,c in zip(P,t)] for t in T]
    with Z.solver(0,True) as s:
        good=sum(1<<i for i in range(len(T)) if s.solve(assumptions=ass[i]))
    rem=sorted({c&~good for c in mins},key=lambda x:(x.bit_count(),x))
    assert 0 not in rem
    # Cover all 2^60 markings symbolically. A recorded coloring is
    # eligible whenever its nonrainbow faces are unmarked and each of
    # its deficient off-seam vertices has an incident marked face.
    cov=lambda v: 1+nf+v
    G=lambda i: 1+nf+Z.n+i
    ncert=nit=direct=0
    with Solver(name="g4") as master:
        for v in Z.dyn:
            js=[1+j for j in bits(Z.inc[v])]
            master.add_clause([-cov(v)]+js)
            for x in js: master.add_clause([-x,cov(v)])
        for c in rem: master.add_clause([-G(i) for i in bits(c)])
        while master.solve():
            nit+=1; mdl=master.get_model(); M=sum(1<<j for j in range(nf) if mdl[j]>0)
            pos=neg=0
            with Z.solver(M) as s:
                for c in rem:
                    if c&neg: continue
                    for i in bits(c&~pos):
                        if not s.solve(assumptions=ass[i]):
                            neg|=1<<i; break
                        pos|=1<<i
                        col,bf,bv=Z.witness(s.get_model())
                        assert all(not M>>j&1 for j in bf) and all(Z.inc[v]&M for v in bv)
                        master.add_clause([G(i)]+[j+1 for j in bf]+[-cov(v) for v in bv])
                        ncert+=1
                        if nit<=2:
                            # Independent check on every actual tip and
                            # off-path open neighborhood, without the shortcut.
                            cl=col+[6-sum(col[v] for v in F[j]) for j in bits(M)]
                            FA=actual(F,M); N=[set() for _ in cl]
                            for f in FA:
                                for a,b in combinations(f,2): N[a].add(b); N[b].add(a)
                            assert all(len({cl[x] for x in U})>=min(3,len(U))
                                       for v,U in enumerate(N) if v not in P)
                            direct+=1
                    if pos&c==c: break
                else:
                    A=good|pos
                    for i in bits(((1<<len(T))-1)&~(A|neg)):
                        if s.solve(assumptions=ass[i]): A|=1<<i
                    def chords(fs,path):
                        p={v:i for i,v in enumerate(path)}
                        return {tuple(sorted((p[a],p[b]))) for f in fs for a,b in combinations(f,2)
                                if a in p and b in p and abs(p[a]-p[b])>1}
                    ch=chords(F,P)
                    for c,D in caps.items():
                        if c&A or ch&chords(D,range(k)): continue
                        Fa=actual(F,M); fresh=1+max(map(max,Fa))
                        Fb=[tuple(P[x] if x<k else fresh+x-k for x in f) for f in actual(D,(1<<len(D))-1)]
                        with Side(Fa+Fb,()).solver(0) as orig: assert not orig.solve()
                        print("CERTIFIED HIT bounded faces",Fa+Fb,flush=True)
                        raise SystemExit
                    return ("unsettled",M,A,nit,ncert,direct)
    return ("excluded",good.bit_count(),min(map(int.bit_count,rem)),nit,ncert,direct)
out=Counter(); it=nc=dc=0
for w in words:
    r=test(w); out[r[0]]+=1; it+=r[-3]; nc+=r[-2]; dc+=r[-1]
    print("word, result, universal trace count and smallest missing count (or unresolved marking and exact mask),"
          " master models, witness clauses, actual-neighborhood checks:",w,r,flush=True)
print("totals",dict(out),it,nc,dc,"marking cases",out["excluded"]*2**60,"seconds",round(time.monotonic()-start,2))
```
