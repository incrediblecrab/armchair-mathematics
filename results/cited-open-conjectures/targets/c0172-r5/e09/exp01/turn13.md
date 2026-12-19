```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
import time, numpy as np
from pysat.solvers import Solver

start=time.monotonic()
@lru_cache(None)
def traces(k):
    if k==1: return ((0,),)
    return tuple(t+(c,) for t in traces(k-1) for c in range(min(3,max(t)+1)+1) if c!=t[-1])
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
def bits(x):
    while x:
        b=x&-x; x-=b
        yield b.bit_length()-1
@lru_cache(None)
def caps(k):
    T=traces(k); n=len(T); out={}
    for i in range(1+(3 if k<=6 else 2)):
        h=4**i
        C=[np.repeat(row,h) for row in np.array(T).T]+[np.tile(np.arange(h)//4**j%4,n) for j in range(i)]
        @lru_cache(None)
        def tri(f):
            a,b,c=f
            ok=(C[a]!=C[b])&(C[b]!=C[c])&(C[a]!=C[c])
            return int.from_bytes(np.packbits(ok,bitorder="little").tobytes(),"little")
        for D in disks(k,i):
            w=(1<<(n*h))-1
            for f in D: w&=tri(tuple(sorted(f)))
            if i==0: c=w
            elif i==1: c=sum(1<<j for j in range(n) if (w>>(4*j))&15)
            else:
                z=np.frombuffer(w.to_bytes(n*h//8,"little"),np.uint8).reshape(n,h//8)
                c=int.from_bytes(np.packbits(z.any(axis=1),bitorder="little").tobytes(),"little")
            assert c
            out.setdefault(c,D)
    mins=[]
    for c in sorted(out,key=lambda x:(x.bit_count(),x)):
        if not any(s&c==s for s in mins): mins.append(c)
    return mins,out
words=["065 076 017 167 126 236 346 486 458 568","065 076 017 167 126 286 258 235 345 568"]
bases=[tuple(tuple(map(int,f)) for f in w.split()) for w in words]
def ring(w):
    n=len(w); rim=[]; F=[]
    for j,sym in enumerate(w):
        a,b=(j,(j+1)%n) if sym%2==0 else ((j+1)%n,j)
        h=1+2*n+4*j
        p={0:0,1:1+2*a,2:2+2*a,5:1+2*b,4:2+2*b,3:h,6:h+1,7:h+2,8:h+3}
        F.extend(tuple(p[z] for z in f) for f in bases[sym//2])
        rim.extend((2+2*j,h))
    return F,rim
def canonical(w,sh,k):
    n=len(w); end=(sh+k-1)%(2*n); first=(end+1)//2
    rw=tuple(w[(first-1-i)%n]^1 for i in range(n))
    return min((w,sh),(rw,end%2))
def actual(F,M):
    n=max(max(f) for f in F)+1; out=[]
    for j,(a,b,c) in enumerate(F):
        if M>>j&1:
            out.extend([(a,b,n),(b,c,n),(c,a,n)]); n+=1
        else: out.append((a,b,c))
    return out

class Side:
    def __init__(self,F,P):
        self.F=F; self.P=P
        self.n=n=1+max(max(f) for f in F)
        self.inc=[sum(1<<j for j,f in enumerate(F) if v in f) for v in range(n)]
        self.N=[{u for f in F if v in f for u in f if u!=v} for v in range(n)]
        self.off=[v for v in range(n) if v not in P]
        self.base=[]; self.demand={}; self.rain={}
        for v in range(n):
            self.base.append([1+4*v+c for c in range(4)])
            for a,b in combinations(range(4),2): self.base.append([-1-4*v-a,-1-4*v-b])
        for v in self.off:
            N=self.N[v]
            self.demand[v]=[[1+4*w+c for w in N for c in range(4) if c not in ban]
                            for ban in combinations(range(4),min(3,len(N))-1)]
        for j,f in enumerate(F):
            self.rain[j]=[[-1-4*a-c,-1-4*b-c] for a,b in combinations(f,2) for c in range(4)]
    def solver(self,M,require_all=False):
        sol=Solver(name="g4",bootstrap_with=self.base)
        for v in self.off:
            if not self.inc[v]&M: sol.append_formula(self.demand[v])
        for j in (range(len(self.F)) if require_all else bits(M)): sol.append_formula(self.rain[j])
        return sol
    def desc(self,mdl):
        c=[next(x for x in range(4) if mdl[4*v+x]>0) for v in range(self.n)]
        badf=tuple(j for j,f in enumerate(self.F) if len({c[v] for v in f})<3)
        badv=tuple(v for v in self.off if len({c[w] for w in self.N[v]})<min(3,len(self.N[v])))
        return badf,badv

def test(w,sh,k):
    F,rim=ring(w); P=tuple((rim+rim)[sh:sh+k]); Z=Side(F,P)
    mins,allcaps=caps(k); T=traces(k)
    ass=[[1+4*v+c for v,c in zip(P,t)] for t in T]
    good=bad=0
    with Z.solver(0,True) as s:
        for cap in mins:
            if cap&bad: continue
            for i in bits(cap&~good):
                if s.solve(assumptions=ass[i]): good|=1<<i
                else:
                    bad|=1<<i; break
            if cap&good==cap: return (0,0,0)
        for i in bits(((1<<len(T))-1)&~(good|bad)):
            if s.solve(assumptions=ass[i]): good|=1<<i
    # Master seeks an M not yet certified for a single auxiliary cap.
    # A witness for trace i forces G_i on the entire Boolean region in
    # which its nonrainbow faces are unmarked and deficient vertices covered.
    nF=len(F); cov=lambda v: 1+nF+v; G=lambda i: 1+nF+Z.n+i
    iterations=certs=0
    rem=sorted({c&~good for c in mins},key=lambda x:(x.bit_count(),x))
    with Solver(name='g4') as master:
        for v in Z.off:
            js=[1+j for j in bits(Z.inc[v])]
            master.add_clause([-cov(v)]+js)
            for x in js: master.add_clause([-x,cov(v)])
        for c in rem: master.add_clause([-G(i) for i in bits(c)])
        while master.solve():
            iterations+=1
            mdl=master.get_model(); M=sum(1<<j for j in range(nF) if mdl[j]>0)
            pos=neg=0
            with Z.solver(M) as s:
                for c in rem:
                    if c&neg: continue
                    for i in bits(c&~pos):
                        if not s.solve(assumptions=ass[i]):
                            neg|=1<<i; break
                        pos|=1<<i
                        bf,bv=Z.desc(s.get_model())
                        assert all(not M>>j&1 for j in bf) and all(Z.inc[v]&M for v in bv)
                        master.add_clause([G(i)]+[j+1 for j in bf]+[-cov(v) for v in bv])
                        certs+=1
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
                    for c,D in allcaps.items():
                        if c&A or ch&chords(D,range(k)): continue
                        Fa=actual(F,M); fresh=1+max(max(f) for f in Fa)
                        Fb=actual(D,(1<<len(D))-1)
                        Fb=[tuple(P[x] if x<k else fresh+x-k for x in f) for f in Fb]
                        with Side(Fa+Fb,()).solver(0) as orig: assert not orig.solve()
                        print("CERTIFIED HIT bounded faces",Fa+Fb,flush=True)
                        raise SystemExit
                    print("UNSETTLED",w,sh,k,M,"exact allowed mask",A,flush=True)
                    return (2,iterations,certs)
    return (1,iterations,certs)

total=Counter(); covered=0; ma=0; hardest=None
for n in (3,4,5,6):
    for k in range(4,min(2*n,8)+1):
        ws=product(range(4),repeat=n)
        if n==6:
            ws=(w for w in ws if sum(w[j]!=w[(j+1)%n] for j in range(n))<=2)
        todo=sorted({canonical(w,sh,k) for w in ws for sh in (0,1)})
        local=Counter(); it=nc=0
        for w,sh in todo:
            if time.monotonic()-start>215: break
            typ,m,c=test(w,sh,k); local[typ]+=1; it+=m; nc+=c
            if typ<2: covered+=1<<(10*n)
            if m>ma: ma=m; hardest=(w,sh,k,c)
        total.update(local)
        print("ring,seam; tested/planned; universal,mark-dependent,unsettled; master models/witness clauses; sec",
              n,k,sum(local.values()),len(todo),[local[i] for i in range(3)],it,nc,round(time.monotonic()-start,1),flush=True)
        if time.monotonic()-start>215: break
    if time.monotonic()-start>215: break
print("totals",dict(total),"path-marking cases excluded for arbitrary B",covered,
      "maximum marking-master iterations / example (word,start,seam,clauses)",ma,hardest)
```
