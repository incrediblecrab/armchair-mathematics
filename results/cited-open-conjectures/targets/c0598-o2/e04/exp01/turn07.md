```python
from itertools import combinations as comb, combinations_with_replacement as cwr, permutations, product
from collections import Counter
import time, numpy as np
from pysat.solvers import Cadical195

# Search larger rooted graphs by duplicating an arbitrary vertex subset X
# of a fold-free seed. Copies of G[X] have no edges between copies and
# have the original attachments to G-X. The original seed remains induced.
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def path6(A,F,cap):
    out=[]
    def visit(P,allow):
        u=P[-1]
        if len(P)==6:
            if P[0]<u: out.append(P)
            return
        for v in bits(A[u]&allow):
            visit(P+(v,),allow&~(A[u]|(1<<u)))
            if len(out)==cap: return
    for v in bits(F):
        visit((v,),F^(1<<v))
        if len(out)==cap: break
    return out

def flood(A):
    seen=1
    while True:
        t=seen
        for v in bits(seen): t|=A[v]
        if t==seen: return t
        seen=t

def audit(A):
    n=len(A); V=range(n); F=(1<<n)-1; B=[a|1<<v for v,a in enumerate(A)]
    assert flood(A)==F and n<=63
    assert all(not (a>>v&1) for v,a in enumerate(A))
    assert all((A[i]>>j&1)==(A[j]>>i&1) for i,j in comb(V,2))
    assert all(bool(A[i]>>j&1)==((i-j)%6 in (1,5)) for i,j in comb(range(6),2))
    assert all(A[i]&~B[j] for i,j in permutations(V,2))
    # Independent P6 count by middle edge c-d, in just one orientation.
    cnt=0
    for c,d in comb(V,2):
        if not A[c]>>d&1: continue
        for b in bits(A[c]&~B[d]):
            for a in bits(A[b]&~(B[c]|B[d])):
                for e in bits(A[d]&~(B[c]|B[b]|B[a])):
                    cnt+=(A[e]&~(B[d]|B[c]|B[b]|B[a])).bit_count()
    print("independent P6 count",cnt,"ordered fold witnesses checked",n*(n-1),flush=True)
    assert cnt==0
    b=np.asarray(B,dtype=np.uint64)
    S=np.uint64(F)^(b[:,None,None]|b[None,:,None]|b[None,None,:])
    base=S.copy(); places=list(cwr(V,3)); iteration=0
    while True:
        hist=Counter(int(S[C]).bit_count() for C in places)
        print("FP",iteration,"unordered safe-start histogram",sorted(hist.items()),flush=True)
        if iteration==1: assert 0 not in hist
        R=np.zeros_like(S)
        for r,z in enumerate(b):
            R |= ((S&z)!=0).astype(np.uint64)<<np.uint64(r)
        for ax in range(3):
            X=np.moveaxis(R,ax,0)
            R=np.moveaxis(np.stack([np.bitwise_and.reduce(X[list(bits(z))],axis=0)
                                    for z in B]),0,ax)
        U=base&R
        assert np.all((U&S)==U)
        if np.array_equal(U,S):
            print("fixed-point states",sum(k*v for k,v in hist.items()),
                  "every placement has a start",0 not in hist,flush=True)
            if 0 not in hist:
                import base64,zlib
                raw=b"".join(int(U[C]).to_bytes((n+7)//8,"little") for C in places)
                print("certificate: lex unordered triples with repetition, LE masks, zlib+b85:",
                      base64.b85encode(zlib.compress(raw)).decode(),flush=True)
            return
        iteration+=1; S=U

class Search:
    def var(self): self.top+=1; return self.top
    def add(self,L):
        z=set(L)
        if 1 in z or any(-i in z for i in z): return
        self.s.add_clause(sorted(z-{-1},key=abs))
    def gate(self,L):
        k=tuple(sorted(set(L)-{1}))
        if -1 in k or any(-i in k for i in k): return -1
        if len(k)<2: return k[0] if k else 1
        if k not in self.g:
            v=self.var(); self.g[k]=v
            for x in k: self.s.add_clause([-v,x])
            self.s.add_clause([v]+[-x for x in k])
        return self.g[k]
    def __init__(self,A,t):
        self.A=A; self.n=n=len(A); self.t=t; self.V=range(n*t)
        assert not path6(A,(1<<n)-1,1) and flood(A)==(1<<n)-1
        assert all(A[u]&~(A[v]|1<<v) for u,v in permutations(range(n),2))
        self.top=1; self.s=Cadical195(); self.s.add_clause([1])
        self.g={}; self.e={}; self.W={}; self.rules=set(); self.st=Counter(); self.free=set()
        X=self.X=[self.var() for i in range(n)]
        self.add(X); self.add(-v for v in X)
        # For distinct projections, lift the seed's ordered pruning witness
        # into the copy of the first vertex. For equal projections, exactly
        # an internal neighbor of the duplicated vertex distinguishes copies.
        for i in range(n): self.add([-X[i]]+[X[j] for j in bits(A[i])])
        self.active=[1]*n+X*(t-1)
        E=self.E=[[-1]*(n*t) for _ in self.V]
        for i in self.V: E[i][i]=self.active[i]
        for i,j in comb(self.V,2):
            h,u=divmod(i,n); k,v=divmod(j,n)
            if not (A[u]>>v&1): continue
            if h==k==0: z=1
            elif h==0: z=self.gate((X[v],-X[u]))
            elif h==k: z=self.gate((X[u],X[v]))
            else: z=-1
            E[i][j]=E[j][i]=z
    def safe(self,D,r):
        return self.gate([self.active[r]]+[-self.E[d][r] for d in D])
    def opening(self,C):
        if C in self.W: return
        W=self.W[C]={}
        for r in self.V:
            a=self.safe(C,r)
            if a!=-1:
                W[r]=v=self.var(); self.add([-v,a])
        self.add([-self.active[c] for c in C]+list(W.values()))
    def esc(self,D,r):
        key=(D,r)
        if key not in self.e:
            L=[self.gate((self.E[r][w],self.safe(D,w))) for w in self.V]
            e=self.var(); self.e[key]=e; self.add([-e]+L)
        return self.e[key]
    def learn(self,C,r,B):
        v=self.W[C][r]
        for Q in product(*(bits(B[c]) for c in C)):
            if B[r]&~(B[Q[0]]|B[Q[1]]|B[Q[2]]): continue
            D=tuple(sorted(set(Q)))
            move=tuple(sorted({self.E[c][q] for c,q in zip(C,Q)}-{1}))
            key=(C,r,D,move)
            if key not in self.rules:
                self.rules.add(key)
                self.add([-v]+[-z for z in move]+[self.esc(D,r)])
    def run(self,sec):
        stop=time.monotonic()+sec
        while time.monotonic()<stop:
            self.s.conf_budget(600); ans=self.s.solve_limited()
            if ans is None:
                self.st["budget_chunks"]+=1; continue
            if not ans: return "UNSAT"
            M=self.s.get_model()
            val=lambda z:z==1 or (z>1 and M[z-1]>0)
            self.st["visits"]+=1; n=self.n
            mask=sum(1<<i for i,z in enumerate(self.X) if val(z))
            F=sum(1<<i for i,z in enumerate(self.active) if val(z))
            B=[sum(1<<j for j,z in enumerate(row) if val(z)) for row in self.E]
            A=[z&~(1<<i) for i,z in enumerate(B)]
            pp=path6(A,F,35)
            if pp:
                for P in pp:
                    self.add((-1 if j==i+1 else 1)*self.E[P[i]][P[j]] for i,j in comb(range(6),2))
                self.st["P6_models"]+=1; continue
            self.free.add(mask); self.st["free_visits"]+=1
            assert flood(A)==F and all(A[i]&~B[j] for i,j in permutations(bits(F),2))
            initial=lambda C:F&~(B[C[0]]|B[C[1]]|B[C[2]])
            def trapped(C,r):
                for i in bits(B[C[0]]):
                    p=B[r]&~B[i]
                    for j in bits(B[C[1]]):
                        h=p&~B[j]
                        if any(not h&~B[k] for k in bits(B[C[2]])): return True
                return False
            changed=False
            for C,W in self.W.items():
                if any(not F>>c&1 for c in C): continue
                r=next(i for i,v in W.items() if val(v))
                if trapped(C,r):
                    old=len(self.rules); self.learn(C,r,B); assert len(self.rules)>old
                    changed=True; break
            if changed: continue
            # Find a winning opening, preferring original vertices so that its
            # learnt start requirement stays active under every duplication.
            vv=list(bits(F))
            for pool in (range(n),vv):
                cs=sorted(cwr(pool,3),key=lambda c:initial(c).bit_count())
                for C in cs:
                    if C in self.W or (pool is vv and C[-1]<n): continue
                    live=initial(C)
                    if all(trapped(C,r) for r in bits(live)):
                        self.opening(C)
                        for r in bits(live): self.learn(C,r,B)
                        changed=True; break
                if changed: break
            if not changed:
                compact=[sum(1<<j for j,w in enumerate(vv) if A[v]>>w&1) for v in vv]
                print("ALL OPENINGS DEFEATED; seed",self.A,"copies",self.t,
                      "duplicated indices",list(bits(mask)),"compact rows",compact,flush=True)
                audit(compact); return "survivor"
        return "bounded"

seeds=[
(290,581,394,84,808,209,1066,36,1045,18,320),
(2338,1605,394,2132,1832,209,810,36,1109,82,274,9),
(34,389,586,20,424,593,31908,82,32274,292,6464,9536,17728,18752,12608),
(34,261,714,20,296,721,64804,97572,98514,98340,6336,9408,17600,18624,12480,832,896),
(34,773,64778,1300,7976,64529,223232,33280,63518,31890,8764,983924,17204,1001316,996196,420,288832,550976,616448,419840),
(9586914,19173573,4793546,9586900,19173608,4793553,319,575,576,384,73764,147465,294930,525348,1050633,2101266,4195364,8390665,16781330,4202532,8405001,16810002,589860,1179657,2359314)]
start=time.monotonic()
for idx,t,sec in [(0,2,10),(0,3,14),(1,3,15),(2,2,20),(2,3,25),(3,2,27),
                  (3,3,34),(4,2,35),(5,2,45),(4,3,45)]:
    q=Search(seeds[idx],t)
    try:
        cap=min(sec,270-(time.monotonic()-start))
        if cap<=0: break
        status=q.run(cap)
        print("seed order",q.n,"copies",t,status,dict(q.st),"distinct P6-free masks",
              len(q.free),"learnt openings/guarded rules",len(q.W),len(q.rules),flush=True)
        if status=="survivor": break
    finally: q.s.delete()
```
