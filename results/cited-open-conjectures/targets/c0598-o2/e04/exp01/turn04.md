```python
from itertools import combinations as pairs, combinations_with_replacement as cwr, permutations, product
from collections import Counter
import time, numpy as np
from pysat.solvers import Cadical195

def bits(m):
    while m:
        t=m&-m
        yield t.bit_length()-1
        m^=t

def hexedge(i,j): return (i-j)%6 in (1,5)

def templates(k):
    out=set()
    for H in pairs(range(6),6-k):
        for P in permutations(H+tuple(range(6,6+k))):
            if P[0]>P[-1]: continue
            L=[]
            for i,j in pairs(range(6),2):
                u,v=sorted((P[i],P[j]))
                if v<6:
                    if hexedge(u,v)!=(j==i+1): break
                else: L.append((u,v,-1 if j==i+1 else 1))
            else: out.add(tuple(sorted(L)))
    return sorted(out)

T={k:templates(k) for k in (1,2)}
def paths(A,cap):
    out=[]
    def visit(P,allow):
        u=P[-1]
        if len(P)==6:
            if P[0]<u: out.append(P)
            return
        for w in bits(A[u]&allow):
            visit(P+(w,),allow&~(A[u]|(1<<u)))
            if len(out)==cap: return
    for v in range(len(A)):
        visit((v,),((1<<len(A))-1)^(1<<v))
        if len(out)==cap: break
    return out

def flood(A,v,mask):
    reach=1<<v
    while True:
        t=reach
        for u in bits(reach): t|=A[u]&mask
        if t==reach: return t
        reach=t

def game(B,full=False):
    n=len(B); b=np.asarray(B,dtype=np.uint64)
    base=np.uint64((1<<n)-1)^(b[:,None,None]|b[None,:,None]|b[None,None,:])
    S=base
    while True:
        R=np.zeros_like(S)
        for r,v in enumerate(b):
            R |= ((S&v)!=0).astype(np.uint64)<<np.uint64(r)
        for ax in range(3):
            X=np.moveaxis(R,ax,0)
            R=np.moveaxis(np.stack([np.bitwise_and.reduce(X[list(bits(z))],axis=0)
                                    for z in B]),0,ax)
        U=base&R
        if not full: return U
        H=Counter(int(U[c]).bit_count() for c in cwr(range(n),3))
        print("iteration safe-start distribution",sorted(H.items()),flush=True)
        if np.array_equal(U,S):
            print("every placement has infinite evasion:",0 not in H,flush=True)
            if 0 not in H:
                import base64,zlib
                raw=b"".join(int(U[c]).to_bytes((n+7)//8,"little") for c in cwr(range(n),3))
                print("fixed point, lex unordered triples with repetition, LE masks, zlib+b85:",
                      base64.b85encode(zlib.compress(raw)).decode(),flush=True)
            return U
        assert np.all((U&S)==U)
        S=U

def audit(A):
    n=len(A); V=range(n); B=[a|1<<v for v,a in enumerate(A)]
    assert not any(a>>v&1 for v,a in enumerate(A))
    assert all((A[i]>>j&1)==(A[j]>>i&1) for i,j in pairs(V,2))
    assert all(bool(A[i]>>j&1)==hexedge(i,j) for i,j in pairs(range(6),2))
    assert all(A[i]&~B[j] for i,j in permutations(V,2))
    assert flood(A,0,(1<<n)-1)==(1<<n)-1
    count=0
    for H in pairs(V,6):
        m=sum(1<<v for v in H)
        if sorted((A[v]&m).bit_count() for v in H)==[1,1,2,2,2,2]:
            count+=(flood(A,H[0],m)==m)
    print("independent P6 count",count,"rows",A,flush=True)
    assert count==0
    game(B,True)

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
        return self.g[k]
    def safe(self,D,r): return self.gate(-self.E[d][r] for d in D)
    def esc(self,D,r):
        key=(D,r)
        if key not in self.e:
            L=[self.gate((self.E[r][w],self.safe(D,w))) for w in self.V]
            if 1 in L: v=1
            else:
                v=self.var(); self.add([-v]+L)
            self.e[key]=v
        return self.e[key]
    def opening(self,C):
        if C not in self.W:
            W=self.W[C]={}
            for r in self.V:
                a=self.safe(C,r)
                if a!=-1:
                    W[r]=v=self.var(); self.add([-v,a])
            self.add(W.values())
        return self.W[C]
    def rule(self,C,r,Q):
        D=tuple(sorted(set(Q)))
        if set(D)<=set(C): return
        move=tuple(sorted({self.E[c][q] for c,q in zip(C,Q)}-{1}))
        if -1 in move: return
        key=(C,r,D,move)
        if key not in self.rules:
            self.rules.add(key)
            self.add([-self.W[C][r]]+[-x for x in move]+[self.esc(D,r)])
    def learn(self,C,r,B):
        for Q in product(*(bits(B[c]) for c in C)):
            if not B[r]&~(B[Q[0]]|B[Q[1]]|B[Q[2]]): self.rule(C,r,Q)
    def __init__(self,n):
        self.s=Cadical195(); self.s.add_clause([1]); self.top=1
        self.V=range(n); self.cs=list(cwr(self.V,3)); self.F=(1<<n)-1
        self.g={}; self.e={}; self.rules=set(); self.W={}; self.st=Counter()
        self.graphs=set(); self.free=set()
        # If all openings fail, (0,1,3) has an exterior surviving start, call
        # it 6. Then (0,3,6) has one too: neither a root vertex nor vertex 6.
        anchors={(0,1,3):6,(0,3,6):7}
        absent={tuple(sorted((c,r))) for C,r in anchors.items() for c in C}
        E=self.E=[[1]*n for _ in self.V]
        for i,j in pairs(self.V,2):
            E[i][j]=E[j][i]=((1 if hexedge(i,j) else -1) if j<6 else
                              -1 if (i,j) in absent else self.var())
        for C,r in anchors.items(): self.W[C]={r:1}
        for k in (1,2):
            for X in pairs(range(6,n),k):
                q=tuple(range(6))+X
                for t in T[k]: self.add(s*E[q[i]][q[j]] for i,j,s in t)
        for i,j in pairs(range(8,n),2):
            pref=1; cols=[v for v in self.V if v not in (i,j)]
            for h in cols:
                a,b=E[i][h],E[j][h]; self.add([-pref,a,-b])
                if h!=cols[-1]:
                    p=self.var()
                    self.add([-pref,-a,-b,p]); self.add([-pref,a,b,p]); pref=p
        for i,j in permutations(self.V,2):
            self.add(self.gate((E[i][v],-E[j][v])) for v in self.V if v not in (i,j))
        for D in pairs(self.V,3): self.add(self.safe(D,r) for r in self.V)
        for C,r in anchors.items():
            for Q in product(*[[q for q in self.V if E[c][q]!=-1] for c in C]):
                self.rule(C,r,Q)
        for C in pairs(range(6),3):
            W=self.opening(C)
            ds={tuple(sorted(set(Q))) for Q in product(*[
                [d for d in range(6) if E[c][d]==1] for c in C])}
            for D in ds:
                if set(D)<=set(C) or any(set(D)<set(H) for H in ds): continue
                for r,v in W.items(): self.add([-v,self.esc(D,r)])
    def run(self,secs):
        stop=time.monotonic()+secs; best=None; bestscore=-1
        while time.monotonic()<stop:
            self.s.conf_budget(600)
            ans=self.s.solve_limited()
            if ans is None:
                self.st["budget_chunks"]+=1; continue
            if not ans: return "UNSAT",best
            M=self.s.get_model(); self.st["visits"]+=1
            A=tuple(sum(1<<j for j in self.V if i!=j and (z==1 or (z>1 and M[z-1]>0)))
                    for i in self.V for row in [self.E[i]] for _ in [0]
                    for _row in [row]) if False else tuple(
                sum(1<<j for j,z in enumerate(row) if i!=j and (z==1 or (z>1 and M[z-1]>0)))
                for i,row in enumerate(self.E))
            self.graphs.add(A)
            connected=flood(A,0,self.F)
            if connected!=self.F:
                self.add(self.E[i][j] for i in bits(connected) for j in bits(self.F^connected))
                self.st["cuts"]+=1; continue
            pp=paths(A,100)
            if pp:
                for P in pp:
                    self.add((-1 if j==i+1 else 1)*self.E[P[i]][P[j]] for i,j in pairs(range(6),2))
                self.st["path_clauses"]+=len(pp); continue
            self.free.add(A); self.st["free_visits"]+=1
            B=[z|1<<v for v,z in enumerate(A)]
            assert all(A[i]&~B[j] for i,j in permutations(self.V,2))
            U=game(B); win=[c for c in self.cs if not U[c]]
            if not win:
                print("all openings defeated",A,flush=True); audit(A); return "survivor",A
            score=len(self.cs)-len(win)
            if score>bestscore: bestscore=score; best=(score,len(self.cs),A)
            fresh=[c for c in win if c not in self.W]
            changed=False
            for C,W in list(self.W.items()):
                r=next(i for i,v in W.items() if v==1 or M[v-1]>0)
                if not int(U[C])>>r&1:
                    old=len(self.rules); self.learn(C,r,B); assert len(self.rules)>old; changed=True
            if fresh:
                C=min(fresh,key=lambda c:((self.F&~(B[c[0]]|B[c[1]]|B[c[2]])).bit_count(),
                                          sum(v>=8 for v in c),c))
                self.opening(C)
                for r in bits(self.F&~(B[C[0]]|B[C[1]]|B[C[2]])): self.learn(C,r,B)
            else: assert changed
        return "bounded",best

start=time.monotonic()
for n,limit in [(15,20),(16,115),(17,105),(20,38)]:
    q=Search(n)
    try:
        cap=min(limit,278-(time.monotonic()-start))
        if cap<=0: break
        status,best=q.run(cap)
        print(n,status,"seconds cumulative",round(time.monotonic()-start,1),dict(q.st),
              "distinct/free",len(q.graphs),len(q.free),"openings/rules",len(q.W),len(q.rules),
              "best surviving placements / total, rows",best,flush=True)
        if status=="survivor": break
    finally: q.s.delete()
```
