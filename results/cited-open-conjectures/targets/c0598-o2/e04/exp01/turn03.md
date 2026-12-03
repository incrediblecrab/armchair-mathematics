```python
from itertools import combinations as comb, combinations_with_replacement as cwr, permutations, product
from collections import Counter
import time
import numpy as np
from pysat.solvers import Cadical195

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def cycle(i,j):
    return (i-j)%6 in (1,5)

def templates(k):
    out=set()
    for H in comb(range(6),6-k):
        for P in permutations(H+tuple(range(6,6+k))):
            if P[0]>P[-1]: continue
            t=[]
            for i,j in comb(range(6),2):
                u,v=sorted((P[i],P[j]))
                if v<6:
                    if cycle(u,v)!=(j==i+1): break
                else: t.append((u,v,-1 if j==i+1 else 1))
            else: out.add(tuple(sorted(t)))
    return sorted(out)

T={k:templates(k) for k in (1,2)}
def paths(A,cap):
    out=[]
    def visit(P,allow):
        last=P[-1]
        if len(P)==6:
            if P[0]<last: out.append(P)
            return
        for w in bits(allow&A[last]):
            visit(P+(w,),allow&~(A[last]|(1<<last)))
            if len(out)>=cap: return
    for v in range(len(A)):
        visit((v,),((1<<len(A))-1)^(1<<v))
        if len(out)>=cap: break
    return out

def game(B,full=False):
    n=len(B); F=(1<<n)-1
    b=np.asarray(B,dtype=np.uint64)
    base=np.uint64(F)^(b[:,None,None]|b[None,:,None]|b[None,None,:])
    S=base
    places=list(cwr(range(n),3))
    for it in range(n**4+1):
        reach=np.zeros_like(S)
        for r in range(n):
            reach |= ((S&b[r])!=0).astype(np.uint64)<<np.uint64(r)
        for axis in (0,1,2):
            X=np.moveaxis(reach,axis,0)
            reach=np.moveaxis(np.stack([np.bitwise_and.reduce(X[list(bits(z))],axis=0)
                                         for z in B]),0,axis)
        U=base&reach
        if not full: return U
        hist=Counter(int(U[c]).bit_count() for c in places)
        print("FP iteration",it+1,"safe starts per placement",sorted(hist.items()),flush=True)
        if np.array_equal(U,S):
            if 0 not in hist:
                import zlib,base64
                data=b"".join(int(U[c]).to_bytes((n+7)//8,"little") for c in places)
                print("EVASION CERT: unordered triples with repetition, lex order; "
                      "little-endian masks, zlib+b85",base64.b85encode(zlib.compress(data)).decode(),flush=True)
            return U
        assert np.all((U&S)==U)
        S=U

def audit(A):
    n=len(A); F=(1<<n)-1; B=[a|1<<i for i,a in enumerate(A)]
    def flood(i,H):
        seen=1<<i
        while True:
            new=seen
            for v in bits(seen): new|=A[v]&H
            if new==seen: return seen
            seen=new
    assert all(not (A[i]>>i&1) for i in range(n))
    assert all((A[i]>>j&1)==(A[j]>>i&1) for i,j in comb(range(n),2))
    assert all(bool(A[i]>>j&1)==cycle(i,j) for i,j in comb(range(6),2))
    assert flood(0,F)==F and all(A[u]&~B[v] for u,v in permutations(range(n),2))
    count=0
    for H in comb(range(n),6):
        M=sum(1<<v for v in H)
        if sorted((A[v]&M).bit_count() for v in H)==[1,1,2,2,2,2]:
            count+=(flood(H[0],M)==M)
    print("subset P6 count",count,"adjacency rows",A,flush=True)
    assert count==0
    game(B,True)

class Experiment:
    def var(self):
        self.h+=1
        return self.h
    def add(self,L):
        z=set(L)
        if 1 in z or any(-i in z for i in z if i!=-1): return
        z.discard(-1)
        self.s.add_clause(sorted(z,key=abs))
    def gate(self,L):
        k=tuple(sorted(set(L)-{1}))
        if -1 in k or any(-i in k for i in k): return -1
        if len(k)<2: return k[0] if k else 1
        if k not in self.g:
            v=self.var()
            self.g[k]=v
            for x in k: self.s.add_clause([-v,x])
        return self.g[k]
    def safe(self,D,w):
        return self.gate(-self.E[d][w] for d in D)
    def esc(self,D,r):
        key=(D,r)
        if key not in self.escape:
            e=self.var(); self.escape[key]=e
            self.add([-e]+[self.gate((self.E[r][w],self.safe(D,w))) for w in self.V])
        return self.escape[key]
    def rule(self,C,r,Q,choice):
        D=tuple(sorted(set(Q)))
        move=tuple(sorted({self.E[c][q] for c,q in zip(C,Q)}-{1}))
        if -1 in move: return
        key=(C,r,D,move)
        if key not in self.rules:
            self.rules.add(key)
            self.add([-choice]+[-x for x in move]+[self.esc(D,r)])
    def ensure(self,C):
        if C not in self.W:
            W=self.W[C]={}
            for r in self.V:
                z=self.safe(C,r)
                if z!=-1:
                    W[r]=v=self.var()
                    self.add([-v,z])
            self.add(W.values())
        return self.W[C]
    def learn(self,C,r,B):
        v=self.W[C][r]
        for Q in product(*(bits(B[c]) for c in C)):
            if not B[r]&~(B[Q[0]]|B[Q[1]]|B[Q[2]]): self.rule(C,r,Q,v)
    def __init__(self,n,C):
        self.s=Cadical195(); self.s.add_clause([1]); self.h=1
        self.n=n; self.V=range(n); self.cs=list(cwr(self.V,3)); self.F=(1<<n)-1
        self.g={}; self.escape={}; self.rules=set(); self.W={}; self.st=Counter()
        self.graphs=set(); self.free=set()
        E=self.E=[[1]*n for _ in self.V]
        for i,j in comb(self.V,2):
            z=(1 if cycle(i,j) else -1) if j<6 else self.var()
            E[i][j]=E[j][i]=z
        # C dominates the rooted cycle, so its surviving start is exterior.
        # Distinguish such a start as vertex 6, without fixing its other edges.
        for c in C: self.add([-E[c][6]])
        self.W[C]={6:1}
        for k in (1,2):
            for X in comb(range(6,n),k):
                q=tuple(range(6))+X
                for t in T[k]: self.add(s*E[q[i]][q[j]] for i,j,s in t)
        # Lex leader against each transposition fixing the seven named vertices:
        # compare the upper triangle in row-major order. The differing positions
        # first compare the two rows at each common column in ascending order.
        for i,j in comb(range(7,n),2):
            pre=1
            cols=[v for v in self.V if v not in (i,j)]
            for k,v in enumerate(cols):
                a,b=E[i][v],E[j][v]; self.add([-pre,a,-b])
                if k+1<len(cols):
                    t=self.var()
                    self.add([-pre,-a,-b,t]); self.add([-pre,a,b,t]); pre=t
        for u,v in permutations(self.V,2):
            self.add(self.gate((E[u][w],-E[v][w])) for w in self.V if w not in (u,v))
        for D in comb(self.V,3): self.add(self.safe(D,r) for r in self.V)
        # Compile all first cop replies for the anchored start, not just ones
        # legal in a seed graph. A moved-to vertex can equal the cop's origin.
        for Q in product(*[[q for q in self.V if E[c][q]!=-1 and q!=6] for c in C]):
            self.rule(C,6,Q,1)
    def run(self,secs):
        stop=time.monotonic()+secs; best=None; bestscore=-1
        while time.monotonic()<stop:
            self.s.conf_budget(600)
            ans=self.s.solve_limited()
            if ans is None:
                self.st["budget_chunks"]+=1; continue
            if not ans: return "UNSAT",best
            M=self.s.get_model()
            A=tuple(sum(1<<j for j in self.V if j!=i and (self.E[i][j]==1 or
                        (self.E[i][j]>1 and M[self.E[i][j]-1]>0))) for i in self.V)
            self.graphs.add(A); self.st["visits"]+=1
            seen=1
            while True:
                z=seen
                for i in bits(seen): z|=A[i]
                if z==seen: break
                seen=z
            if seen!=self.F:
                self.add(self.E[i][j] for i in bits(seen) for j in bits(self.F^seen))
                self.st["cuts"]+=1; continue
            pp=paths(A,60)
            if pp:
                for P in pp:
                    self.add((-1 if j==i+1 else 1)*self.E[P[i]][P[j]] for i,j in comb(range(6),2))
                self.st["path_clauses"]+=len(pp); continue
            self.free.add(A); self.st["free_visits"]+=1
            B=[z|1<<i for i,z in enumerate(A)]
            assert all(A[i]&~B[j] for i,j in permutations(self.V,2))
            U=game(B)
            win=[c for c in self.cs if not U[c]]
            if not win:
                print("DEFEATS ALL TWO-TURN OPENINGS",A,flush=True)
                audit(A)
                return "SURVIVOR",A
            score=len(self.cs)-len(win)
            if score>bestscore:
                bestscore=score; best=(score,len(self.cs),A)
            changed=False
            for C,W in list(self.W.items()):
                r=next(i for i,v in W.items() if v==1 or M[v-1]>0)
                if not int(U[C])>>r&1:
                    before=len(self.rules); self.learn(C,r,B); assert len(self.rules)>before
                    changed=True
            new=[c for c in win if c not in self.W]
            if new:
                C=min(new,key=lambda c:((self.F&~(B[c[0]]|B[c[1]]|B[c[2]])).bit_count(),
                                        sum(i>=7 for i in c),c))
                self.ensure(C)
                for r in bits(self.F&~(B[C[0]]|B[C[1]]|B[C[2]])): self.learn(C,r,B)
            else: assert changed
        return "bounded",best

for n,secs,C in [(13,12,(0,1,3)),(14,48,(0,1,3)),(15,55,(0,1,3)),
                 (16,45,(0,1,3)),(19,46,(0,2,4)),(22,38,(0,2,4))]:
    t=time.monotonic(); q=Experiment(n,C)
    try:
        status,best=q.run(secs)
        print(n,"anchor",C,status,"seconds",round(time.monotonic()-t,1),dict(q.st),
              "distinct/free",len(q.graphs),len(q.free),"openings/rules",len(q.W),len(q.rules),
              "best surviving placements / total, rows",best,flush=True)
        if status=="SURVIVOR": break
    finally: q.s.delete()
```
