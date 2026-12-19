```python
from itertools import combinations as comb, combinations_with_replacement as cwr, permutations, product
from collections import Counter
import time, numpy as np
from pysat.solvers import Cadical195

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def edge6(i,j): return (i-j)%6 in (1,5)

def templates(k):
    out=set()
    for H in comb(range(6),6-k):
        for P in permutations(H+tuple(range(6,6+k))):
            if P[0]>P[-1]: continue
            t=[]
            for i,j in comb(range(6),2):
                u,v=sorted((P[i],P[j]))
                if v<6:
                    if edge6(u,v)!=(j==i+1): break
                else: t.append((u,v,-1 if j==i+1 else 1))
            else: out.add(tuple(sorted(t)))
    return sorted(out)

T={k:templates(k) for k in (1,2)}
def paths(A,cap):
    out=[]
    def visit(P,allow):
        u=P[-1]
        if len(P)==6:
            if P[0]<u: out.append(P)
            return
        for w in bits(allow&A[u]):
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
        print("FP iteration histogram",sorted(H.items()),flush=True)
        if np.array_equal(U,S):
            print("every placement has an indefinitely safe start:",0 not in H,flush=True)
            if 0 not in H:
                import base64,zlib
                raw=b"".join(int(U[c]).to_bytes((n+7)//8,"little") for c in cwr(range(n),3))
                print("certificate: lex unordered triples with repetition, LE masks, zlib+b85:",
                      base64.b85encode(zlib.compress(raw)).decode(),flush=True)
            return U
        assert np.all((U&S)==U)
        S=U

def audit(A):
    n=len(A); V=range(n); B=[a|1<<v for v,a in enumerate(A)]
    assert not any(a>>v&1 for v,a in enumerate(A))
    assert all((A[i]>>j&1)==(A[j]>>i&1) for i,j in comb(V,2))
    assert all(bool(A[i]>>j&1)==edge6(i,j) for i,j in comb(range(6),2))
    assert all(A[i]&~B[j] for i,j in permutations(V,2))
    assert flood(A,0,(1<<n)-1)==(1<<n)-1
    count=0
    for H in comb(V,6):
        m=sum(1<<v for v in H)
        if sorted((A[v]&m).bit_count() for v in H)==[1,1,2,2,2,2]:
            count+=(flood(A,H[0],m)==m)
    print("independent P6 count",count,"rows",A,flush=True)
    assert count==0
    U=game(B)
    for C in cwr(V,3):
        live=((1<<n)-1)&~(B[C[0]]|B[C[1]]|B[C[2]])
        for i,j,k in product(*(bits(B[c]) for c in C)):
            cov=B[i]|B[j]|B[k]
            for r in list(bits(live)):
                if not B[r]&~cov: live^=1<<r
            if not live: break
        assert live==int(U[C]) and live
    game(B,True)

class Search:
    def var(self): self.top+=1; return self.top
    def add(self,L):
        z=frozenset(L)
        if 1 in z or any(-i in z for i in z): return
        k=tuple(sorted(z-{-1}))
        if k not in self.clauses:
            self.clauses.add(k); self.s.add_clause(k)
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
        key=min((tuple(sorted(q[d] for d in D)),q[r]) for q in self.rot)
        if key not in self.e:
            H,t=key
            L=[self.gate((self.E[t][w],self.safe(H,w))) for w in self.V]
            e=self.var(); self.e[key]=e; self.add([-e]+L)
        return self.e[key]
    def opening(self,C):
        if C not in self.W:
            W=self.W[C]={}
            for r in self.V:
                z=self.safe(C,r)
                if z!=-1:
                    W[r]=v=self.var(); self.add([-v,z])
            self.add(W.values())
    def learn(self,C,r,B):
        for Q in product(*(bits(B[c]) for c in C)):
            if not B[r]&~(B[Q[0]]|B[Q[1]]|B[Q[2]]):
                D=tuple(sorted(set(Q)))
                move={self.E[c][q] for c,q in zip(C,Q)}-{1}
                self.add([-self.W[C][r]]+[-x for x in move]+[self.esc(D,r)])
    def __init__(self,lens):
        self.s=Cadical195(); self.s.add_clause([1]); self.top=1
        self.clauses=set(); self.g={}; self.e={}; self.W={}; self.st=Counter()
        self.V=range(sum(lens)); self.F=(1<<len(self.V))-1
        self.rot=[[] for _ in range(6)]
        orb=[]; start=0
        for size in lens:
            assert 6%size==0
            orb.append(tuple(range(start,start+size)))
            for t,q in enumerate(self.rot):
                q.extend(start+(i+t)%size for i in range(size))
            start+=size
        def rep(X): return min(tuple(sorted(q[i] for i in X)) for q in self.rot)
        E=self.E=[[1]*len(self.V) for _ in self.V]
        for i,j in comb(self.V,2):
            h,k=rep((i,j))
            if j<6: z=1 if edge6(i,j) else -1
            elif (h,k)==(i,j): z=self.var()
            else: z=E[h][k]
            E[i][j]=E[j][i]=z
        self.edgevars=self.top-1
        # Independently change the origin of each exterior orbit. Order
        # equal-size exterior orbits by the resulting maximum root mask.
        for O in orb[1:]:
            v=O[0]
            for m in range(64):
                if any(m<((m<<s)|(m>>(6-s)))%64 for s in range(1,len(O))):
                    self.add(-E[v][h] if m>>h&1 else E[v][h] for h in range(6))
        for O,Q in zip(orb[1:],orb[2:]):
            if len(O)!=len(Q): continue
            p=1
            for h in reversed(range(6)):
                a,b=E[O[0]][h],E[Q[0]][h]
                self.add([-p,a,-b])
                if h:
                    w=self.var()
                    self.add([-p,-a,-b,w]); self.add([-p,a,b,w]); p=w
        for k in (1,2):
            for X in comb(range(6,len(self.V)),k):
                if X!=rep(X): continue
                q=tuple(range(6))+X
                for t in T[k]: self.add(s*E[q[i]][q[j]] for i,j,s in t)
        for i,j in permutations(self.V,2):
            if (i,j)!=min((q[i],q[j]) for q in self.rot): continue
            self.add(self.gate((E[i][v],-E[j][v])) for v in self.V if v not in (i,j))
        self.cs=[C for C in cwr(self.V,3) if C==rep(C)]
        for D in self.cs:
            if len(set(D))==3: self.add(self.safe(D,r) for r in self.V)
        self.free=set()
    def run(self,secs):
        stop=time.monotonic()+secs; best=None; bestscore=-1
        while time.monotonic()<stop:
            self.s.conf_budget(800); ans=self.s.solve_limited()
            if ans is None:
                self.st["budget_chunks"]+=1; continue
            if not ans: return "UNSAT",best
            M=self.s.get_model(); self.st["visits"]+=1
            A=tuple(sum(1<<j for j,z in enumerate(row) if i!=j and (z==1 or (z>1 and M[z-1]>0)))
                    for i,row in enumerate(self.E))
            conn=flood(A,0,self.F)
            if conn!=self.F:
                self.add(self.E[i][j] for i in bits(conn) for j in bits(self.F^conn))
                self.st["cuts"]+=1; continue
            pp=paths(A,40)
            if pp:
                for P in pp:
                    self.add((-1 if j==i+1 else 1)*self.E[P[i]][P[j]] for i,j in comb(range(6),2))
                self.st["path_models"]+=1; continue
            self.st["free_visits"]+=1; self.free.add(A)
            B=[z|1<<v for v,z in enumerate(A)]
            assert all(A[i]&~B[j] for i,j in permutations(self.V,2))
            U=game(B); win=[c for c in self.cs if not U[c]]
            if not win:
                print("ALL OPENINGS DEFEATED",A,flush=True); audit(A); return "survivor",A
            score=len(self.cs)-len(win)
            if score>bestscore: bestscore=score; best=(score,len(self.cs),A)
            changed=False
            for C,W in list(self.W.items()):
                r=next(i for i,v in W.items() if M[v-1]>0)
                if not int(U[C])>>r&1:
                    before=len(self.clauses); self.learn(C,r,B); assert len(self.clauses)>before
                    changed=True
            new=[c for c in win if c not in self.W]
            if new:
                C=min(new,key=lambda c:((self.F&~(B[c[0]]|B[c[1]]|B[c[2]])).bit_count(),c))
                self.opening(C)
                for r in bits(self.F&~(B[C[0]]|B[C[1]]|B[C[2]])): self.learn(C,r,B)
            else: assert changed
        return "bounded",best

start=time.monotonic()
for lens,sec in [
    ((6,6,6),25), ((6,2,6,6),35), ((6,3,6,6),35), ((6,6,6,6),50),
    ((6,2,2,3,6,6),45), ((6,2,6,6,6),40), ((6,6,6,6,6),45)
]:
    q=Search(lens)
    try:
        cap=min(sec,275-(time.monotonic()-start))
        if cap<=0: break
        status,best=q.run(cap)
        print("rotation cycles",lens,"edge variables",q.edgevars,status,dict(q.st),
              "distinct free",len(q.free),"learned openings",len(q.W),
              "best surviving placement orbits / total, rows",best,flush=True)
        if status=="survivor": break
    finally: q.s.delete()
```
