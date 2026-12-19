```python
from itertools import combinations, combinations_with_replacement as cwr, permutations, product
from collections import Counter
import time
import numpy as np
from pysat.solvers import Cadical195

# Vertex (a,i) has role a and arm index i. Simultaneously permuting all
# arm indices preserves the graph. The first two roles induce a crown.
# Fix the root to (0,0),(1,1),(0,2),(1,0),(0,1),(1,2).
M = 8

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def flood(A):
    seen=1
    while True:
        t=seen
        for v in bits(seen): t |= A[v]
        if t==seen: return t
        seen=t

def profiles(p):
    def canon(C):
        best=None
        for Q in set(permutations(C)):
            names={}
            t=tuple((u//M)*M+names.setdefault(u%M,len(names)) for u in Q)
            if best is None or t<best: best=t
        return best
    return sorted({canon(C) for C in cwr([a*M+i for a in range(p) for i in range(3)],3)})

def fixedpoint(A, expect_survivor):
    n=len(A); V=range(n); F=(1<<n)-1
    B=[a|1<<v for v,a in enumerate(A)]
    assert flood(A)==F and all(A[u]&~B[v] for u,v in permutations(V,2))
    H=(0,M+1,2,M,1,M+2)
    assert all(bool(A[H[i]]>>H[j]&1)==((i-j)%6 in (1,5)) for i,j in combinations(range(6),2))
    # Count P6s independently by their uniquely oriented central edge.
    total=0
    for c,d in combinations(V,2):
        if not A[c]>>d&1: continue
        for b in bits(A[c]&~B[d]):
            for a in bits(A[b]&~(B[c]|B[d])):
                for e in bits(A[d]&~(B[c]|B[b]|B[a])):
                    total+=(A[e]&~(B[a]|B[b]|B[c]|B[d])).bit_count()
    print("audit: induced P6 count",total,"ordered pruning pairs checked",n*(n-1),flush=True)
    assert not total
    b=np.asarray(B,dtype=np.uint64)
    S=np.uint64(F)^(b[:,None,None]|b[None,:,None]|b[None,None,:])
    base=S.copy(); places=list(cwr(V,3))
    for it in range(n**4+1):
        H=Counter(int(S[C]).bit_count() for C in places)
        print("FP",it,"states",sum(k*v for k,v in H.items()),"safe-start histogram",sorted(H.items()),flush=True)
        if it==1 and expect_survivor: assert 0 not in H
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
            print("every placement has a fixed-point start:",0 not in H,flush=True)
            if 0 not in H:
                import base64,zlib
                raw=b"".join(int(S[C]).to_bytes((n+7)//8,"little") for C in places)
                print("certificate: lex unordered triples with repetition, LE masks, zlib+b85:",
                      base64.b85encode(zlib.compress(raw)).decode(),flush=True)
            return
        S=U

class Search:
    def var(self): self.top+=1; return self.top

    def add(self,L):
        z=set(L)
        if 1 in z or any(-i in z for i in z): return
        k=tuple(sorted(z-{-1}))
        if k not in self.clauses:
            self.clauses.add(k); self.s.add_clause(k)

    def gate(self,L):
        k=tuple(sorted(set(L)-{1}))
        if -1 in k or any(-i in k for i in k): return -1
        if not k: return 1
        if len(k)==1: return k[0]
        if k not in self.gates:
            v=self.var(); self.gates[k]=v
            for z in k: self.s.add_clause([-v,z])
        return self.gates[k]

    def safe(self,D,r):
        return self.gate(-self.E[d][r] for d in D)

    def escape(self,D,r):
        k=(D,r)
        if k not in self.escape_cache:
            L=frozenset(self.gate((self.E[r][w],self.safe(D,w))) for w in self.V)-{-1}
            if 1 in L: v=1
            elif not L: v=-1
            elif len(L)==1: v=next(iter(L))
            elif L in self.unions: v=self.unions[L]
            else:
                v=self.var(); self.unions[L]=v; self.add([-v,*L])
            self.escape_cache[k]=v
        return self.escape_cache[k]

    def opening(self,C):
        if C not in self.W:
            W=self.W[C]={}
            # Every unused index is equivalent under the pointwise stabilizer of C.
            used={c%M for c in C}
            first=next(i for i in range(M) if i not in used)
            for r in self.V:
                if r%M not in used and r%M!=first: continue
                z=self.safe(C,r)
                if z!=-1:
                    W[r]=v=self.var(); self.add([-v,z])
            self.add(W.values())
        return self.W[C]

    def replies(self,C,r,B):
        used=sum(1<<i for i in {v%M for v in (*C,r)})
        # Fix the indices already present, and introduce new reply indices
        # in order of first use. All placements C -> D have a representative.
        def allowed(mask):
            unused=((1<<M)-1)^mask
            return self.arm_masks[mask|(unused&-unused)]
        for i in bits(B[C[0]]&allowed(used)):
            a=used|1<<(i%M)
            for j in bits(B[C[1]]&allowed(a)):
                h=B[r]&~(B[i]|B[j])
                for k in bits(B[C[2]]&allowed(a|1<<(j%M))):
                    if not h&~B[k]: yield (i,j,k)

    def learn(self,C,r,B):
        for Q in self.replies(C,r,B):
            move={self.E[c][q] for c,q in zip(C,Q)}-{1}
            self.add([-self.W[C][r]]+[-z for z in move]+[self.escape(tuple(sorted(set(Q))),r)])

    def __init__(self,p):
        self.p=p; self.V=range(p*M); self.F=(1<<(p*M))-1
        self.top=1; self.s=Cadical195(); self.s.add_clause([1])
        self.clauses=set(); self.gates={}; self.unions={}; self.escape_cache={}; self.W={}
        self.st=Counter(); self.free=set()
        self.arm_masks=[sum(h<<(a*M) for a in range(p)) for h in range(1<<M)]
        K=self.K={}
        for a,b in cwr(range(p),2):
            for same in (False,True):
                if a==b and same: z=1
                elif a<2 and b<2: z=1 if (a!=b and not same) else -1
                else: z=self.var()
                K[a,b,same]=z
        self.edgevars=self.top-1
        def lit(a,b,t): return K[min(a,b),max(a,b),t]
        self.E=[[lit(u//M,v//M,u%M==v%M) for v in self.V] for u in self.V]
        # Lex maximum of the pattern vector under each transposition of
        # interchangeable roles; a maximum under the whole group exists.
        for i,j in [(0,1),*combinations(range(2,p),2)]:
            swap=lambda a:j if a==i else i if a==j else a
            pre=1
            for (a,b,t),x in K.items():
                y=lit(swap(a),swap(b),t)
                if x==y: continue
                self.add([-pre,x,-y])
                z=self.var()
                self.add([-pre,-x,-y,z]); self.add([-pre,x,y,z]); pre=z
        for u in range(0,p*M,M):
            for v in [b*M+i for b in range(p) for i in (0,1) if b*M+i!=u]:
                self.add(self.gate((self.E[u][w],-self.E[v][w]))
                         for w in self.V if w not in (u,v))
        self.cs=profiles(p)
        for C in self.cs:
            if len(set(C))==3: self.add(self.safe(C,r) for r in self.V)

    def forbid_paths(self,A):
        count=0
        def visit(P,allow,nextidx):
            nonlocal count
            u=P[-1]
            if len(P)==6:
                old=len(self.clauses)
                self.add((-1 if j==i+1 else 1)*self.E[P[i]][P[j]] for i,j in combinations(range(6),2))
                count+=len(self.clauses)-old
                return
            avail=allow&A[u]&self.arm_masks[(1<<(nextidx+1))-1]
            new=allow&~(A[u]|(1<<u))
            for w in bits(avail):
                visit(P+(w,),new,max(nextidx,w%M+1))
                if count>=30: return
        for v in range(0,len(A),M):
            visit((v,),self.F^(1<<v),1)
            if count>=30: break
        return count

    def run(self,sec):
        stop=time.monotonic()+sec
        while time.monotonic()<stop:
            self.s.conf_budget(800); ans=self.s.solve_limited()
            if ans is None:
                self.st["budget_chunks"]+=1; continue
            if not ans: return "UNSAT"
            L=self.s.get_model(); self.st["visits"]+=1
            true=lambda z:z==1 or (z>1 and L[z-1]>0)
            B=[sum(1<<j for j,z in enumerate(row) if true(z)) for row in self.E]
            A=tuple(z^(1<<v) for v,z in enumerate(B))
            conn=flood(A)
            if conn!=self.F:
                self.add(self.E[i][j] for i in bits(conn) for j in bits(self.F^conn))
                self.st["cuts"]+=1; continue
            count=self.forbid_paths(A)
            if count:
                self.st["P6 clauses"]+=count; continue
            self.st["free visits"]+=1; self.free.add(A)
            assert all(A[i]&~B[j] for i,j in permutations(self.V,2))
            changed=False
            for C,W in self.W.items():
                r=next(i for i,v in W.items() if true(v))
                if next(self.replies(C,r,B),None) is not None:
                    old=len(self.clauses); self.learn(C,r,B); assert len(self.clauses)>old
                    changed=True; break
            if changed: continue
            initial=lambda C:self.F&~(B[C[0]]|B[C[1]]|B[C[2]])
            for C in sorted(self.cs,key=lambda c:initial(c).bit_count()):
                if C in self.W: continue
                rs=initial(C)&self.arm_masks[(1<<(2+max(c%M for c in C)))-1]
                if all(next(self.replies(C,r,B),None) is not None for r in bits(rs)):
                    self.opening(C)
                    for r in bits(rs): self.learn(C,r,B)
                    break
            else:
                print("ALL OPENINGS DEFEATED: m,p",M,self.p,"positive (role,role,same-index) entries",
                      [k for k,z in self.K.items() if true(z)],flush=True)
                fixedpoint(A,True); return "survivor"
        return "bounded"

start=time.monotonic()
for p,secs in [(2,2),(3,4),(4,12),(5,30),(6,60),(7,85),(8,76)]:
    q=Search(p)
    try:
        cap=min(secs,275-(time.monotonic()-start))
        if cap<=0: break
        status=q.run(cap)
        print("arms",M,"roles",p,"order",p*M,"edge vars",q.edgevars,"placement profiles",len(q.cs),
              status,dict(q.st),"distinct free",len(q.free),"learnt openings",len(q.W),
              "seconds cumulative",round(time.monotonic()-start,1),flush=True)
        if status=="survivor": break
    finally: q.s.delete()
```
