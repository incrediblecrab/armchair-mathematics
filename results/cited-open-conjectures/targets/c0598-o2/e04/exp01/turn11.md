```python
from itertools import combinations as comb, combinations_with_replacement as cwr, permutations, product
from functools import lru_cache
from collections import Counter
import time, numpy as np
from pysat.solvers import Cadical195

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def extend(A,t):
    return tuple(z|(((t>>i)&1)<<len(A)) for i,z in enumerate(A))+(t,)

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

root=tuple((1<<((i-1)%6))|(1<<((i+1)%6)) for i in range(6))
cases=[(a,b,extend(extend(root,a),b))
       for a in range(64) if not a&11 and not paths(extend(root,a),1)
       for b in range(64) if not b&9 and not paths(extend(extend(root,a),b),1)]
assert len(cases)==40
pairs6=list(comb(range(6),2))
P6bad={}
for P in permutations(range(6)):
    if P[0]>P[-1]: continue
    E={tuple(sorted(q)) for q in zip(P,P[1:])}
    for size in (4,5):
        h=sum(1<<i for i,q in enumerate(comb(range(size),2)) if q in E)
        L=tuple((u,v,-1 if (u,v) in E else 1) for u,v in pairs6 if v>=size)
        P6bad.setdefault((size,h),set()).add(L)

def flood(A,v,F):
    S=1<<v
    while True:
        t=S
        for i in bits(S): t|=A[i]&F
        if t==S: return S
        S=t

def game(A,full=False):
    n=len(A); V=range(n); F=(1<<n)-1; B=[a|1<<v for v,a in enumerate(A)]
    b=np.asarray(B,dtype=np.uint64)
    S=base=np.uint64(F)^(b[:,None,None]|b[None,:,None]|b[None,None,:])
    places=list(cwr(V,3))
    if full:
        assert flood(A,0,F)==F and all(A[u]&~B[v] for u,v in permutations(V,2))
        count=0
        for H in comb(V,6):
            m=sum(1<<i for i in H)
            if sorted((A[i]&m).bit_count() for i in H)==[1,1,2,2,2,2]:
                count+=flood(A,H[0],m)==m
        assert count==0
        print("independent P6 subset count",count,flush=True)
    for it in range(n**4+1):
        R=np.zeros_like(S)
        for r,z in enumerate(b):
            R |= ((S&z)!=0).astype(np.uint64)<<np.uint64(r)
        for ax in range(3):
            X=np.moveaxis(R,ax,0)
            R=np.moveaxis(np.stack([np.bitwise_and.reduce(X[list(bits(z))],axis=0)
                                    for z in B]),0,ax)
        U=base&R
        if not full: return U
        hist=Counter(int(U[c]).bit_count() for c in places)
        print("iteration",it+1,"placement histogram",sorted(hist.items()),flush=True)
        if it==0: assert 0 not in hist
        if np.array_equal(U,S):
            print("every placement has a fixed-point start",0 not in hist,flush=True)
            if 0 not in hist:
                print("fixed-point certificate: lex unordered triples with repetition, masks",
                      [int(U[c]) for c in places],flush=True)
            return U
        assert np.all((U&S)==U)
        S=U

class Search:
    def fresh(self): self.top+=1; return self.top

    def add(self,L):
        z=set(L)
        if 1 in z or any(-i in z for i in z): return
        self.s.add_clause(sorted(z-{-1},key=abs))

    def gate(self,L):
        k=tuple(sorted(set(L)-{1}))
        if -1 in k or any(-i in k for i in k): return -1
        if len(k)<2: return k[0] if k else 1
        if k not in self.g:
            v=self.fresh(); self.g[k]=v
            for z in k: self.s.add_clause([-v,z])
        return self.g[k]

    def safe(self,D,r):
        return self.gate(-self.E[d][r] for d in D)

    def escape(self,D,r):
        key=(D,r)
        if key not in self.e:
            L=set(self.gate((self.E[r][w],self.safe(D,w))) for w in self.V)-{-1}
            if 1 in L: v=1
            elif not L: v=-1
            elif len(L)==1: v=next(iter(L))
            else:
                v=self.fresh()
                self.add([-v,*L])
            self.e[key]=v
        return self.e[key]

    def opening(self,C):
        if C not in self.W:
            W=self.W[C]={}
            for r in self.V:
                z=self.safe(C,r)
                if z!=-1:
                    v=self.fresh(); W[r]=v; self.add([-v,z])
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
            self.add([-self.W[C][r]]+[-z for z in move]+[self.escape(D,r)])

    def learn(self,C,r,B):
        for Q in product(*(bits(B[c]) for c in C)):
            if not B[r]&~(B[Q[0]]|B[Q[1]]|B[Q[2]]): self.rule(C,r,Q)

    def __init__(self,n,A):
        self.top=1; self.s=Cadical195(); self.s.add_clause([1])
        self.g={}; self.e={}; self.W={}; self.rules=set(); self.stats=Counter()
        self.V=range(n); self.cs=list(cwr(self.V,3)); self.F=(1<<n)-1
        E=self.E=[[1]*n for _ in self.V]
        for i,j in comb(self.V,2):
            E[i][j]=E[j][i]=(1 if A[i]>>j&1 else -1) if j<8 else self.fresh()
        # Compile all path clauses with four or five specified core vertices.
        for h in (5,4):
            for I in comb(range(8),h):
                code=sum(((A[u]>>v)&1)<<k for k,(u,v) in enumerate(comb(I,2)))
                bad=P6bad.get((h,code),())
                if not bad: continue
                for X in comb(range(8,n),6-h):
                    J=I+X
                    for L in bad:
                        self.add(s*E[J[u]][J[v]] for u,v,s in L)
        for i,j in comb(range(8,n),2):
            p=1
            cols=[v for v in self.V if v not in (i,j)]
            for h in cols:
                a,b=E[i][h],E[j][h]; self.add([-p,a,-b])
                if h!=cols[-1]:
                    t=self.fresh()
                    self.add([-p,a,b,t]); self.add([-p,-a,-b,t]); p=t
        for i,j in permutations(self.V,2):
            self.add(self.gate((E[i][w],-E[j][w])) for w in self.V if w not in (i,j))
        for C in comb(self.V,3):
            self.add(self.safe(C,r) for r in self.V)
        for C,r in [((0,1,3),6),((0,3,6),7)]:
            self.W[C]={r:1}
            for Q in product(*[[q for q in self.V if E[c][q]!=-1] for c in C]):
                self.rule(C,r,Q)

    def run(self,stop):
        while time.monotonic()<stop:
            self.s.conf_budget(300); ok=self.s.solve_limited()
            if ok is None: continue
            if not ok: return "UNSAT"
            M=self.s.get_model()
            B=[sum(1<<v for v,z in enumerate(row) if z==1 or (z>1 and M[z-1]>0))
               for row in self.E]
            A=tuple(z^(1<<v) for v,z in enumerate(B))
            conn=flood(A,0,self.F); self.stats["models"]+=1
            if conn!=self.F:
                self.add(self.E[i][j] for i in bits(conn) for j in bits(self.F^conn))
                continue
            pp=paths(A,60)
            if pp:
                for P in pp:
                    self.add((-1 if j==i+1 else 1)*self.E[P[i]][P[j]] for i,j in pairs6)
                continue
            self.stats["free"]+=1
            U=game(A); wins=[C for C in self.cs if not U[C]]
            if not wins:
                print("SURVIVOR open adjacency masks",A,flush=True); game(A,True); return "survivor"
            changed=False
            for C,W in list(self.W.items()):
                r=next(i for i,v in W.items() if v==1 or M[v-1]>0)
                if not int(U[C])>>r&1:
                    old=len(self.rules); self.learn(C,r,B); assert len(self.rules)>old; changed=True
            new=[c for c in wins if c not in self.W]
            if new:
                C=min(new,key=lambda c:((self.F&~(B[c[0]]|B[c[1]]|B[c[2]])).bit_count(),c))
                self.opening(C)
                for r in bits(self.F&~(B[C[0]]|B[C[1]]|B[C[2]])): self.learn(C,r,B)
            else: assert changed
        return "bounded"

start=time.monotonic(); finish=start+273
for n,allot in [(16,123),(17,145)]:
    end=min(finish,time.monotonic()+allot)
    totals=Counter(); timed=[]; uns=[]; survivor=False
    for i,(a,b,A) in enumerate(cases):
        if time.monotonic()>=end: break
        # Reserve half the budget to resume harder cases with their learned clauses.
        stop=time.monotonic()+max(.15,(end-time.monotonic())/(2*len(cases)-i))
        q=Search(n,A)
        status=q.run(stop)
        if status=="bounded": timed.append((a,b,q)); continue
        totals.update(q.stats); q.s.delete()
        if status=="survivor": survivor=True; break
        uns.append((a,b))
    while timed and not survivor and time.monotonic()<end:
        a,b,q=timed.pop(0)
        stop=min(end,time.monotonic()+max(.4,(end-time.monotonic())/(len(timed)+1)))
        status=q.run(stop)
        if status=="bounded": timed.append((a,b,q)); continue
        totals.update(q.stats); q.s.delete()
        if status=="survivor": survivor=True; break
        uns.append((a,b))
    for a,b,q in timed: totals.update(q.stats); q.s.delete()
    print("order",n,"exhausted",len(uns),"of 40 core cases; unresolved",
          sorted(set((a,b) for a,b,A in cases)-set(uns)),
          "counts",dict(totals),"seconds cumulative",round(time.monotonic()-start,1),flush=True)
    if survivor: break
```
