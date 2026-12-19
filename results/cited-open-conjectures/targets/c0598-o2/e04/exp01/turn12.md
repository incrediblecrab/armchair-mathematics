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

def paths(A,cap):
    out=[]
    def visit(P,allow):
        u=P[-1]
        if len(P)==6:
            if P[0]<u: out.append(P)
            return
        nxt=allow&A[u]; rest=allow&~(A[u]|(1<<u))
        for w in bits(nxt):
            visit(P+(w,),rest)
            if len(out)==cap: return
    for v in range(len(A)):
        visit((v,),((1<<len(A))-1)^(1<<v))
        if len(out)==cap: break
    return out

pairs=list(comb(range(6),2))
templates={}
for P in permutations(range(6)):
    if P[0]>P[-1]: continue
    e={tuple(sorted(q)) for q in zip(P,P[1:])}
    for size in (4,5):
        h=sum(1<<i for i,q in enumerate(comb(range(size),2)) if q in e)
        L=tuple((u,v,-1 if (u,v) in e else 1) for u,v in pairs if v>=size)
        templates.setdefault((size,h),set()).add(L)

def audit(A):
    n=len(A); V=range(n); F=(1<<n)-1; B=[a|1<<v for v,a in enumerate(A)]
    assert all(not (a>>i&1) for i,a in enumerate(A))
    assert all((A[i]>>j&1)==(A[j]>>i&1) for i,j in comb(V,2))
    assert all(bool(A[i]>>j&1)==((i-j)%6 in (1,5)) for i,j in comb(range(6),2))
    assert all(A[i]&~B[j] for i,j in permutations(V,2))
    def flood(i,m):
        seen=1<<i
        while True:
            new=seen
            for v in bits(seen): new|=A[v]&m
            if new==seen: return seen
            seen=new
    assert flood(0,F)==F
    count=0
    for I in comb(V,6):
        m=sum(1<<i for i in I)
        if sorted((A[i]&m).bit_count() for i in I)==[1,1,2,2,2,2]:
            count+=(flood(I[0],m)==m)
    assert count==0
    print("subset P6 count",count,"adjacency rows",A,flush=True)
    b=np.asarray(B,dtype=np.uint64)
    S=base=np.uint64(F)^(b[:,None,None]|b[None,:,None]|b[None,None,:])
    for it in range(n**4+1):
        H=Counter(int(S[C]).bit_count() for C in cwr(V,3))
        print("FP",it,"safe-start histogram",sorted(H.items()),flush=True)
        if it==1: assert 0 not in H
        R=np.zeros_like(S)
        for r,z in enumerate(b):
            R |= ((S&z)!=0).astype(np.uint64)<<np.uint64(r)
        for ax in range(3):
            X=np.moveaxis(R,ax,0)
            R=np.moveaxis(np.stack([np.bitwise_and.reduce(X[list(bits(z))],axis=0)
                                    for z in B]),0,ax)
        U=base&R
        if np.array_equal(U,S):
            print("every triple admits infinite evasion",0 not in H,flush=True)
            if 0 not in H:
                print("certificate lex cop triples with repetition, robber masks",
                      [int(S[C]) for C in cwr(V,3)],flush=True)
            return
        assert np.all((U&S)==U)
        S=U

class Part:
    def var(self): self.top+=1; return self.top

    def add(self,L):
        z=set(L)
        if 1 in z or any(-i in z for i in z): return
        self.s.add_clause(sorted(z-{-1},key=abs))

    def AND(self,L):
        k=tuple(sorted(set(L)-{1}))
        if -1 in k or any(-i in k for i in k): return -1
        if len(k)<2: return k[0] if k else 1
        if k not in self.g:
            v=self.var(); self.g[k]=v
            for x in k: self.s.add_clause([-v,x])
        return self.g[k]

    def OR(self,L):
        k=tuple(sorted(set(L)-{-1}))
        if 1 in k: return 1
        if len(k)<2: return k[0] if k else -1
        if k not in self.o:
            v=self.var(); self.o[k]=v; self.s.add_clause([-v,*k])
        return self.o[k]

    def safe(self,C,r): return self.AND(-self.E[c][r] for c in C)

    def W(self,C):
        if C not in self.choices:
            W=self.choices[C]={}
            for r in self.V:
                z=self.safe(C,r)
                if z!=-1:
                    W[r]=v=self.var(); self.add([-v,z])
            self.add(W.values())
        return self.choices[C]

    def esc(self,D,r):
        key=(D,r)
        if key not in self.escape:
            self.escape[key]=self.OR(self.AND((self.E[r][w],self.safe(D,w))) for w in self.V)
        return self.escape[key]

    def rule(self,C,r,Q):
        D=tuple(sorted(set(Q)))
        if set(D)<=set(C): return
        v=self.W(C)[r]
        move={self.E[c][d] for c,d in zip(C,Q)}-{1}
        if -1 in move: return
        self.add([-v,*(-m for m in move),self.esc(D,r)])

    def init_anch(self,C,r):
        self.choices[C]={r:1}
        for Q in product(*[[v for v in self.V if self.E[c][v]!=-1] for c in C]):
            self.rule(C,r,Q)

    def __init__(self,n,z):
        self.s=Cadical195(); self.s.add_clause([1]); self.top=1
        self.V=range(n); self.cs=list(cwr(self.V,3)); self.F=(1<<n)-1
        self.choices={}; self.g={}; self.o={}; self.escape={}; self.st=Counter()
        # z is the TOTAL number of root-anticomplete vertices. In the
        # remaining core (0,0) these include the distinguished 6 and 7.
        Z=set(range(6,6+z)); T=set(range(6+z,n))
        E=self.E=[[1]*n for _ in self.V]
        for i,j in comb(self.V,2):
            E[i][j]=E[j][i]=((1 if (i-j)%6 in (1,5) else -1) if j<6 else
                               -1 if (i<6 and j in Z) or (i,j)==(6,7) else self.var())
        for v in T: self.add(E[v][:6])
        # Each color class is interchangeable except its named vertices.
        for group in (sorted(Z-{6,7}),sorted(T)):
            for i,j in comb(group,2):
                pref=1; cols=[v for v in self.V if v not in (i,j)]
                for h in cols:
                    a,b=E[i][h],E[j][h]
                    if a==b: continue
                    self.add([-pref,a,-b]); t=self.var()
                    self.add([-pref,-a,-b,t]); self.add([-pref,a,b,t]); pref=t
        for size in (4,5):
            for I in comb(range(8),size):
                h=sum(1<<p for p,(u,v) in enumerate(comb(I,2)) if E[u][v]==1)
                Ls=templates.get((size,h),())
                if not Ls: continue
                for X in comb(range(8,n),6-size):
                    J=I+X
                    for L in Ls: self.add(s*E[J[u]][J[v]] for u,v,s in L)
        for u,v in permutations(self.V,2):
            self.add(self.AND((E[u][w],-E[v][w])) for w in self.V if w not in (u,v))
        for C in comb(self.V,3): self.add(self.safe(C,r) for r in self.V)
        # In a connected P6-free graph each pair has a common midpoint
        # within two steps of both ends (its shortest path has <=4 edges).
        two=[[1]*n for _ in self.V]
        for u,v in comb(self.V,2):
            two[u][v]=two[v][u]=self.OR(self.AND((E[u][w],E[w][v])) for w in self.V)
        for u,v in comb(self.V,2):
            self.add(self.AND((two[u][w],two[v][w])) for w in self.V)
        self.init_anch((0,1,3),6); self.init_anch((0,3,6),7)
        if n==16:
            # Turn 11 excluded all non-(0,0) anchor mask pairs on 16
            # vertices. This applies under EVERY labeling of the root.
            # For each orientation, demand both surviving starts in Z.
            seen=set()
            for h in range(6):
                for d in (1,-1):
                    C=tuple(sorted((h,(h+d)%6,(h+3)%6)))
                    if C in seen: continue
                    seen.add(C); W=self.W(C)
                    for r,v in W.items():
                        if r not in Z: self.add([-v]); continue
                        D=tuple(sorted((h,(h+3)%6,r))); V=self.W(D)
                        self.add([-v]+[w for s,w in V.items() if s in Z])
                    for r in Z:
                        if r not in W: continue
                        for Q in product(*[[u for u in range(6) if E[c][u]==1] for c in C]):
                            self.rule(C,r,Q)

    def cover(self,C,r,B,first):
        for i in bits(B[C[0]]):
            p=B[r]&~B[i]
            for j in bits(B[C[1]]):
                h=p&~B[j]
                for k in bits(B[C[2]]):
                    if h&~B[k]: continue
                    if first: return True
                    self.rule(C,r,(i,j,k))
        return False

    def run(self,stop):
        while time.monotonic()<stop:
            self.s.conf_budget(350); ok=self.s.solve_limited()
            if ok is None: continue
            if not ok: return "UNSAT"
            M=self.s.get_model(); self.st["models"]+=1
            B=[sum(1<<j for j,z in enumerate(row) if z==1 or (z>1 and M[z-1]>0))
               for row in self.E]
            A=tuple(z^(1<<v) for v,z in enumerate(B))
            pp=paths(A,60)
            if pp:
                for P in pp: self.add((-1 if j==i+1 else 1)*self.E[P[i]][P[j]] for i,j in pairs)
            else: self.st["P6-free visits"]+=1
            changed=False
            # Learn reply constraints even from graphs containing paths:
            # the guarded rules are valid independently of P6-freeness.
            for C,W in list(self.choices.items()):
                r=next(i for i,v in W.items() if v==1 or M[v-1]>0)
                if self.cover(C,r,B,True):
                    self.cover(C,r,B,False); changed=True; self.st["selected start refuted"]+=1
                    break
            if pp or changed: continue
            safe=lambda C:self.F&~(B[C[0]]|B[C[1]]|B[C[2]])
            for C in sorted(self.cs,key=lambda c:safe(c).bit_count()):
                if C in self.choices: continue
                R=safe(C)
                if all(self.cover(C,r,B,True) for r in bits(R)):
                    self.W(C)
                    for r in bits(R): self.cover(C,r,B,False)
                    self.st["new winning opening"]+=1; break
            else:
                print("SURVIVOR open adjacency masks",A,flush=True)
                audit(A); return "survivor"
        return "bounded"

start=time.monotonic(); deadline=start+271
for n in (16,17):
    # z=n-6 disconnects the root and is impossible.
    pending=[]; finished=[]; sums=Counter(); hit=False
    limit=deadline if n==17 else min(deadline,start+184)
    for z in range(2,n-6):
        q=Part(n,z)
        s=q.run(min(limit,time.monotonic()+3.5))
        if s=="bounded": pending.append((z,q)); continue
        sums.update(q.st); q.s.delete(); finished.append(z)
        if s=="survivor": hit=True; break
    while pending and not hit and time.monotonic()<limit:
        z,q=pending.pop(0)
        s=q.run(min(limit,time.monotonic()+max(2,(limit-time.monotonic())/(1+len(pending)))))
        if s=="bounded": pending.append((z,q)); continue
        sums.update(q.st); q.s.delete(); finished.append(z)
        if s=="survivor": hit=True; break
    for z,q in pending: sums.update(q.st); q.s.delete()
    print("order",n,"(0,0) partition, total root-anticomplete vertices; exhausted",sorted(finished),
          "unresolved",sorted(z for z,_ in pending),"visits",dict(sums),"elapsed",
          round(time.monotonic()-start,1),flush=True)
    if hit: break
```
