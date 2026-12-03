```python
from itertools import combinations as comb, combinations_with_replacement as cwr, permutations, product
from collections import Counter
import time, numpy as np
from pysat.solvers import Cadical195
from pysat.card import CardEnc, EncType

# Apply turn 16's necessary condition to every pair of stationary cops.
# Unconditionally require >=4 uncovered vertices. If exactly four, learn
# their possible induced graph and the necessary distances within it.
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

pairs6=list(comb(range(6),2))
bad={}
for P in permutations(range(6)):
    if P[0]>P[-1]: continue
    e={tuple(sorted(q)) for q in zip(P,P[1:])}
    for size in (4,5):
        h=sum(1<<i for i,q in enumerate(comb(range(size),2)) if q in e)
        L=tuple((u,v,-1 if (u,v) in e else 1) for u,v in pairs6 if v>=size)
        bad.setdefault((size,h),set()).add(L)

def path6(A,cap):
    out=[]
    def visit(P,allow):
        u=P[-1]
        if len(P)==6:
            if P[0]<u: out.append(P)
            return
        rest=allow&~(A[u]|(1<<u))
        for w in bits(A[u]&allow):
            visit(P+(w,),rest)
            if len(out)==cap: return
    F=(1<<len(A))-1
    for v in range(len(A)):
        visit((v,),F^(1<<v))
        if len(out)==cap: break
    return out

def flood(A,v,m):
    seen=1<<v
    while True:
        t=seen
        for w in bits(seen): t|=A[w]&m
        if t==seen: return t
        seen=t

def audit(A):
    n=len(A); V=range(n); F=(1<<n)-1; B=[a|1<<v for v,a in enumerate(A)]
    assert flood(A,0,F)==F and all(A[i]&~B[j] for i,j in permutations(V,2))
    assert all(bool(A[i]>>j&1)==((i-j)%6 in (1,5)) for i,j in pairs6)
    count=0
    for I in comb(V,6):
        m=sum(1<<i for i in I)
        if sorted((A[i]&m).bit_count() for i in I)==[1,1,2,2,2,2]:
            count+=(flood(A,I[0],m)==m)
    print("independent P6 count",count,"rows",A,flush=True)
    assert not count
    b=np.asarray(B,dtype=np.uint64)
    S=base=np.uint64(F)^(b[:,None,None]|b[None,:,None]|b[None,None,:])
    for it in range(n**4+1):
        H=Counter(int(S[c]).bit_count() for c in cwr(V,3))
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
        assert np.all((U&S)==U)
        if np.array_equal(U,S):
            print("every triple admits infinite evasion",0 not in H,flush=True)
            if 0 not in H:
                print("certificate: unordered triples with repetition, lex order, robber masks",
                      [int(S[c]) for c in cwr(V,3)],flush=True)
            return
        S=U

class Search:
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
            for z in k: self.s.add_clause([-v,z])
            self.s.add_clause([v,*(-z for z in k)])
        return self.g[k]

    def safe(self,C,r): return self.AND(-self.E[c][r] for c in C)

    def W(self,C):
        if C not in self.open:
            w=self.open[C]={}
            for r in self.V:
                z=self.safe(C,r)
                if z!=-1:
                    w[r]=v=self.var(); self.add([-v,z])
            self.add(w.values())
        return self.open[C]

    def rule(self,C,r,Q):
        D=tuple(sorted(set(Q)))
        if set(D)<=set(C): return
        move=tuple(sorted({self.E[c][d] for c,d in zip(C,Q)}-{1}))
        if -1 in move: return
        key=(C,r,D,move)
        if key in self.rules: return
        self.rules.add(key)
        if (D,r) not in self.e:
            self.e[D,r]=-self.AND(-self.AND((self.E[r][w],self.safe(D,w))) for w in self.V)
        self.add([-self.W(C)[r],*(-x for x in move),self.e[D,r]])

    def trap(self,C,r,B,learn=False):
        found=False
        for i in bits(B[C[0]]):
            p=B[r]&~B[i]
            for j in bits(B[C[1]]):
                h=p&~B[j]
                for k in bits(B[C[2]]):
                    if h&~B[k]: continue
                    if not learn: return True
                    found=True; self.rule(C,r,(i,j,k))
        return found

    def __init__(self,n,a,b):
        self.s=Cadical195(); self.s.add_clause([1]); self.top=1
        self.g={}; self.e={}; self.rules=set(); self.st=Counter()
        self.V=V=range(n); self.cs=list(cwr(V,3)); self.F=(1<<n)-1
        self.open={(0,1,3):{6:1},(0,3,6):{7:1}}
        E=self.E=[[1]*n for _ in V]
        for i,j in comb(V,2):
            E[i][j]=E[j][i]=((1 if (i-j)%6 in (1,5) else -1) if j<6 else
                              (1 if (a,b)[j-6]>>i&1 else -1) if j<8 else self.var())
        for size in (4,5):
            for I in comb(range(8),size):
                h=sum(1<<k for k,(i,j) in enumerate(comb(I,2)) if E[i][j]==1)
                Ls=bad.get((size,h),())
                if not Ls: continue
                for X in comb(range(8,n),6-size):
                    J=I+X
                    for L in Ls: self.add(s*E[J[u]][J[v]] for u,v,s in L)
        for i,j in comb(range(8,n),2):
            p=1
            for h in V:
                if h in (i,j): continue
                x,y=E[i][h],E[j][h]
                self.add([-p,x,-y])
                z=self.var(); self.add([-p,x,y,z]); self.add([-p,-x,-y,z]); p=z
        for i,j in permutations(V,2):
            self.add(self.AND((E[i][w],-E[j][w])) for w in V if w not in (i,j))
        for D in comb(V,2):
            lits=[self.safe(D,r) for r in V]
            k=4-lits.count(1); lits=[v for v in lits if abs(v)>1]
            if k<=0: continue
            if len(lits)<k: self.add([]); continue
            cnf=CardEnc.atleast(lits,bound=k,top_id=self.top,encoding=EncType.seqcounter)
            self.top=max(cnf.nv,self.top)
            for L in cnf.clauses: self.s.add_clause(L)
        for C in comb(V,3): self.add(self.safe(C,r) for r in V)
        for C,r in [((0,1,3),6),((0,3,6),7)]:
            for Q in product(*[[q for q in V if E[c][q]!=-1] for c in C]):
                self.rule(C,r,Q)

    def quartet(self,B):
        E=self.E; added=0
        for i,j in comb(self.V,2):
            X=self.F&~(B[i]|B[j])
            assert X.bit_count()>=4
            if X.bit_count()!=4: continue
            H=tuple(bits(X))
            deg={v:(B[v]&X).bit_count()-1 for v in H}
            seq=sorted(deg.values())
            # If no vertex outside H becomes uncovered, either H is still
            # exactly the uncovered set, or fewer than four are uncovered.
            guard=[self.safe((i,j),r) for r in bits(self.F^X)]
            pat=[-E[u][v] if B[u]>>v&1 else E[u][v] for u,v in comb(H,2)]
            if seq not in ([0,0,0,0],[0,1,1,2],[2,2,2,2]):
                self.add(guard+pat); added+=1; continue
            if seq==[2,2,2,2]: continue
            for u,v in comb(H,2):
                if seq!=[0,0,0,0] and (deg[u]!=0 and deg[v]!=0): continue
                # In each allowed independent metric all pairs are at
                # distance >=3. In P3+K1 the isolated vertex is >=3
                # from both ends and >=4 from the middle.
                for w in bits(B[u]&B[v]):
                    self.add(guard+pat+[-E[u][w],-E[v][w]]); added+=1
                if seq==[0,1,1,2] and max(deg[u],deg[v])==2:
                    for w in bits(B[u]):
                        for t in bits(B[v]&B[w]):
                            self.add(guard+pat+[-E[u][w],-E[w][t],-E[t][v]]); added+=1
        return added

    def run(self,stop):
        while time.monotonic()<stop:
            self.s.conf_budget(300); ok=self.s.solve_limited()
            if ok is None: continue
            if not ok: return "UNSAT"
            M=self.s.get_model(); self.st["models"]+=1
            B=[sum(1<<v for v,z in enumerate(row) if z==1 or (z>1 and M[z-1]>0))
               for row in self.E]
            A=tuple(z^(1<<v) for v,z in enumerate(B))
            conn=flood(A,0,self.F)
            if conn!=self.F:
                self.add(self.E[i][j] for i in bits(conn) for j in bits(self.F^conn))
                continue
            pp=path6(A,60)
            for P in pp:
                self.add((-1 if j==i+1 else 1)*self.E[P[i]][P[j]] for i,j in pairs6)
            if not pp: self.st["free visits"]+=1
            added=self.quartet(B); self.st["quartet cuts"]+=added
            if pp or added: continue
            for C,W in self.open.items():
                r=next(i for i,v in W.items() if v==1 or M[v-1]>0)
                if self.trap(C,r,B):
                    before=len(self.rules); self.trap(C,r,B,True)
                    assert len(self.rules)>before
                    break
            else:
                safe=lambda c:self.F&~(B[c[0]]|B[c[1]]|B[c[2]])
                for C in sorted(self.cs,key=lambda c:safe(c).bit_count()):
                    if C in self.open: continue
                    if all(self.trap(C,r,B) for r in bits(safe(C))):
                        self.W(C)
                        for r in bits(safe(C)): self.trap(C,r,B,True)
                        break
                else:
                    print("SURVIVOR open adjacency masks",A,flush=True)
                    audit(A); return "survivor"
        return "bounded"

remaining=[(0,b) for b in (18,20,22,34,36,38,50,52,54)]
remaining += [(36,b) for b in (0,18,36,38,52,54)]+[(52,b) for b in (0,36,52)]
start=time.monotonic(); deadline=start+269
done=[]; pending=[]; hit=False; totals=Counter()
for a,b in sorted(remaining,key=lambda p:-sum(x.bit_count() for x in p)):
    q=Search(17,a,b)
    status=q.run(min(deadline,time.monotonic()+3.8))
    if status=="bounded": pending.append((a,b,q)); continue
    totals.update(q.st); q.s.delete()
    if status=="survivor": hit=True; break
    done.append((a,b))
print("first sweep exhausted",done,"elapsed",round(time.monotonic()-start,1),flush=True)
while pending and not hit and time.monotonic()<deadline:
    a,b,q=pending.pop(0)
    status=q.run(min(deadline,time.monotonic()+max(2,(deadline-time.monotonic())/
                                                    (1+len(pending)))))
    if status=="bounded": pending.append((a,b,q)); continue
    totals.update(q.st); q.s.delete()
    if status=="survivor": hit=True; break
    done.append((a,b))
for a,b,q in pending: totals.update(q.st); q.s.delete()
print("order 17, newly exhausted",sorted(done),"still unresolved",
      sorted((a,b) for a,b,q in pending),"visits",dict(totals),
      "elapsed",round(time.monotonic()-start,1),flush=True)
```
