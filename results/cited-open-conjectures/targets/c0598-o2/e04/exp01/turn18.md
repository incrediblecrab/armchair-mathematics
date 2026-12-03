```python
from itertools import combinations as comb, combinations_with_replacement as cwr, permutations, product
from collections import Counter
import time, numpy as np
from pysat.solvers import Cadical195

# Two cops initially on opposite hexagon vertices can move to ANY
# opposite pair in one turn. For the third cop x and proposed start r,
# the requirements for all three target pairs are shared across the
# three source pairs. Only exterior vertices can be escapes.
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

remaining={(0,b) for b in (18,20,22,34,36,38,50,52,54)}
remaining.update([(36,0),(36,36),(52,0)])
N=17; V=range(N); ext=range(6,N); F=(1<<N)-1
places=list(cwr(V,3)); ij=list(comb(range(6),2))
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
    for v in V:
        visit((v,),F^(1<<v))
        if len(out)==cap: break
    return out

bad={}
for P in permutations(range(6)):
    if P[0]>P[-1]: continue
    e={tuple(sorted(q)) for q in zip(P,P[1:])}
    for size in (4,5):
        h=sum(1<<i for i,q in enumerate(comb(range(size),2)) if q in e)
        L=tuple((u,v,-1 if (u,v) in e else 1) for u,v in ij if v>=size)
        bad.setdefault((size,h),set()).add(L)

def flood(A,v,m):
    seen=1<<v
    while True:
        t=seen
        for w in bits(seen): t|=A[w]&m
        if t==seen: return t
        seen=t

def audit(A):
    B=[a|1<<v for v,a in enumerate(A)]
    assert flood(A,0,F)==F
    assert all(A[i]&~B[j] for i,j in permutations(V,2))
    assert all(bool(A[i]>>j&1)==((i-j)%6 in (1,5)) for i,j in ij)
    count=0
    for H in comb(V,6):
        m=sum(1<<i for i in H)
        if sorted((A[i]&m).bit_count() for i in H)==[1,1,2,2,2,2]:
            count+=(flood(A,H[0],m)==m)
    assert count==0
    print("independent P6 count",count,"rows",A,flush=True)
    b=np.asarray(B,dtype=np.uint64)
    S=base=np.uint64(F)^(b[:,None,None]|b[None,:,None]|b[None,None,:])
    for it in range(N**4+1):
        H=Counter(int(S[c]).bit_count() for c in places)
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
            if 0 not in H: print("CERT lex cop multisets, robber masks",[int(S[c]) for c in places],flush=True)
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

    def OR(self,L): return -self.AND(-z for z in L)

    def W(self,C):
        if C not in self.Ws:
            w=self.Ws[C]={}
            for r in V:
                z=self.AND(-self.E[c][r] for c in C)
                if z!=-1:
                    w[r]=v=self.var(); self.add([-v,z])
            self.add(w.values())
        return self.Ws[C]

    def esc(self,D,r):
        key=(D,r)
        if key not in self.e:
            self.e[key]=self.OR(self.AND([self.E[r][w],*(-self.E[d][w] for d in D)]) for w in V)
        return self.e[key]

    def rule(self,C,r,Q):
        D=tuple(sorted(set(Q)))
        if set(D)<=set(C): return
        move=tuple(sorted({self.E[c][d] for c,d in zip(C,Q)}-{1}))
        if -1 in move: return
        key=(C,r,D,move)
        if key in self.rules: return
        self.rules.add(key)
        self.add([-self.W(C)[r],*(-x for x in move),self.esc(D,r)])

    def cover(self,C,r,B,learn=False):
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

    def __init__(self,a,b,valid):
        self.s=Cadical195(); self.s.add_clause([1]); self.top=1
        self.g={}; self.e={}; self.rules=set(); self.st=Counter()
        self.Ws={(0,1,3):{6:1},(0,3,6):{7:1}}
        E=self.E=[[1]*N for _ in V]
        for i,j in comb(V,2):
            E[i][j]=E[j][i]=((1 if (i-j)%6 in (1,5) else -1) if j<6 else
                              (1 if (a,b)[j-6]>>i&1 else -1) if j<8 else self.var())
        for size in (4,5):
            for I in comb(range(8),size):
                h=sum(1<<k for k,(i,j) in enumerate(comb(I,2)) if E[i][j]==1)
                Ls=bad.get((size,h),())
                if not Ls: continue
                for X in comb(range(8,N),6-size):
                    J=I+X
                    for L in Ls: self.add(s*E[J[u]][J[v]] for u,v,s in L)
        for i,j in comb(range(8,N),2):
            p=1
            for h in V:
                if h in (i,j): continue
                x,y=E[i][h],E[j][h]; self.add([-p,x,-y])
                z=self.var(); self.add([-p,x,y,z]); self.add([-p,-x,-y,z]); p=z
        for u,v in permutations(V,2):
            self.add(self.AND((E[u][w],-E[v][w])) for w in V if w not in (u,v))
        for C in comb(V,3):
            self.add(self.AND(-E[c][r] for c in C) for r in V)

        # H[r,d] must be true if d is reachable by the third cop from
        # its start x and the robber is certified safe at r. It means
        # that EACH of the three target pairs leaves an escape with d.
        H={(r,d):self.AND(self.esc(tuple(sorted({h,h+3,d})),r) for h in range(3))
           for r in ext for d in V}
        for x in V:
            by_r={}
            for h in range(3):
                C=tuple(sorted((h,h+3,x)))
                for r,z in self.W(C).items():
                    assert r>=6
                    by_r.setdefault(r,[]).append(z)
            for r,L in by_r.items():
                z=self.OR(L)
                for d in V: self.add([-z,-E[x][d],H[r,d]])

        M={}
        def mask(r,m):
            if (r,m) not in M: M[r,m]=self.AND(E[r][i] if m>>i&1 else -E[r][i] for i in range(6))
            return M[r,m]
        for h in range(6):
            for sign in (-1,1):
                orient=[(h+sign*i)%6 for i in range(6)]
                def rot(m): return sum(((m>>i)&1)<<v for i,v in enumerate(orient))
                table={}
                for u,v in valid: table.setdefault(rot(u),set()).add(rot(v))
                C=tuple(sorted(orient[i] for i in (0,1,3)))
                for r,p in self.W(C).items():
                    choices=[(mask(r,u),vs) for u,vs in table.items()]
                    self.add([-p,*[z for z,_ in choices]])
                    if all(z==-1 for z,_ in choices): continue
                    D=tuple(sorted((orient[0],orient[3],r)))
                    for s,q in self.W(D).items():
                        for z,vs in choices:
                            if z!=-1: self.add([-p,-q,-z,*[mask(s,v) for v in vs]])
        for C,r in [((0,1,3),6),((0,3,6),7)]:
            for Q in product(*[[q for q in V if E[c][q]!=-1] for c in C]):
                self.rule(C,r,Q)

    def run(self,stop):
        while time.monotonic()<stop:
            self.s.conf_budget(300); ok=self.s.solve_limited()
            if ok is None: continue
            if not ok: return "UNSAT"
            M=self.s.get_model(); self.st["models"]+=1
            B=[sum(1<<v for v,z in enumerate(row) if z==1 or (z>1 and M[z-1]>0))
               for row in self.E]
            A=tuple(z^(1<<v) for v,z in enumerate(B))
            conn=flood(A,0,F)
            if conn!=F:
                self.add(self.E[i][j] for i in bits(conn) for j in bits(F^conn))
                continue
            pp=path6(A,70)
            for P in pp: self.add((-1 if j==i+1 else 1)*self.E[P[i]][P[j]] for i,j in ij)
            if pp: continue
            self.st["P6-free visits"]+=1
            changed=False
            for C,W in self.Ws.items():
                r=next(i for i,v in W.items() if v==1 or M[v-1]>0)
                if self.cover(C,r,B):
                    before=len(self.rules); self.cover(C,r,B,True)
                    assert len(self.rules)>before
                    changed=True; break
            if changed: continue
            initial=lambda c:F&~(B[c[0]]|B[c[1]]|B[c[2]])
            for C in sorted(places,key=lambda c:initial(c).bit_count()):
                if C in self.Ws: continue
                if all(self.cover(C,r,B) for r in bits(initial(C))):
                    self.W(C)
                    for r in bits(initial(C)): self.cover(C,r,B,True)
                    break
            else:
                print("SURVIVOR open adjacency masks",A,flush=True); audit(A); return "survivor"
        return "bounded"

start=time.monotonic(); deadline=start+270; sums=Counter(); hit=False
for pair in sorted(remaining,key=lambda p:(-sum(x.bit_count() for x in p),p)):
    q=Search(*pair,remaining)
    try:
        cap=min(deadline,time.monotonic()+max(2,(deadline-time.monotonic())/
                                                (12-sums["runs"])))
        status=q.run(cap); sums.update(q.st); sums["runs"]+=1
        if status=="UNSAT": remaining.remove(pair)
        elif status=="survivor": hit=True
        print("anchor masks",pair,status,dict(q.st),"remaining",len(remaining),
              "elapsed",round(time.monotonic()-start,1),flush=True)
    finally: q.s.delete()
    if hit or time.monotonic()>=deadline: break
print("order 17 unresolved",sorted(remaining),"aggregate",dict(sums),flush=True)
```
