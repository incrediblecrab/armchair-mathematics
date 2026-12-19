```python
from itertools import combinations as comb, combinations_with_replacement as cwr, permutations, product
from collections import Counter
import time, numpy as np
from pysat.solvers import Cadical195

# The eight remaining ordered mask pairs have a simpler description:
# a zero first mask requires a second mask containing an antipodal pair;
# a nonzero first mask requires BOTH masks to equal the same antipodal pair.
# Split on whether ANY oriented parent opening has a surviving nonzero
# start. In the zero-only branch the root keeps its full dihedral symmetry.
n=17
V=range(n); ext=range(6,n); F=(1<<n)-1
places=list(cwr(V,3)); ij=list(comb(range(6),2))

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def path6(A,cap):
    out=[]
    def visit(P,allow):
        u=P[-1]
        if len(P)==6:
            if P[0]<u: out.append(P)
            return
        rest=allow&~(A[u]|(1<<u))
        for w in bits(allow&A[u]):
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
    assert flood(A,0,F)==F and all(A[i]&~B[j] for i,j in permutations(V,2))
    assert all(bool(A[i]>>j&1)==((i-j)%6 in (1,5)) for i,j in ij)
    count=0
    for H in comb(V,6):
        m=sum(1<<v for v in H)
        if sorted((A[i]&m).bit_count() for i in H)==[1,1,2,2,2,2]:
            count+=(flood(A,H[0],m)==m)
    print("independent P6 count",count,"rows",A,flush=True)
    assert not count
    b=np.asarray(B,dtype=np.uint64)
    S=base=np.uint64(F)^(b[:,None,None]|b[None,:,None]|b[None,None,:])
    for it in range(n**4+1):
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
            if 0 not in H: print("CERT lex triples with repetition, robber masks",[int(S[c]) for c in places],flush=True)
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
        return self.g[k]

    def OR(self,L):
        k=tuple(sorted(set(L)-{-1}))
        if 1 in k: return 1
        if len(k)<2: return k[0] if k else -1
        if k not in self.o:
            v=self.var(); self.o[k]=v; self.s.add_clause([-v,*k])
        return self.o[k]

    def W(self,C):
        if C not in self.ws:
            W=self.ws[C]={}
            for r in V:
                if C in self.parents and self.mode=="zero" and r not in self.Z: continue
                z=self.AND(-self.E[c][r] for c in C)
                if z!=-1:
                    W[r]=v=self.var(); self.add([-v,z])
            self.add(W.values())
        return self.ws[C]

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
        if key not in self.rules:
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

    def __init__(self,mode,z):
        self.mode=mode; named=(mode=="nonzero"); core=8 if named else 6
        self.Z=Z=set(range(core,core+z))
        rest=list(range(core+z,n))
        self.top=1; self.s=Cadical195(); self.s.add_clause([1])
        self.g={}; self.o={}; self.e={}; self.rules=set(); self.st=Counter()
        self.parents={}
        for h in range(6):
            for d in (-1,1):
                C=tuple(sorted((h,(h+d)%6,(h+3)%6)))
                self.parents[C]=(h%3,(h+2*d)%3)
        self.ws={(0,1,3):{6:1},(0,3,6):{7:1}} if named else {}
        E=self.E=[[1]*n for _ in V]
        for i,j in comb(V,2):
            E[i][j]=E[j][i]=((1 if (i-j)%6 in (1,5) else -1) if j<6 else
                              (1 if 36>>i&1 else -1) if named and j<8 else
                              -1 if i<6 and j in Z else self.var())
        for v in rest: self.add(E[v][:6])
        for group in (sorted(Z),rest):
            for i,j in comb(group,2):
                p=1
                for h in V:
                    if h in (i,j): continue
                    x,y=E[i][h],E[j][h]
                    if x==y: continue
                    self.add([-p,x,-y])
                    t=self.var(); self.add([-p,x,y,t]); self.add([-p,-x,-y,t]); p=t
        if not named and rest:
            for m in range(64):
                seq=tuple((m>>i)&1 for i in range(6))
                if any(seq<tuple(seq[(k+d*i)%6] for i in range(6))
                       for k in range(6) for d in (-1,1)):
                    self.add(-E[rest[0]][i] if seq[i] else E[rest[0]][i] for i in range(6))
        for size in (4,5):
            for I in comb(range(core),size):
                h=sum(1<<k for k,(i,j) in enumerate(comb(I,2)) if E[i][j]==1)
                Ls=bad.get((size,h),())
                if not Ls: continue
                for X in comb(range(core,n),6-size):
                    J=I+X
                    for L in Ls: self.add(s*E[J[u]][J[v]] for u,v,s in L)
        for u,v in permutations(V,2):
            self.add(self.AND((E[u][w],-E[v][w])) for w in V if w not in (u,v))
        for C in comb(V,3): self.add(self.AND(-E[c][r] for c in C) for r in V)
        self.masks={}
        def pairmask(v,j):
            key=(v,j)
            if key not in self.masks:
                self.masks[key]=self.AND(E[v][i] if i%3==j else -E[v][i] for i in range(6))
            return self.masks[key]
        saturated={s:self.OR(self.AND((E[s][i],E[s][i+3])) for i in range(3)) for s in ext}
        for C,(h,j) in self.parents.items():
            for r,p in self.W(C).items():
                assert r>=6
                if r not in Z: self.add([-p,pairmask(r,j)])
                D=(h,h+3,r)
                for s,q in self.W(D).items():
                    assert s>=6 and s!=r
                    allowed=saturated[s] if r in Z else pairmask(s,j)
                    self.add([-p,-q,allowed])
        # Static replies: the two root cops may move independently within
        # the hexagon (nine pairs); the third cop can move anywhere.
        shared={}
        for h in range(3):
            targets=[(i,j) for i in range(6) if E[h][i]==1
                      for j in range(6) if E[h+3][j]==1]
            for x in V:
                C=tuple(sorted((h,h+3,x)))
                for r,p in self.W(C).items():
                    for d in V:
                        if E[x][d]==-1: continue
                        k=(h,r,d)
                        if k not in shared:
                            shared[k]=self.AND(self.esc(tuple(sorted({i,j,d})),r) for i,j in targets)
                        self.add([-p,-E[x][d],shared[k]])
        if named:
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
            pp=path6(A,80)
            for P in pp: self.add((-1 if j==i+1 else 1)*self.E[P[i]][P[j]] for i,j in ij)
            if not pp: self.st["free visits"]+=1
            cuts=0
            for C,W in self.ws.items():
                r=next(i for i,v in W.items() if v==1 or M[v-1]>0)
                if self.cover(C,r,B):
                    before=len(self.rules); self.cover(C,r,B,True)
                    assert len(self.rules)>before
                    cuts+=1
                    if cuts==2: break
            if cuts or pp: continue
            initial=lambda c:F&~(B[c[0]]|B[c[1]]|B[c[2]])
            for C in sorted(places,key=lambda c:initial(c).bit_count()):
                if C in self.ws: continue
                if all(self.cover(C,r,B) for r in bits(initial(C))):
                    self.W(C)
                    for r in bits(initial(C)): self.cover(C,r,B,True)
                    break
            else:
                print("SURVIVOR open adjacency masks",A,flush=True); audit(A); return "survivor"
        return "bounded"

start=time.monotonic(); deadline=start+270; sums=Counter(); hit=False
pending=[]; solved=[]
# In zero mode z=0 has no parent start; z=11 disconnects the root.
# In nonzero mode two of the eleven exterior vertices are already nonzero.
cases=[(m,z) for z in reversed(range(11)) for m in ("nonzero","zero")
       if (m=="nonzero" and z<=9) or (m=="zero" and z>=1)]
for mode,z in cases:
    q=Search(mode,z)
    status=q.run(min(deadline,time.monotonic()+2))
    if status=="bounded": pending.append((mode,z,q)); continue
    sums.update(q.st); q.s.delete()
    if status=="survivor": hit=True; break
    solved.append((mode,z))
print("first sweep exhausted",solved,"elapsed",round(time.monotonic()-start,1),flush=True)
while pending and not hit and time.monotonic()<deadline:
    mode,z,q=pending.pop(0)
    status=q.run(min(deadline,time.monotonic()+max(2,(deadline-time.monotonic())/(1+len(pending)))))
    if status=="bounded": pending.append((mode,z,q)); continue
    sums.update(q.st); q.s.delete()
    if status=="survivor": hit=True; break
    solved.append((mode,z))
    print("also exhausted",(mode,z),"elapsed",round(time.monotonic()-start,1),flush=True)
for mode,z,q in pending: sums.update(q.st); q.s.delete()
print("order 17, unresolved (mode, number of root-anticomplete vertices)",
      sorted((mode,z) for mode,z,q in pending),"exhausted",sorted(solved),"visits",dict(sums),flush=True)
```
