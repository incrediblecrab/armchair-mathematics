```python
from itertools import combinations as comb, combinations_with_replacement as cwr, permutations, product
from collections import Counter
import time, numpy as np
from pysat.solvers import Cadical195

# Only these (first-start mask, second-start mask) pairs remain at order 17
# after turns 11 and 12. This table applies in EVERY dihedral orientation,
# not just the orientation used to name vertices 6 and 7.
remaining = {
    (0,18),(0,20),(0,22),(0,34),(0,36),(0,38),(0,50),(0,52),(0,54),
    (36,0),(36,18),(36,36),(36,38),(36,52),(36,54),(52,0),(52,36),(52,52)
}
n=17
V=range(n)
F=(1<<n)-1
places=list(cwr(V,3))
ix6=list(comb(range(6),2))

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
        L=tuple((u,v,-1 if (u,v) in e else 1) for u,v in ix6 if v>=size)
        bad.setdefault((size,h),set()).add(L)

def audit(A):
    B=[a|1<<v for v,a in enumerate(A)]
    def flood(i,m):
        seen=1<<i
        while True:
            new=seen
            for v in bits(seen): new|=A[v]&m
            if new==seen: return seen
            seen=new
    assert flood(0,F)==F and all(A[u]&~B[v] for u,v in permutations(V,2))
    assert all(not (a>>v&1) for v,a in enumerate(A))
    assert all((A[i]>>j&1)==(A[j]>>i&1) for i,j in comb(V,2))
    assert all(bool(A[i]>>j&1)==((i-j)%6 in (1,5)) for i,j in ix6)
    count=0
    for H in comb(V,6):
        m=sum(1<<i for i in H)
        if sorted((A[i]&m).bit_count() for i in H)==[1,1,2,2,2,2]:
            count+=(flood(H[0],m)==m)
    print("independent P6 subset count",count,"rows",A,flush=True)
    assert count==0
    b=np.asarray(B,dtype=np.uint64)
    S=base=np.uint64(F)^(b[:,None,None]|b[None,:,None]|b[None,None,:])
    for it in range(n**4+1):
        H=Counter(int(S[C]).bit_count() for C in places)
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
                print("certificate: lex triples with repetition, robber masks",
                      [int(S[C]) for C in places],flush=True)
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
        if -1 in k or any(-x in k for x in k): return -1
        if len(k)<2: return k[0] if k else 1
        if k not in self.g:
            v=self.var(); self.g[k]=v
            for x in k: self.s.add_clause([-v,x])
            self.s.add_clause([v,*(-x for x in k)])
        return self.g[k]

    def OR(self,L):
        return -self.AND(-x for x in L)

    def mask(self,r,m):
        return self.AND(z if m>>i&1 else -z for i,z in enumerate(self.E[r][:6]))

    def safe(self,C,r):
        return self.AND(-self.E[c][r] for c in C)

    def opening(self,C):
        if C not in self.W:
            W=self.W[C]={}
            for r in V:
                z=self.safe(C,r)
                if z!=-1:
                    W[r]=v=self.var(); self.add([-v,z])
            self.add(W.values())
        return self.W[C]

    def escape(self,D,r):
        key=(D,r)
        if key not in self.esc:
            self.esc[key]=self.OR(self.AND((self.E[r][w],self.safe(D,w))) for w in V)
        return self.esc[key]

    def rule(self,C,r,Q):
        D=tuple(sorted(set(Q)))
        if set(D)<=set(C): return
        move=tuple(sorted({self.E[c][d] for c,d in zip(C,Q)}-{1}))
        if -1 in move: return
        key=(C,r,D,move)
        if key not in self.rules:
            self.rules.add(key)
            self.add([-self.W[C][r],*(-x for x in move),self.escape(D,r)])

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
        self.g={}; self.esc={}; self.rules=set(); self.st=Counter()
        self.W={(0,1,3):{6:1},(0,3,6):{7:1}}
        E=self.E=[[1]*n for _ in V]
        for i,j in comb(V,2):
            if j<6: z=1 if (i-j)%6 in (1,5) else -1
            elif j<8: z=1 if (a,b)[j-6]>>i&1 else -1
            else: z=self.var()
            E[i][j]=E[j][i]=z
        for i,j in comb(range(8,n),2):
            p=1
            for h in V:
                if h in (i,j): continue
                x,y=E[i][h],E[j][h]
                self.add([-p,x,-y])
                z=self.var(); self.add([-p,x,y,z]); self.add([-p,-x,-y,z]); p=z
        for size in (4,5):
            for I in comb(range(8),size):
                h=sum(1<<p for p,(u,v) in enumerate(comb(I,2)) if E[u][v]==1)
                Ls=bad.get((size,h),())
                if not Ls: continue
                for X in comb(range(8,n),6-size):
                    J=I+X
                    for L in Ls: self.add(s*E[J[u]][J[v]] for u,v,s in L)
        for u,v in permutations(V,2):
            self.add(self.AND((E[u][w],-E[v][w])) for w in V if w not in (u,v))
        for C in comb(V,3): self.add(self.safe(C,r) for r in V)
        two=[[1]*n for _ in V]
        for u,v in comb(V,2):
            two[u][v]=two[v][u]=self.OR(self.AND((E[u][w],E[w][v])) for w in V)
        for u,v in comb(V,2):
            self.add(self.AND((two[u][w],two[v][w])) for w in V)
        for C,r in [((0,1,3),6),((0,3,6),7)]:
            for Q in product(*[[d for d in V if E[c][d]!=-1] for c in C]):
                self.rule(C,r,Q)

        # A parent choice r and the choice s of its child opening must
        # form an allowed ordered pair, expressed in that root orientation.
        for h in range(6):
            for sign in (-1,1):
                orient=[(h+sign*i)%6 for i in range(6)]
                def rot(m): return sum(((m>>i)&1)<<v for i,v in enumerate(orient))
                table={}
                for x,y in valid: table.setdefault(rot(x),set()).add(rot(y))
                C=tuple(sorted(orient[i] for i in (0,1,3)))
                for r,p in self.opening(C).items():
                    assert r>=6
                    choices=[(self.mask(r,x),ys) for x,ys in table.items()]
                    self.add([-p,*[z for z,_ in choices]])
                    if all(z==-1 for z,_ in choices): continue
                    D=tuple(sorted((orient[0],orient[3],r)))
                    for s,q in self.opening(D).items():
                        assert s>=6 and s!=r
                        for z,ys in choices:
                            if z!=-1: self.add([-p,-q,-z,*[self.mask(s,y) for y in ys]])

    def run(self,stop):
        while time.monotonic()<stop:
            self.s.conf_budget(300); ok=self.s.solve_limited()
            if ok is None: continue
            if not ok: return "UNSAT"
            M=self.s.get_model(); self.st["models"]+=1
            B=[sum(1<<v for v,z in enumerate(row) if z==1 or (z>1 and M[z-1]>0))
               for row in self.E]
            A=tuple(z^(1<<v) for v,z in enumerate(B))
            pp=paths(A,60)
            if pp:
                for P in pp: self.add((-1 if j==i+1 else 1)*self.E[P[i]][P[j]] for i,j in ix6)
            else: self.st["P6-free visits"]+=1
            added=0
            for C,W in self.W.items():
                r=next(i for i,v in W.items() if v==1 or M[v-1]>0)
                if self.cover(C,r,B):
                    before=len(self.rules); self.cover(C,r,B,True)
                    assert len(self.rules)>before
                    added+=1
                    if added==3: break
            self.st["chosen starts refuted"]+=added
            if added or pp: continue
            initial=lambda c:F&~(B[c[0]]|B[c[1]]|B[c[2]])
            for C in sorted(places,key=lambda c:initial(c).bit_count()):
                if C in self.W: continue
                live=initial(C)
                if all(self.cover(C,r,B) for r in bits(live)):
                    self.opening(C)
                    for r in bits(live): self.cover(C,r,B,True)
                    break
            else:
                print("SURVIVOR open adjacency masks",A,flush=True)
                audit(A); return "survivor"
        return "bounded"

start=time.monotonic(); deadline=start+270; sums=Counter(); hit=False
# Eliminating an oriented mask pair permanently forbids it in all
# subsequent root orientations. Start with the denser, more rigid cores.
queue=sorted(remaining,key=lambda p:(-sum(x.bit_count() for x in p),p))
initial=len(queue)
while queue and time.monotonic()<deadline:
    pair=queue.pop(0)
    q=Search(*pair,remaining)
    try:
        cap=min(deadline,time.monotonic()+max(2,(deadline-time.monotonic())/
                                                (1+len(queue))))
        status=q.run(cap)
        sums.update(q.st)
        if status=="UNSAT": remaining.remove(pair)
        elif status=="survivor": hit=True
        print("anchor masks",pair,status,dict(q.st),"remaining",len(remaining),
              "elapsed",round(time.monotonic()-start,1),flush=True)
    finally: q.s.delete()
    if hit: break
print("order 17, previously open",initial,"now unresolved",sorted(remaining),
      "aggregate model visits",dict(sums),flush=True)
```
