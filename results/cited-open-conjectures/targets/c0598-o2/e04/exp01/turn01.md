```python
import os, tempfile, runpy

work = tempfile.mkdtemp(prefix="root6_")
src = r'''
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter
import time, hashlib
from pysat.solvers import Minisat22

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def rootedge(i,j):
    return (i-j)%6 in (1,5)

# All path clauses with exactly one or two non-root vertices.
def templates(k):
    out = set()
    for H in combinations(range(6),6-k):
        for P in permutations(H+tuple(range(6,6+k))):
            if P[0]>P[-1]: continue
            t = []
            for i,j in combinations(range(6),2):
                u,v = sorted((P[i],P[j]))
                want = j==i+1
                if v<6:
                    if rootedge(u,v)!=want: break
                else:
                    t.append((u,v,-1 if want else 1))
            else: out.add(tuple(sorted(t)))
    return sorted(out)

T = {k:templates(k) for k in (1,2)}
def paths(A,limit):
    found=[]
    def visit(p,avail):
        v=p[-1]
        if len(p)==6:
            if p[0]<v: found.append(p)
            return
        nxt=avail & A[v]
        future=avail & ~(A[v]|(1<<v))
        for w in bits(nxt):
            visit(p+(w,),future)
            if len(found)>=limit: return
    for v in range(len(A)):
        visit((v,),((1<<len(A))-1)^(1<<v))
        if len(found)>=limit: break
    return found

def audit(A):
    import numpy as np
    n=len(A)
    assert all(not (a>>i&1) and all((a>>j&1)==(A[j]>>i&1)
               for j in range(n)) for i,a in enumerate(A))
    assert all(bool(A[i]>>j&1)==rootedge(i,j) for i,j in combinations(range(6),2))
    def flood(s,mask):
        seen=1<<s
        while True:
            nxt=seen
            for v in bits(seen): nxt |= A[v]&mask
            if nxt==seen: return seen
            seen=nxt
    F=(1<<n)-1
    assert flood(0,F)==F
    B=[a|1<<i for i,a in enumerate(A)]
    assert all(A[i]&~B[j] for i,j in permutations(range(n),2))
    count=0
    for H in combinations(range(n),6):
        mask=sum(1<<i for i in H)
        if sorted((A[i]&mask).bit_count() for i in H)==[1,1,2,2,2,2]:
            count+=flood(H[0],mask)==mask
    assert count==0
    dtype=np.uint64
    b=np.asarray(B,dtype=dtype)
    base=np.uint64(F)^(b[:,None,None]|b[None,:,None]|b[None,None,:])
    S=base.copy()
    places=list(combinations_with_replacement(range(n),3))
    hit=False
    for it in range(n**4+1):
        a=[int(S[C]) for C in places]
        print("FP",it,"states",sum(x.bit_count() for x in a),
              "safe-start histogram",sorted(Counter(x.bit_count() for x in a).items()),flush=True)
        if it==1: assert all(a), "two-turn test disagrees"
        R=np.zeros_like(S)
        for r in range(n):
            R |= ((S & b[r])!=0).astype(dtype)<<np.uint64(r)
        for axis in (0,1,2):
            X=np.moveaxis(R,axis,0)
            R=np.moveaxis(np.stack([np.bitwise_and.reduce(X[list(bits(z))],axis=0)
                                    for z in B]),0,axis)
        U=base&R
        assert np.all((U&S)==U)
        if np.array_equal(U,S):
            hit=all(a)
            if hit:
                import zlib,base64
                data=b"".join(x.to_bytes((n+7)//8,"little") for x in a)
                print("CERT lex combinations_with_replacement; LE bitmasks; zlib+b85:",
                      base64.b85encode(zlib.compress(data,9)).decode(),flush=True)
            break
        S=U
    print("INFINITE EVASION",hit,flush=True)
    return hit

class Search:
    def var(self):
        self.top+=1
        return self.top

    def clause(self,L):
        z=set(L)
        if 1 in z or any(-i in z for i in z if i!=-1): return
        z.discard(-1)
        self.s.add_clause(sorted(z,key=abs))

    # Positive witness gates: only the implication from a true gate to
    # its defining property is needed. A valid witness can always be set true.
    def conj(self,L):
        k=frozenset(L)-{1}
        if -1 in k or any(-x in k for x in k): return -1
        if not k: return 1
        if len(k)==1: return next(iter(k))
        if k not in self.gates:
            v=self.var()
            self.gates[k]=v
            for x in k: self.s.add_clause([-v,x])
        return self.gates[k]

    def __init__(self,n,seedroot=True):
        self.n=n; self.F=(1<<n)-1; self.top=1
        self.s=Minisat22(); self.s.add_clause([1])
        self.gates={}; self.open={}; self.esc={}; self.rules=set()
        self.st=Counter(); self.seen=set(); self.freegraphs=set()
        self.V=range(n); self.cs=list(combinations_with_replacement(self.V,3))
        E=self.E=[[1]*n for _ in self.V]  # closed adjacency, diagonal true
        for i,j in combinations(self.V,2):
            E[i][j]=E[j][i]=(1 if rootedge(i,j) else -1) if j<6 else self.var()
        for k in (1,2):
            for ext in combinations(range(6,n),k):
                q=tuple(range(6))+ext
                for t in T[k]:
                    self.clause(sign*E[q[i]][q[j]] for i,j,sign in t)
        # Descending hex masks; ties of mask zero can be put in BFS order.
        for i in range(6,n):
            self.clause(E[i][:i])
            if i==6: continue
            pref=1
            for h in reversed(range(6)):
                a,b=E[i-1][h],E[i][h]
                self.clause([-pref,a,-b])
                if h:
                    p=self.var()
                    self.clause([-pref,-a,-b,p]); self.clause([-pref,a,b,p]); pref=p
        if n>6:
            for m in range(64):
                orb=[sum(((m>>((d*h+j)%6))&1)<<h for h in range(6))
                     for j in range(6) for d in (-1,1)]
                if m<max(orb):
                    self.clause([-E[6][h] if m>>h&1 else E[6][h] for h in range(6)])
        for u,v in permutations(self.V,2):
            self.clause(self.conj([E[u][w],-E[v][w]]) for w in self.V if w!=u and w!=v)
        if seedroot:
            for C in combinations(range(6),3):
                if all(any(v==i or rootedge(v,i) for i in C) for v in range(6)):
                    self.nondom(C)

    def nondom(self,C):
        self.clause(self.conj(-self.E[c][r] for c in C) for r in self.V)

    def opening(self,C):
        if C not in self.open:
            W={}
            for r in self.V:
                L={-self.E[c][r] for c in C}
                if -1 in L: continue
                W[r]=v=self.var()
                for x in L: self.clause([-v,x])
            self.clause(W.values())
            self.open[C]=W
        return self.open[C]

    def escape(self,D,r):
        key=(D,r)
        if key not in self.esc:
            L=[self.conj([self.E[r][w]]+[-self.E[d][w] for d in D]) for w in self.V]
            e=self.var(); self.clause([-e]+L)
            self.esc[key]=e
        return self.esc[key]

    def learn(self,C,r,B):
        choice=self.open[C][r]
        for ds in product(*(bits(B[c]) for c in C)):
            if B[r]&~(B[ds[0]]|B[ds[1]]|B[ds[2]]): continue
            D=tuple(sorted(set(ds)))
            move=tuple(sorted(set(self.E[c][d] for c,d in zip(C,ds))-{1}))
            key=(C,r,D,move)
            if key in self.rules: continue
            self.rules.add(key)
            self.clause([-choice]+[-x for x in move]+[self.escape(D,r)])

    def run(self,secs):
        deadline=time.monotonic()+secs
        best=None
        while time.monotonic()<deadline:
            self.s.conf_budget(1800)
            ans=self.s.solve_limited()
            if ans is None:
                self.st["budget_chunks"]+=1; continue
            if not ans: return "UNSAT",best
            M=self.s.get_model()
            A=tuple(sum(1<<j for j in self.V if i!=j and
                      (self.E[i][j]==1 or (self.E[i][j]>1 and M[self.E[i][j]-1]>0)))
                    for i in self.V)
            self.seen.add(A); self.st["visits"]+=1
            pp=paths(A,40)
            if pp:
                for P in pp:
                    self.clause((-1 if j==i+1 else 1)*self.E[P[i]][P[j]]
                                for i,j in combinations(range(6),2))
                self.st["path_clauses"]+=len(pp); continue
            self.st["free_visits"]+=1; self.freegraphs.add(A)
            B=[z|1<<i for i,z in enumerate(A)]
            assert all(A[u]&~B[v] for u,v in permutations(self.V,2))
            safe=lambda C:self.F&~(B[C[0]]|B[C[1]]|B[C[2]])
            dom=[C for C in combinations(self.V,3) if not safe(C)]
            if dom:
                self.st["dom_visits"]+=1
                for C in dom: self.nondom(C)
                continue
            self.st["nondom_visits"]+=1
            if best is None: best=A
            def trap(C,r):
                for i in bits(B[C[0]]):
                    t=B[r]&~B[i]
                    for j in bits(B[C[1]]):
                        h=t&~B[j]
                        for k in bits(B[C[2]]):
                            if not h&~B[k]: return True
                return False
            refined=False
            for C,W in self.open.items():
                selected=next(r for r,v in W.items() if M[v-1]>0)
                if trap(C,selected):
                    before=len(self.rules); self.learn(C,selected,B)
                    assert len(self.rules)>before
                    refined=True; break
            if refined: continue
            for C in sorted(self.cs,key=lambda c:safe(c).bit_count()):
                if C in self.open: continue
                if all(trap(C,r) for r in bits(safe(C))):
                    self.opening(C)
                    # Learn on the present graph, even if SAT later selects
                    # another safe start for the same placement.
                    for r in bits(safe(C)): self.learn(C,r,B)
                    break
            else:
                print("ALL OPENINGS DEFEATED; adjacency row bitmasks",list(A),flush=True)
                audit(A)
                return "SURVIVOR",A
        return "bounded",best

def batch(schedule):
    for n,sec in schedule:
        obj=Search(n)
        try:
            status,best=obj.run(sec)
            print(n,status,dict(obj.st),"distinct",len(obj.seen),"distinct free",
                  len(obj.freegraphs),"learned openings",len(obj.open),"guarded rules",len(obj.rules),
                  "sample nondom rows",best,flush=True)
            if status=="SURVIVOR": break
        finally: obj.s.delete()
'''
path=os.path.join(work,"search.py")
with open(path,"x") as f: f.write(src)
print("Reusable search:",path,flush=True)
g=runpy.run_path(path)
print("Root path templates:",{k:len(v) for k,v in g["T"].items()},flush=True)
g["batch"]([(6,1),(7,1),(8,1),(9,2),(10,4),(11,6),(12,10),(13,15),
            (14,21),(16,28),(19,45),(22,60)])
```
