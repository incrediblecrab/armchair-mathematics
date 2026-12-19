```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter
from pathlib import Path
from math import comb
from hashlib import file_digest
from tempfile import mkdtemp
from time import monotonic
from pysat.solvers import Solver

# Produce reproducible, independently checked certificates. For the 15-vertex
# cases the proof uses a prefix; the saved CNF also encodes the unrestricted
# rooted subset-path DP, covering all 243 selections and all cyclic orders.
dest = Path(mkdtemp(prefix="balanced532-cert-", dir=".")).resolve()
start = monotonic()

def graph(r):
    parts = [tuple(range(i*r, (i+1)*r)) for i in range(5)]
    E = [(u,v) for u in range(5*r) for v in range(u+1,5*r) if u//r != v//r]
    A = {e:i for i,e in enumerate(E,1)}
    A.update({(v,u):-i for (u,v),i in list(A.items())})
    return parts,E,A

class Formula:
    def __init__(self,r):
        self.parts,self.E,self.A=graph(r)
        self.n=len(self.E)
        self.F=[]
    def new(self):
        self.n+=1
        return self.n
    def fix(self,r,p):
        for i,k in enumerate(p,1):
            for j in range(r):
                x=self.A[0,i*r+j]
                self.F.append([x if j<k else -x])
    def lex(self,swaps):
        perm=list(range(sum(map(len,self.parts))))
        for a,b in swaps: perm[a],perm[b]=perm[b],perm[a]
        g=[]
        for i,(u,v) in enumerate(self.E,1):
            y=self.A[perm[u],perm[v]]
            if i==y: continue
            self.F.append(g+[i,-y])
            if i==-y: break
            eq=self.new()
            self.F.extend([g+[i,y,eq],g+[-i,-y,eq]])
            g=[-eq]
    def sorting(self,bits):
        row=[]
        for x in bits:
            for i,y in enumerate(row):
                hi,lo=self.new(),self.new()
                self.F.extend([[-x,hi],[-y,hi],[x,y,-hi],[x,-lo],[y,-lo],[-x,-y,lo]])
                row[i],x=hi,lo
            row.append(x)
        return row

def selection(p):
    C=Formula(2); F=C.F; A=C.A; C.fix(2,p)
    flags=[]
    for u in range(10):
        row=[A[u,v] for v in range(10) if (u,v) in A]
        z=C.new(); flags.append(z)
        for t in combinations(row,7):
            F.extend([list(t),[-a for a in t]])
        for t in combinations(row,6):
            F.extend([[z,*t],[z,*(-a for a in t)]])
    for t in combinations(flags,4): F.append([-a for a in t])
    for i in range(1,5):
        if p[i-1]!=1: C.lex([(2*i,2*i+1)])
    for i,j in combinations(range(1,5),2):
        if p[i-1]==p[j-1]: C.lex([(2*i,2*j),(2*i+1,2*j+1)])
    D={}
    for m in range(1,512):
        S=[v for v in range(1,10) if m&(1<<(v-1))]
        for v in S:
            if len(S)==1:
                if (0,v) in A: D[m,v]=A[0,v]
                continue
            t=m^(1<<(v-1))
            pred=[(D[t,u],A[u,v]) for u in S if (t,u) in D and (u,v) in A]
            if pred:
                z=C.new(); D[m,v]=z
                F.extend([[-x,-y,z] for x,y in pred])
    for v in range(2,10): F.append([-D[511,v],-A[v,0]])
    return C

def histogram(r,p):
    h=[0]*5
    for ks in product(range(3),repeat=4):
        mult=1
        for a,k in zip(p,ks):
            if k>a or 2-k>r-a: mult=0; break
            mult*=comb(a,k)*comb(r-a,2-k)
        t=sum(ks); h[min(t,8-t)]+=mult
    assert sum(h)==comb(r,2)**4
    return tuple(h)

def score(h): return 4*(h[0]+h[1])+h[2]
scores={q:score(histogram(3,q)) for q in product(range(4),repeat=4) if 4<=sum(q)<=8}
for q,s in scores.items():
    assert s==scores[tuple(3-x for x in q)]
profiles=sorted({tuple(sorted(q)) for q in scores if sum(q)<=6})
roots=sorted((scores[p],p) for p in profiles if 15*scores[p]>=486)
assert roots==[(36,(0,0,2,2)),(51,(0,1,1,2)),(60,(1,1,1,1))]

def core(p):
    C=Formula(3); F=C.F; A=C.A; C.fix(3,p)
    high_flags=[]
    for u in range(15):
        V=[part for part in C.parts if u not in part]
        row=[A[u,v] for part in V for v in part]
        for t in combinations(row,9): F.extend([list(t),[-a for a in t]])
        counts=[C.sorting([A[u,v] for v in part]) for part in V]
        high=C.new(); high_flags.append(high)
        for q,s in scores.items():
            guard=[]
            for row,k in zip(counts,q):
                if k: guard.append(-row[k-1])
                if k<3: guard.append(row[k])
            if s>scores[p]: F.append(guard)
            elif s<33: F.append(guard+[-high])
    low=max(s for s in scores.values() if s<33)
    need=(486-15*low+scores[p]-low-1)//(scores[p]-low)
    for t in combinations(high_flags,16-need): F.append(list(t))
    for i in range(5):
        for a,b in combinations(range(3),2):
            if (i==0 and a==0) or (i and a<p[i-1]<=b): continue
            C.lex([(3*i+a,3*i+b)])
    for i,j in combinations(range(1,5),2):
        if p[i-1]==p[j-1]: C.lex([(3*i+k,3*j+k) for k in range(3)])
    for part in C.parts:
        other=[g for g in C.parts if g!=part]
        trans=list(product(*other)); paths={}
        for a,b in permutations(part,2):
            for t in trans:
                z=C.new(); paths[a,b,t]=z
                for seq in permutations(t):
                    w=(a,)+seq+(b,)
                    F.append([z]+[-A[x,y] for x,y in zip(w,w[1:])])
        for a,b in combinations(part,2):
            for t in trans:
                for w in product(*(tuple(x for x in g if x!=v) for g,v in zip(other,t))):
                    F.append([-paths[a,b,t],-paths[b,a,w]])
    return C

def append_unrestricted(C):
    A=C.A; partmask=[sum(1<<v for v in g) for g in C.parts]
    covered=set()
    for a in (0,1):
        D={}
        for m in range(1<<(a+1),1<<15,1<<(a+1)):
            if (m&partmask[0]).bit_count()>1 or any((m&g).bit_count()>2 for g in partmask[1:]):
                continue
            S=[v for v in range(a+1,15) if (m>>v)&1]
            for v in S:
                if len(S)==1:
                    if (a,v) in A: D[m,v]=A[a,v]
                    continue
                t=m^(1<<v)
                pred=[(D[t,u],A[u,v]) for u in S if (t,u) in D and (u,v) in A]
                if pred:
                    z=C.new(); D[m,v]=z
                    C.F.extend([[-x,-e,z] for x,e in pred])
                    if len(S)==9 and (v,a) in A:
                        C.F.append([-z,-A[v,a]])
                        covered.add(m|(1<<a))
    expected={sum(1<<v for pair in pairs for v in pair)
              for pairs in product(*(combinations(g,2) for g in C.parts))}
    assert covered==expected and len(covered)==243

def digest(path):
    with path.open("rb") as f: return file_digest(f,"sha256").hexdigest()

def certify(name,C,extend):
    prefix=len(C.F)
    with Solver(name="g4",bootstrap_with=C.F,with_proof=True) as s:
        assert s.solve() is False
        proof=s.get_proof()
    if extend: append_unrestricted(C)
    cnf=dest/(name+".cnf"); drup=dest/(name+".drup")
    with cnf.open("w") as f:
        print("p cnf",C.n,len(C.F),file=f)
        for c in C.F: f.write(" ".join(map(str,c))+" 0\n")
    with drup.open("w") as f:
        for line in proof:
            if not line.startswith("d "):
                print(line,file=f)
                if line.strip()=="0": break
        else: print("0",file=f)
    # Read the actual saved prefix, and only unit-propagate. A RUP proof
    # from a subset of input clauses is a RUP proof from the entire CNF.
    with Solver(name="m22") as ck, cnf.open() as f, drup.open() as g:
        assert f.readline().split()==["p","cnf",str(C.n),str(len(C.F))]
        for _ in range(prefix):
            c=list(map(int,f.readline().split()))
            assert c.pop()==0
            ck.add_clause(c)
        n=0; empty=False
        for line in g:
            c=list(map(int,line.split()))
            assert c.pop()==0
            ok,_=ck.propagate(assumptions=[-a for a in c])
            assert not ok
            n+=1
            if not c: empty=True; break
            ck.add_clause(c)
        assert empty
    print(name,"vars/clauses/prefix",C.n,len(C.F),prefix,"checked RUP additions",n,
          "CNF sha256",digest(cnf),"DRUP sha256",digest(drup),
          "elapsed",round(monotonic()-start,1),flush=True)

print("certificate directory",dest,flush=True)
for p in [(2,0,0,0),(1,1,0,0)]:
    certify("selection-"+"".join(map(str,p)),selection(p),False)
for sc,p in roots:
    certify("core-"+"".join(map(str,p)),core(p),True)

rows=[(score(histogram(5,p)),p,histogram(5,p))
      for p in combinations_with_replacement(range(6),4) if sum(p)==10]
s=max(t[0] for t in rows)
total=comb(5,2)**5
print("regular target profiles",len(rows),"maximizers",[t for t in rows if t[0]==s],
      "non-Hamiltonian selections at most",25*4*s//4,
      "Hamiltonian selections at least",total-25*4*s//4,flush=True)
```
