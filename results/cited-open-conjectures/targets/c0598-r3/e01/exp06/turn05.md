```python
from itertools import combinations, permutations, product
from collections import Counter
from functools import lru_cache
from time import monotonic
from pysat.solvers import Solver

# Necessary conditions for ANY pool size. Cops use retained fully fixed
# triples. A robber orbit is its fixed trace; for these cops the only
# anonymous Venn counts are q=3-|trace| in the robber and p-q outside.
# Relax a robber move to a pass or disjoint traces. For path cuts use real
# triples completed by the first q anonymous symbols; these witnesses exist
# at every pool size at which all the traces of the witness exist.
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def path6(M,H):
    # b-c-d-e is the middle four. Both endpoints must miss c and d.
    for c in bits(M):
        for d in bits(M&H[c]&~((2<<c)-1)):
            ends=M&~(H[c]|H[d])
            if ends.bit_count()<2: continue
            B=M&H[c]&~H[d]&~(1<<d)
            E=M&H[d]&~H[c]&~(1<<c)
            for b in bits(B):
                left=H[b]&ends
                if not left: continue
                for e in bits(E&~H[b]):
                    right=H[e]&ends&~H[b]
                    if not right: continue
                    for a in bits(left&~H[e]):
                        f=right&~H[a]
                        if f: return a,b,c,d,e,(f&-f).bit_length()-1

class Search:
    def __init__(self,n,anchors,perm):
        self.n=n
        self.T=T=[sum(1<<x for x in t) for k in range(4)
                  for t in combinations(range(n),k)]
        self.index=ix={t:i for i,t in enumerate(T)}
        self.F=F=(1<<len(T))-1
        self.A=A=tuple(sorted(ix[t] for t in anchors))
        self.anch=set(A)
        def rotate(t):
            return sum(1<<perm[j] for j in bits(t))
        self.g=G=[0]*len(T)
        ng=0
        for i in range(len(T)):
            if G[i]: continue
            ng+=1
            j=i
            while not G[j]:
                G[j]=ng
                j=ix[rotate(T[j])]
        self.ng=self.nv=ng
        self.groups=[0]*(ng+1)
        for i,g in enumerate(G): self.groups[g]|=1<<i
        self.S=S=Solver(name='g4')
        for i in A: S.add_clause([G[i]])
        rep=[t|(((1<<(3-t.bit_count()))-1)<<n) for t in T]
        self.H=[sum(1<<j for j,y in enumerate(rep) if i!=j and not x&y)
                for i,x in enumerate(rep)]
        self.R=R=[sum(1<<j for j,y in enumerate(T) if i==j or not x&y)
                  for i,x in enumerate(T)]
        self.pure=[i for i,t in enumerate(T) if t.bit_count()==3]
        self.rows={}
        self.roots=set()
        self.cnt=Counter()
        self.am=sum(1<<a for a in A)
        self.safe=lru_cache(maxsize=40000)(lambda c:
                      F&~(R[c[0]]|R[c[1]]|R[c[2]]))
        teams=list(combinations(A,3))
        for c in teams: self.root(c)
        for c in teams:
            for d in teams:
                if c!=d and self.reach(c,d):
                    for r in bits(self.safe(c)): self.trans(c,r,d)
        S.set_phases(list(range(-self.nv,0)))

    def guards(self,c):
        return {-self.g[i] for i in c if i not in self.anch}

    def lv(self,c,r):
        row=self.rows.setdefault(c,{})
        if r not in row:
            self.nv+=1
            row[r]=self.nv
            self.S.add_clause([-self.nv,self.g[r]])
        return row[r]

    def root(self,c):
        self.roots.add(c)
        self.S.add_clause(list(self.guards(c))+[self.lv(c,r) for r in bits(self.safe(c))])

    def reach(self,c,d):
        a,b,h=(self.R[i] for i in c)
        x,y,z=(1<<i for i in d)
        return ((a&x and ((b&y and h&z) or (b&z and h&y))) or
                (a&y and ((b&x and h&z) or (b&z and h&x))) or
                (a&z and ((b&x and h&y) or (b&y and h&x))))

    def trans(self,c,r,d):
        replies=self.safe(d)&self.R[r]
        self.S.add_clause([-self.lv(c,r)]+list(self.guards(d))+
                          [self.lv(d,u) for u in bits(replies)])

    def run(self,seed,seconds):
        until=monotonic()+seconds
        SI=[self.index[t] for t in seed]
        base=set(SI)|self.anch
        while monotonic()<until:
            if not self.S.solve(assumptions=[self.g[i] for i in SI]):
                return "UNSAT"
            self.cnt["models"]+=1
            pos={v for v in self.S.get_model() if v>0}
            M=sum(self.groups[g] for g in range(1,self.ng+1) if g in pos)
            J=M
            while (p:=path6(J,self.H)) is not None:
                gs={self.g[i] for i in p if i not in self.anch}
                assert gs
                self.S.add_clause([-g for g in gs])
                drop=next((self.g[i] for i in p if i not in base),min(gs))
                J&=~self.groups[drop]
                self.cnt["P6"]+=1
            if J!=M: continue
            # The first anchor component is a union of trace orbits (also
            # under the cycle rotations). Require connectivity even in the
            # relaxed trace graph; disconnected retained masks need not be
            # tested separately, since we can delete their other components.
            comp=self.am
            while True:
                N=comp
                for i in bits(comp): N|=self.R[i]
                if not (N&M&~comp): break
                comp=N&M
            if M&~comp:
                bridge={self.g[i] for i in bits(N&~M)}
                for i in bits(M&~comp):
                    self.S.add_clause([-self.g[i]]+list(bridge))
                self.cnt["connectivity"]+=1
                continue
            cops=sorted(base)+[i for i in self.pure if M>>i&1 and i not in base]
            # A cap only weakens the necessary test; never a source of UNSAT.
            cops=sorted(cops[:32])
            teams=list(combinations(cops,3))
            safe=self.safe
            ranked=sorted(teams,key=lambda c:((safe(c)&M).bit_count(),
                                              len(self.guards(c)),safe(c).bit_count()))
            cuts=0
            for c in ranked:
                if safe(c)&M: break
                self.S.add_clause(list(self.guards(c))+list({self.g[r] for r in bits(safe(c))}))
                cuts+=1
                if cuts==80: break
            if cuts:
                self.cnt["domination"]+=cuts
                continue
            live={}; cover={}
            for c,row in self.rows.items():
                if any(not(M>>i&1) for i in c): continue
                m=sum(1<<r for r,v in row.items() if v in pos)
                if m:
                    live[c]=m
                    h=0
                    for r in bits(m): h|=self.R[r]
                    cover[c]=h
            for c,m in sorted(live.items(),key=lambda z:-z[1].bit_count()):
                pending=m
                for d in ranked:
                    bad=pending&~cover.get(d,0)
                    if not bad or not self.reach(c,d): continue
                    for r in bits(bad):
                        self.trans(c,r,d)
                    cuts+=bad.bit_count()
                    pending&=~bad
                    if not pending or cuts>=100: break
                if cuts>=100: break
            if cuts:
                self.cnt["transitions"]+=cuts
                continue
            for c in ranked:
                if c not in self.roots and c not in live:
                    self.root(c); cuts+=1
                    if cuts==6: break
            if cuts: continue
            return ("passes relaxation, NOT a counterexample",
                    [self.T[i] for i in bits(M)],len(cops))
        return "time slice"

# First remove the cyclic-shift assumption for the disjoint-anchor search.
# Classify compulsory one-private-triple-per-block seeds as in turn 2.
A=[7<<(3*j) for j in range(4)]
P=list(permutations(range(4)))
part=('000','001','010','011','012')
other=[[i for i in range(4) if i!=j] for j in range(4)]
def ren(s):
    d={}
    return ''.join(d.setdefault(x,str(len(d))) for x in s)
def canonical(c):
    return min(''.join(ren(c[p[j]][other[p[j]].index(p[i])] for i in other[j])
                       for j in range(4)) for p in P)
codes=sorted({canonical(c) for c in product(part,repeat=4)})
start=monotonic()
X=Search(12,A,list(range(12)))
out=Counter(); unresolved=[]
for h,code in enumerate(codes):
    seed=[sum(1<<(3*j+int(code[3*j+other[j].index(i)])) for j in other[i])
          for i in range(4)]
    core=X.am|sum(1<<X.index[t] for t in seed)
    if path6(core,X.H): status="seed P6"
    else: status=X.run(seed,min(3.4,max(0,start+134-monotonic())))
    tag=status if isinstance(status,str) else status[0]
    out[tag]+=1
    if tag not in ("seed P6","UNSAT"):
        unresolved.append(code)
        if not isinstance(status,str) and out[tag]==1: print("disjoint example",status,flush=True)
    if (h+1)%10==0: print("disjoint progress",h+1,dict(out),flush=True)
print("disjoint all masks (no invariance), 45 seed types",dict(out),
      "undecided",unresolved,"cuts",dict(X.cnt),flush=True)
X.S.delete()

# Nonedges of C6 in lexicographic order are the nine fixed symbols.
pairs=[p for p in combinations(range(6),2) if (p[1]-p[0]) not in (1,5)]
A=[sum(1<<j for j,p in enumerate(pairs) if i in p) for i in range(6)]
print("cycle anchors",A,"fixed symbols",pairs,flush=True)
for step,budget in [(1,18),(2,23),(3,25),(0,65)]:
    rot=[pairs.index(tuple(sorted(((a+step)%6,(b+step)%6)))) for a,b in pairs]
    X=Search(9,A,rot)
    left=max(0,min(budget,start+280-monotonic()))
    ans=X.run([],left)
    print("cycle rotation step",step,"trace orbits",X.ng,"result",ans,
          "cuts",dict(X.cnt),flush=True)
    X.S.delete()
```
