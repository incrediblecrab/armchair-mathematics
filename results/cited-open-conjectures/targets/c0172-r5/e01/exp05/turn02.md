```python
from itertools import combinations, product
from functools import lru_cache
from collections import defaultdict, Counter
from pysat.solvers import Minisat22

@lru_cache(None)
def triang(lo,hi):
    if hi <= lo+1: return ((),)
    return tuple(l+r+((lo,j,hi),) for j in range(lo+1,hi)
                 for l in triang(lo,j) for r in triang(j,hi))
D=triang(0,5)
H=('h',0)
C=range(4)
def build(w,op=False,collar=True):
    adj=defaultdict(set)
    fs=[]
    def add(f):
        for v,z in combinations(f,2):
            adj[v].add(z); adj[z].add(v)
    for i,d in enumerate(w):
        j=i+1 if op else (i+1)%len(w)
        U,M,V,R,A,Q=t=(('u',i),('m',i),('u',j),('q',j),('a',i),('q',i))
        f=[(H,U,M),(H,M,V)]+[tuple(t[k] for k in T) for T in D[d]]
        fs.extend(f)
        for T in f: add(T)
        if collar:
            B,E,S,X=('b',i),('b',j),('s',i),('x',i)
            for T in [(B,Q,X),(Q,A,X),(A,B,X),(A,B,S),(A,S,E),(A,E,R)]: add(T)
    return adj,fs

class Instance:
    def __init__(self,w,mode,collar=True,op=False):
        self.adj,self.fs=build(w,op,collar)
        self.vs=list(self.adj)
        self.colors={v:tuple(range(1+4*i,5+4*i)) for i,v in enumerate(self.vs)}
        self.s=Minisat22()
        self.put=self.s.add_clause
        self.n=len(w)
        self.marks=[]
        self.switch={}
        nc=4*len(self.vs)
        def new():
            nonlocal nc
            nc+=1
            return nc
        def cols(v):
            if v not in self.colors:
                self.colors[v]=tuple(new() for _ in C)
            return self.colors[v]
        def one(v):
            row=cols(v);self.put(row)
            for x,y in combinations(row,2): self.put([-x,-y])
        for v in self.vs: one(v)
        extras=defaultdict(list)
        for i,f in enumerate(self.fs):
            if mode=='none': continue
            g=None
            if mode=='marks':
                g=new()
                self.marks.append(g)
                t=('t',i); one(t)
                for c,p in enumerate(cols(t)):
                    z=new()
                    self.put([-z,g]);self.put([-z,p]);self.put([z,-p,-g])
                    for v in f: extras[v].append((c,z))
            for v,y in combinations(f,2):
                for c in C: self.put(([-g] if g else [])+[-cols(v)[c],-cols(y)[c]])
        for v in self.vs:
            nb=self.adj[v]
            g=None
            if op and v[0] in 'uqb' and v[1] in (0,self.n):
                g=new();self.switch[v]=g
            k=3 if op or mode=='marks' else min(3,len(nb))
            if mode=='marks': assert len(nb)>=3
            for pair in combinations(C,k-1):
                self.put(([-g] if g else [])+
                         [cols(y)[c] for y in nb for c in C if c not in pair]+
                         [z for c,z in extras[v] if c not in pair])
        self.put([cols(H)[0]])
    def paint(self):
        pos=set(self.s.get_model())
        return {v:next(c for c,p in enumerate(row) if p in pos) for v,row in self.colors.items()}
    def close(self): self.s.delete()

def covers(w):
    I=Instance(w,'marks')
    nf=len(I.fs)
    allf=set(range(nf))
    with Minisat22() as outer:
        for i in range(nf): outer.add_clause([i+1,-i-1])
        outer.set_phases(list(range(1,nf+1)))
        boxes=[]
        while outer.solve():
            selected={i for i in allf if i+1 in outer.get_model()}
            asm=[p if i in selected else -p for i,p in enumerate(I.marks)]
            if not I.s.solve(assumptions=asm):
                print("UNSAT fixed graph",w,sorted(selected),flush=True)
                I.close();return False
            col=I.paint()
            P={i for i,f in enumerate(I.fs) if len({col[v] for v in f})==3}
            assert selected<=P
            base={v:{col[y] for y in nb} for v,nb in I.adj.items()}
            K=set(selected)
            def valid():
                seen={v:s.copy() for v,s in base.items() if len(s)<3}
                for i in K:
                    for v in I.fs[i]:
                        if v in seen: seen[v].add(col['t',i])
                return all(len(s)>=3 for s in seen.values())
            assert valid()
            for i in sorted(selected):
                K.remove(i)
                if not valid(): K.add(i)
            boxes.append((len(K),len(P)))
            outer.add_clause([-(i+1) for i in K]+[i+1 for i in allf-P])
    print("mark cube covered",w,"boxes",len(boxes),"first sizes (required,permitted)",boxes[:5],flush=True)
    I.close();return True

miss=[]
for w in product(range(14),repeat=3):
    if w>min(w,w[1:]+w[:1],w[2:]+w[:2]): continue
    I=Instance(w,'strong')
    if not I.s.solve(): miss.append(w)
    I.close()
print("strong exceptions",miss,flush=True)
for w in miss:
    if not covers(w): break

# Search for a bona fide unextendible coloring of the CAP, not of the full
# graph: a_i can vary over {1,2}, while q_i is the other member of the pair.
for n in (3,5,7):
    hit=False
    for a,b in product(range(14),repeat=2):
        w=tuple(([a,b]*n)[:n])
        I=Instance(w,'none',collar=False)
        for i in range(n):
            A,Q=I.colors['a',i],I.colors['q',i]
            I.put([A[1],A[2]]);I.put([Q[1],Q[2]])
            for c in (1,2): I.put([-A[c],-Q[c]])
        if I.s.solve():
            cap=I.paint()
            I.close()
            J=Instance(w,'marks')
            off=[-p for p in J.marks]
            fixed=J.s.solve(assumptions=off+[J.colors[v][c] for v,c in cap.items()])
            assert not fixed and J.s.solve(assumptions=off)
            full=J.paint();J.close()
            print("fixed cap obstructs; free graph succeeds",w,
                  {r:''.join(str(cap[r,i]) for i in range(n)) for r in 'umqa'},
                  {r:''.join(str(full[r,i]) for i in range(n)) for r in 'umqabsx'},flush=True)
            hit=True;break
        I.close()
    if hit: break
else: print("no two-list cap found in alternating-word probe",flush=True)

# A local concatenation certificate: pin both cuts to (1,2,b).
# Each cut vertex needs three colors in just ONE adjacent block, chosen
# consistently by a three-bit contract. Hub sees three in each block.
cnt=Counter()
for w in product(range(14),repeat=2):
    I=Instance(w,'strong',op=True)
    for b in (0,1,3):
        pin=[I.colors[r,i][c] for i in (0,2) for r,c in zip('uqb',(1,2,b))]
        for bits in range(8):
            switches=[I.switch[r,2*((bits>>k)&1)] for k,r in enumerate('uqb')]
            if I.s.solve(assumptions=pin+switches): cnt[b,bits]+=1
    I.close()
print("two-letter block contract scores /196",cnt.most_common(),flush=True)
```
