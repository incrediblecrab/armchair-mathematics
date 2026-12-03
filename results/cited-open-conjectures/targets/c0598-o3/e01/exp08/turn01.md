```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="k4grid-", dir="."))
print("Workspace:", work, flush=True)
src = r'''
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
from pathlib import Path
from time import monotonic
import pickle
from pysat.solvers import Solver

tags = [s for s in range(1,16) if s.bit_count() in (1,2)]
hubs = [1,2,4,8]
keys = sorted({(min(s.bit_count(),t.bit_count()),max(s.bit_count(),t.bit_count()),
                (s&t).bit_count(),ea,eb)
               for s,t in product(tags,repeat=2) for ea,eb in product(range(2),repeat=2)
               if not (s==t and ea and eb)})
assert len(keys)==26
keybit = {k:1<<i for i,k in enumerate(keys)}

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m-=b

@lru_cache(None)
def refine(part,s):
    return tuple(sorted(y for x in part for y in (x&s,x&~s) if y))

def partitions(n,cap):
    def rec(p,used):
        if len(p)==n:
            yield p
        else:
            for a in range(min(used+1,cap)):
                yield from rec(p+(a,),max(used,a+1))
    return list(rec((),0))

class Grid:
    def __init__(self,A,B):
        self.A,self.B=A,B
        self.v=[(h,-1,-1) for h in hubs]+list(product(tags,range(A),range(B)))
        self.idx={x:i for i,x in enumerate(self.v)}
        self.n=len(self.v)
        self.all=(1<<self.n)-1
        self.rel=[]
        self.fixed=[]
        self.table=[]
        self.active=0
        self.layers=[0]*3
        for i,(s,a,b) in enumerate(self.v):
            self.layers[0 if a<0 else s.bit_count()] |= 1<<i
            row=[]; f=0; raw=[0]*26
            for j,(t,c,d) in enumerate(self.v):
                bit=0
                if i!=j:
                    if a<0 or c<0:
                        if (a<0 and c<0) or (s&t):
                            f|=1<<j
                    else:
                        bit=keybit[min(s.bit_count(),t.bit_count()),max(s.bit_count(),t.bit_count()),
                                   (s&t).bit_count(),int(a==c),int(b==d)]
                        raw[bit.bit_length()-1]|=1<<j
                row.append(bit)
            self.rel.append(row); self.fixed.append(f)
            tabs=[]
            for off in range(0,26,6):
                tab=[0]
                for x in raw[off:off+6]:
                    tab += [y|x for y in tab]
                tabs.append(tab)
            self.table.append(tabs)
            for k,y in enumerate(raw):
                if y: self.active |= 1<<k
        self.triples=self.make_triples()

    @lru_cache(None)
    def reps(self,part,na,nb):
        seen=set(); out=0
        for i,(s,a,b) in enumerate(self.v):
            if a>na or b>nb: continue
            k=tuple((s&z).bit_count() for z in part),a,b
            if k not in seen:
                seen.add(k); out|=1<<i
        return out

    def make_triples(self):
        triples=set()
        def gen(p,part,na,nb):
            if len(p)==3:
                q=tuple(sorted(p))
                if min(q)<4 or (self.v[q[0]][0]|self.v[q[1]][0]|self.v[q[2]][0])==15:
                    triples.add(q)
                return
            for i in bits(self.reps(part,na,nb)):
                if i in p: continue
                s,a,b=self.v[i]
                gen(p+(i,),refine(part,s),max(na,a+1),max(nb,b+1))
        gen((),(15,),0,0)
        return sorted(triples)

    def adj(self,m):
        a,b,c,d,e=[(m>>i)&63 for i in range(0,26,6)]
        return [f|t[0][a]|t[1][b]|t[2][c]|t[3][d]|t[4][e]
                for f,t in zip(self.fixed,self.table)]

    def path(self,N,zone):
        def rec(p,allowed,opts,part,na,nb):
            if not opts: return None
            if len(p)==5:
                return p+((opts&-opts).bit_length()-1,)
            for i in bits(opts & self.reps(part,na,nb)):
                nxt=allowed & N[i]
                if nxt:
                    s,a,b=self.v[i]
                    q=rec(p+(i,),allowed & ~(N[i]|(1<<i)),nxt,refine(part,s),
                          max(na,a+1),max(nb,b+1))
                    if q is not None: return q
            return None
        return rec((),zone,zone,(15,),0,0)

    def cube(self,p):
        yes=no=0
        for j in range(1,6):
            for i in range(j):
                z=self.rel[p[i]][p[j]]
                if j==i+1: yes|=z
                else: no|=z
        return None if yes&no else (yes,no)

    def twohub(self):
        out=set()
        pa=partitions(4,self.A); pb=partitions(4,self.B)
        for j in range(3):  # path reversal and relabeling the two hubs
            ext=[i for i in range(6) if i not in (j,j+1)]
            ts=[[s for s in tags if bool(s&1)==(abs(i-j)==1)
                 and bool(s&2)==(abs(i-j-1)==1)] for i in ext]
            for ss in product(*ts):
                for aa,bb in product(pa,pb):
                    vs=[self.idx[x] for x in zip(ss,aa,bb)]
                    if len(set(vs))!=4: continue
                    p=vs[:j]+[0,1]+vs[j:]
                    c=self.cube(p)
                    if c is not None: out.add(c)
        return out

    def domcube(self,N,m):
        cl=[x|(1<<i) for i,x in enumerate(N)]
        for a,b,c in self.triples:
            if cl[a]|cl[b]|cl[c]!=self.all: continue
            missing=self.all & ~(self.fixed[a]|self.fixed[b]|self.fixed[c]|
                                 (1<<a)|(1<<b)|(1<<c))
            clauses={(self.rel[a][i]|self.rel[b][i]|self.rel[c][i]) & m
                     for i in bits(missing)}
            assert 0 not in clauses
            y=m
            for k in bits(m):
                trial=y^(1<<k)
                if all(t&trial for t in clauses): y=trial
            return y,0
        return None

def forbid(cube):
    y,n=cube
    return [-i-1 for i in bits(y)]+[i+1 for i in bits(n)]

def search(A,B,folder,budget=243):
    start=monotonic(); g=Grid(A,B)
    path=Path(folder)/f"state-{A}-{B}.pkl"
    if path.exists():
        clauses,good,stats,done=pickle.loads(path.read_bytes())
        if done:
            print("Already complete",A,B,len(good)); return
    else:
        clauses=g.twohub(); good=[]; stats=Counter()
        print("Two-hub path cubes:",len(clauses),flush=True)
        for size in (1,2):
            ks=[i for i,k in enumerate(keys) if k[0]==k[1]==size and g.active>>i&1]
            local=set(); count=0
            for t in range(1<<len(ks)):
                m=sum(1<<i for j,i in enumerate(ks) if t>>j&1)
                if any(m&y==y and not(m&n) for y,n in local): continue
                p=g.path(g.adj(m),g.layers[0]|g.layers[size])
                if p is None: count+=1
                else: local.add(g.cube(p))
            print("Tag size",size,":",count,"of",1<<len(ks),
                  "submasks P6-free with hubs",flush=True)
            clauses.update(local)
    done=False
    def save():
        path.write_bytes(pickle.dumps((clauses,good,stats,done)))
    with Solver(name="g4") as so:
        so.add_clause([26,-26])
        for i in bits(((1<<26)-1)^g.active): so.add_clause([-i-1])
        for c in sorted(clauses): so.add_clause(forbid(c))
        for m in good: so.add_clause(forbid((m,g.active^m)))
        while monotonic()-start<budget:
            if not so.solve():
                done=True; break
            m=sum(1<<(i-1) for i in so.get_model() if 1<=i<=26)
            N=g.adj(m)
            c=g.domcube(N,m)
            if c is not None:
                stats["domination blockers"]+=1
            else:
                p=g.path(N,g.all)
                if p is not None:
                    c=g.cube(p)
                    assert c is not None and m&c[0]==c[0] and not(m&c[1])
                    stats["path blockers"]+=1
                else:
                    good.append(m)
                    so.add_clause(forbid((m,g.active^m)))
                    continue
            clauses.add(c); so.add_clause(forbid(c))
    save()
    print("Grid",A,B,"complete:",done,"P6-free masks with gamma=4:",len(good),
          "of",1<<g.active.bit_count(),"distinct masks;",dict(stats),
          "seconds:",round(monotonic()-start,2),flush=True)
    print("First survivor masks (zero-based bits in sorted key order):",sorted(good)[:15])
'''
(work/"grid.py").write_text(src)
ns = {}
exec(src, ns)
ns["search"](6, 6, work)
```
