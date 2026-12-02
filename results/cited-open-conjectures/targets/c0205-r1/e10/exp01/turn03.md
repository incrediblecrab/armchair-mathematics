```python
import itertools as I
from collections import Counter
import hashlib, json, time
import networkx as nx
from pysat.solvers import Solver

start = time.monotonic()
def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def forests():
    types = {}
    for n in range(1,9):
        for g in ([nx.empty_graph(1)] if n == 1 else nx.nonisomorphic_trees(n)):
            if n > 1 and n-1+sum(d==1 for _,d in g.degree()) > 9:
                continue
            depth = nx.single_source_shortest_path_length(g,0)
            for flip in range(2):
                c = {v:(d+flip)%2 for v,d in depth.items()}
                def root(v,p):
                    return str(c[v])+"("+''.join(sorted(root(w,v) for w in g[v] if w!=p))+")"
                key = (n,min(root(v,-1) for v in g))
                if key in types: continue
                x,y = [sorted(v for v in g if c[v]==i) for i in range(2)]
                e = tuple(sorted((x.index(u),y.index(v)) for u in x for v in g[u]))
                types[key] = (len(x),len(y),e)
    for P in I.combinations_with_replacement([types[k] for k in sorted(types)],3):
        if sum(p[0] for p in P)!=7 or sum(p[1] for p in P)!=8: continue
        a=b=0; E=[]
        for x,y,e in P:
            E.extend((i+a,j+b) for i,j in e)
            a+=x; b+=y
        yield tuple(sorted(E))

class Problem:
    def __init__(self,E,side):
        self.m = m = (7,8)[side]
        self.F = F = (1<<m)-1
        self.J = J = [tuple(bits(i)) for i in range(F+1)]
        ends = [(e[side],e[1-side]) for e in E]
        self.d = d = [sum(i==v for i,j in ends) for v in range(m)]
        H = [sum(1<<j for i,j in ends if i==v) for v in range(m)]
        self.hn = hn = [0]*(F+1)
        self.uniq = uniq = [0]*(F+1)
        self.cuts = cuts = []
        self.ub = 0
        self.impossible = False
        for U in range(1,F+1):
            v = (U&-U).bit_length()-1
            hn[U] = hn[U^(1<<v)]|H[v]
            b = hn[U].bit_count()
            if b+m-len(J[U])<4: self.impossible=True
            cnt = Counter(j for i,j in ends if U>>i&1)
            mask = sum(1<<k for k,(i,j) in enumerate(ends) if U>>i&1 and cnt[j]==1)
            uniq[U] = mask
            if not mask or b>4: continue
            for tt in I.combinations(J[F^U],4-b):
                T=sum(1<<i for i in tt)
                W=F^(U|T)
                # The in-boundary of W can use only T and matching partners of W.
                if W and (len(J[W])<b or m-len(J[U])-1<3): continue
                base=[5-h for h in d]
                lim=[m-1-(len(J[W]) if U>>i&1 else 0) for i in range(m)]
                if any(r>v for r,v in zip(base,lim)): continue
                if m==7 and not any(r<v and all(base[j]>=0 for j in range(m) if j!=i)
                                      for i,(r,v) in enumerate(zip(base,lim))): continue
                caps=[len(J[U])-((U>>j)&1) for j in J[U|T]]
                cap=sum(min(4,c) for c in caps)-max(0,4-len(J[W])-sum(c<=3 for c in caps))
                if sum(base[i] for i in J[U])>cap: continue
                cuts.append((U,W,mask))
                self.ub |= mask

    def interiors(self):
        if self.impossible: return {}
        m,F,J=self.m,self.F,self.J
        s=Solver(name="g4")
        ids=I.count(1)
        def var(): return next(ids)
        def lo(L,k):
            if k>len(L): s.add_clause([])
            elif k>0:
                for t in I.combinations(L,len(L)-k+1): s.add_clause(t)
        def eq(L,k):
            lo(L,k); lo([-a for a in L],len(L)-k)
        A={(i,j):var() for i in range(m) for j in range(m) if i!=j}
        M=[var() for _ in range(m)]
        exc=[var() for _ in range(m)] if m==7 else []
        eq(M,4)
        if exc: eq(exc,1)
        for i in range(m):
            eq([A[i,j] for j in range(m) if j!=i]+([-exc[i]] if exc else []),
               5+bool(exc)-self.d[i])
            eq([A[j,i] for j in range(m) if j!=i]+[M[i]],4)
        flags=[var() for _ in range(12)]
        Ws=[[] for _ in flags]
        for U,W,mask in self.cuts:
            c=var()
            for i in J[U]:
                for j in J[W]: s.add_clause([-c,-A[i,j]])
            for k in bits(mask): Ws[k].append(c)
        for z,cs in zip(flags,Ws): s.add_clause([-z]+cs)
        ans={}
        while s.solve():
            vals=set(a for a in s.get_model() if a>0)
            rows=[sum(1<<j for j in range(m) if i!=j and A[i,j] in vals) for i in range(m)]
            cols=[sum(1<<i for i in range(m) if i!=j and A[i,j] in vals) for j in range(m)]
            matched=sum(1<<i for i in range(m) if M[i] in vals)
            O=[0]*(F+1); P=O[:]; mask=0; ok=True
            for U in range(1,F+1):
                u=U&-U; i=u.bit_length()-1
                O[U]=O[U^u]|rows[i]; P[U]=P[U^u]|cols[i]
                out=O[U]&(F^U); pred=P[U]&(F^U)
                nout=out.bit_count()+self.hn[U].bit_count()
                if nout<4:
                    s.add_clause([A[i,j] for i in J[U] for j in J[F^(U|out)]])
                    ok=False
                elif nout==4: mask |= self.uniq[U]
                if pred.bit_count()+(matched&U).bit_count()<4:
                    s.add_clause([M[j] for j in J[U&~matched]]+
                                 [A[i,j] for i in J[F^(U|pred)] for j in J[U]])
                    ok=False
            if not ok: continue
            assert not (mask & ~self.ub)
            for old in list(ans):
                if old&mask==old: del ans[old]
            ans[mask]=(rows,matched)
            # Do not enumerate subsets of an already represented mask.
            s.add_clause([flags[k] for k in range(12) if not (mask>>k&1)])
        s.delete()
        return ans

def assemble(E,X,Y):
    rx,mx=X; ry,my=Y
    rows=[sum(1<<j for j in range(7) if rx[j]>>i&1) for i in range(7)]+[v<<7 for v in ry]
    for i,j in zip(bits(mx),bits(my)): rows[i]|=1<<(7+j)
    for i,j in E: rows[7+j]|=1<<i
    return rows

def verify(rows,E):
    n=len(rows); F=(1<<n)-1
    cols=[sum(1<<i for i,r in enumerate(rows) if r>>j&1) for j in range(n)]
    assert all(not(r>>i&1) for i,r in enumerate(rows))
    assert [(r.bit_count()) for r in rows]==[4]*7+[5]*8
    assert sorted(c.bit_count() for c in cols[:7])==[5]*6+[6]
    assert all(c.bit_count()==4 for c in cols[7:])
    def reach(adj,u,live):
        seen=front=1<<u
        while front:
            nxt=0
            for i in bits(front): nxt|=adj[i]
            front=nxt&live&~seen; seen|=front
        return seen
    wit={}; passed=0
    for size in range(4):
        for S in I.combinations(range(n),size):
            live=F^sum(1<<i for i in S)
            u=next(bits(live))
            assert reach(rows,u,live)==reach(cols,u,live)==live
            passed+=1
            for k,(i,j) in enumerate(E):
                a,b=7+j,i
                if k in wit or not ((live>>a)&(live>>b)&1): continue
                r=rows.copy(); r[a]^=1<<b
                L=reach(r,a,live)
                if not (L>>b&1): wit[k]=(a,b,S,list(bits(L)))
    return passed,wit

P=[]
for E in forests():
    X,Y=Problem(E,0),Problem(E,1)
    P.append(((X.ub|Y.ub).bit_count(),E,X,Y))
P.sort(key=lambda t:(-t[0],t[1]))
print("forest upper bounds",sorted(Counter(t[0] for t in P).items()),flush=True)
best=-1; bestrows=None; examined=0; exact=Counter(); audit=[]
for ub,E,X,Y in P:
    if ub<=best: break
    ax=X.interiors(); ay=Y.interiors() if ax else {}
    score=-1
    for a in ax:
        for b in ay:
            v=(a|b).bit_count()
            score=max(score,v)
            if v>best:
                best=v; bestrows=assemble(E,ax[a],ay[b]); bestE=E; bestmask=a|b
                print("attained",best,"elapsed",round(time.monotonic()-start,1),flush=True)
    examined+=1; exact[score]+=1
    audit.append((E,ub,sorted(ax),sorted(ay)))
    if examined%25==0: print("joined",examined,"next upper bound <=",ub,flush=True)
print("exact maximum",best,"joined",examined,"bounded without join",len(P)-examined,
      "exact histogram for joined shapes",sorted(exact.items()),flush=True)
passed,wit=verify(bestrows,bestE)
assert sum(1<<k for k in wit)==bestmask and passed==576
print("attaining rows",bestrows,"heavy edges (X,Y-local)",bestE,
      "passed",passed,"heavy witnesses (tail,head,S,L)",list(wit.values()))
print("audit sha256",hashlib.sha256(json.dumps(audit,separators=(',',':')).encode()).hexdigest(),
      "seconds",round(time.monotonic()-start,1))
```
