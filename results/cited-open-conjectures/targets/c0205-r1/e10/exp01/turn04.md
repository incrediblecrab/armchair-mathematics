```python
import itertools as I, time, hashlib, json
from collections import Counter
import networkx as nx
import pysat
from pysat.solvers import Solver

start=time.monotonic()
def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s^=b
J=[tuple(bits(s)) for s in range(256)]

def forests():
    types={}
    for n in range(1,14):
        T={}
        for g in ([nx.empty_graph(1)] if n==1 else nx.nonisomorphic_trees(n)):
            z=nx.single_source_shortest_path_length(g,0)
            for flip in range(2):
                c={v:(d+flip)%2 for v,d in z.items()}
                x,y=[sorted(v for v in g if c[v]==i) for i in range(2)]
                if len(x)>7 or len(y)>8: continue
                def root(v,p):
                    return str(c[v])+"("+''.join(sorted(root(w,v) for w in g[v] if w!=p))+")"
                key=min(root(v,-1) for v in g)
                if key not in T:
                    E=tuple(sorted((x.index(u),y.index(v)) for u in x for v in g[u]))
                    T[key]=(len(x),len(y),E,n==1 or n-1+sum(d==1 for _,d in g.degree())<=9)
        types[n]=[T[k] for k in sorted(T)]
    for a in range(1,6):
        for b in range(a,(15-a)//2+1):
            c=15-a-b
            for i,A in enumerate(types[a]):
                for j,B in enumerate(types[b]):
                    if a==b and j<i: continue
                    for k,C in enumerate(types[c]):
                        if b==c and k<j: continue
                        if A[0]+B[0]+C[0]!=7: continue
                        x=y=0; E=[]
                        for nx_,ny_,e,_ in (A,B,C):
                            E.extend((x+p,y+q) for p,q in e)
                            x+=nx_; y+=ny_
                        yield tuple(sorted(E)), A[3] and B[3] and C[3]

class Shore:
    def __init__(self,E,side):
        self.m=m=(7,8)[side]; self.F=F=(1<<m)-1
        H=[0]*m; line=[0]*m; opp=[0]*(15-m)
        for k,e in enumerate(E):
            i,j=e[side],e[1-side]
            H[i]|=1<<j; line[i]|=1<<k; opp[j]|=1<<k
        self.d=d=[h.bit_count() for h in H]
        self.ub=0; self.cuts=[]; self.ok=False
        if max(d)>5+(m==7) or sum(h>5 for h in d)>(m==7): return
        base=[5-h for h in d]
        self.hn=hn=[0]*(F+1)
        dup=hn[:]; inc=hn[:]; self.unique=un=hn[:]
        for U in range(1,F+1):
            a=U&-U; V=U^a; i=a.bit_length()-1
            hn[U]=hn[V]|H[i]; dup[U]=dup[V]|(hn[V]&H[i]); inc[U]=inc[V]|line[i]
            b=hn[U].bit_count(); u=U.bit_count()
            if b+m-u<4: return
            w=m-u-(4-b)
            if b>4 or w<0 or (w and (w<b or m-u-1<3)): continue
            if any(base[i]>m-w-1 for i in J[U]): continue
            if m==7 and not any(base[i]<m-1-(w if U>>i&1 else 0)
                                and all(i==j or base[j]>=0 for j in range(m)) for i in range(m)): continue
            cap=u*min(4,u-1)+(4-b)*min(4,u)
            cheap=(u if u<=4 else 0)+(4-b if u<=3 else 0)
            cap-=max(0,4-w-cheap)
            if sum(base[i] for i in J[U])>cap: continue
            # A candidate mark is indexed by the unique incident arc to each singly hit head.
            mask=inc[U]&sum(opp[j] for j in bits(hn[U]^dup[U]))
            if not mask: continue
            un[U]=mask; self.ub|=mask
            for t in I.combinations(J[F^U],4-b):
                self.cuts.append((U,F^(U|sum(1<<j for j in t)),mask))
        self.ok=True

    def interiors(self):
        if not self.ok: return {}
        m,F=self.m,self.F
        s=Solver(name="g4"); ids=I.count(1)
        def var(): return next(ids)
        def lo(L,k):
            if k>len(L): s.add_clause([])
            elif k>0:
                for t in I.combinations(L,len(L)-k+1): s.add_clause(t)
        def eq(L,k):
            lo(L,k); lo([-a for a in L],len(L)-k)
        A={(i,j):var() for i in range(m) for j in range(m) if i!=j}
        M=[var() for i in range(m)]
        exc=[var() for i in range(m)] if m==7 else []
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
            vals={a for a in s.get_model() if a>0}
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
                elif nout==4: mask|=self.unique[U]
                if pred.bit_count()+(matched&U).bit_count()<4:
                    s.add_clause([M[j] for j in J[U&~matched]]+
                                 [A[i,j] for i in J[F^(U|pred)] for j in J[U]])
                    ok=False
            if not ok: continue
            for old in list(ans):
                if old&mask==old: del ans[old]
            ans[mask]=(rows,matched)
            s.add_clause([flags[k] for k in range(12) if not (mask>>k&1)])
        s.delete()
        return ans

def assemble(E,X,Y):
    rx,mx=X; ry,my=Y
    rows=[sum(1<<j for j in range(7) if rx[j]>>i&1) for i in range(7)]+[v<<7 for v in ry]
    for i,j in zip(bits(mx),bits(my)): rows[i]|=1<<(7+j)
    for i,j in E: rows[7+j]|=1<<i
    return rows

def verify(rows):
    F=(1<<15)-1
    cols=[sum(1<<i for i,r in enumerate(rows) if r>>j&1) for j in range(15)]
    assert [r.bit_count() for r in rows]==[4]*7+[5]*8
    assert sorted(c.bit_count() for c in cols[:7])==[5]*6+[6]
    assert all(c.bit_count()==4 for c in cols[7:])
    assert not any(r>>i&1 for i,r in enumerate(rows))
    def reach(adj,u,live):
        seen=front=1<<u
        while front:
            nxt=0
            for i in bits(front): nxt|=adj[i]
            front=nxt&live&~seen; seen|=front
        return seen
    wit={}; passed=0
    for size in range(4):
        for S in I.combinations(range(15),size):
            live=F^sum(1<<i for i in S)
            u=next(bits(live))
            assert reach(rows,u,live)==reach(cols,u,live)==live
            passed+=1
            for a in bits(live):
                for b in bits(rows[a]&live):
                    if (a,b) in wit: continue
                    r=rows.copy(); r[a]^=1<<b
                    L=reach(r,a,live)
                    if not (L>>b&1): wit[a,b]=(S,list(bits(L)))
    print("passed",passed,"critical",len(wit),"heavy",[(e,v) for e,v in wit.items() if e[0]>=7>e[1]])
    return {(a,b) for a,b in wit if a>=7>b}

hist=Counter(); restricted=Counter(); rec=[]; queue=[]
for E,valid in forests():
    X,Y=Shore(E,0),Shore(E,1)
    ub=(X.ub|Y.ub).bit_count() if X.ok and Y.ok else -1
    hist[ub]+=1
    if valid: restricted[ub]+=1
    rec.append((E,valid,(X.ub,Y.ub) if ub>=0 else None))
    if ub>=0: queue.append((ub,E,valid))
print("versions",nx.__version__,pysat.__version__,"forests",len(rec),"unrestricted arithmetic bounds",sorted(hist.items()),
      "restricted",sorted(restricted.items()),"sha256",hashlib.sha256(json.dumps(rec,separators=(',',':')).encode()).hexdigest(),
      "seconds",round(time.monotonic()-start,1),flush=True)
queue.sort(key=lambda t:(-t[0],t[1]))
best=-1; exact=Counter(); audit=[]; bestrows=None; examined=0
for ub,E,valid in queue:
    if ub<=best or time.monotonic()-start>246: break
    ax=Shore(E,0).interiors(); ay=Shore(E,1).interiors() if ax else {}
    score=-1
    for a in ax:
        for b in ay:
            v=(a|b).bit_count(); score=max(score,v)
            if v>best:
                best=v; bestrows=assemble(E,ax[a],ay[b]); bestE=E; bestmask=a|b
                print("attained",best,"structural bound",valid,"seconds",round(time.monotonic()-start,1),flush=True)
    examined+=1; exact[score]+=1
    audit.append((E,ub,sorted(ax),sorted(ay)))
    if examined%1000==0: print("examined",examined,"ub",ub,"seconds",round(time.monotonic()-start,1),flush=True)
upper=max(best,queue[examined][0]) if examined<len(queue) else best
print("unrestricted certified interval",best,upper,"joined",examined,"exact scores",sorted(exact.items()),"rows",bestrows,
      "sha256",hashlib.sha256(json.dumps(audit,separators=(',',':')).encode()).hexdigest(),flush=True)
assert verify(bestrows)=={(7+j,i) for k,(i,j) in enumerate(bestE) if bestmask>>k&1}
```

