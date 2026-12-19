```python
from itertools import combinations as C, combinations_with_replacement, product
from functools import lru_cache
from collections import Counter
import networkx as nx
from pysat.solvers import Solver
from pysat.formula import IDPool
import time

start=time.monotonic()
pc=int.bit_count
def bits(m):
    while m:
        z=m&-m
        yield z.bit_length()-1
        m^=z
def subs(m):
    s=m
    while True:
        yield s
        if not s: break
        s=(s-1)&m
def tr(F,n):
    return tuple(sum(1<<i for i,f in enumerate(F) if f>>j&1) for j in range(n))

types={}
for k,F,n in [('P',(3,6),3),('B',(7,4),3),('S',(15,),4)]:
    types[k+str(len(F))]=F,n
    types[k+str(n)]=tr(F,n),len(F)
forests=sorted((f for f in combinations_with_replacement(sorted(types),3)
                if sum(len(types[t][0]) for t in f)==7),
               key=lambda f:(-sum(t.startswith('P') for t in f),f))

@lru_cache(None)
def profiles(i,j):
    return [(a,b,t,u) for a,b,t,u in product(range(5),range(5),range(5),range(4))
            if a+t<=4 and i+j+a+b+t+u==13 and
            (not a+b or j<=5-b) and (not t+u or i<=4-u)]

@lru_cache(None)
def margins(P,Q,n):
    p=[0]; q=[0]
    for v in P: p.append(p[-1]+v)
    for v in Q: q.append(q[-1]+v)
    return {(t,u) for t in range(5) for u in range(n-3)
            if all(p[i]+q[j]<=t*min(3,j)+u*min(4,j)+(4-t)*min(3,i+j)
                   +(n-4-u)*min(4,i+j) for i in range(len(p)) for j in range(len(q)))}
def mt(g):
    return [margins(tuple(sorted((v for i,v in enumerate(g) if m>>i&1),reverse=True)),
                    tuple(sorted((v for i,v in enumerate(g) if not m>>i&1),reverse=True)),len(g))
            for m in range(1<<len(g))]

class Family:
    def __init__(self,f):
        F=[]; o=0
        for t in f:
            ff,n=types[t]; F.extend(x<<o for x in ff); o+=n
        self.F=tuple(F); self.G=tr(F,8)
        self.E=[(x,y) for x,v in enumerate(F) for y in bits(v)]
        self.D={p:i for i,p in enumerate(self.E)}
        H=nx.Graph()
        H.add_nodes_from((v,{'shore':v<7}) for v in range(15))
        H.add_edges_from((x,y+7) for x,y in self.E)
        self.aut=[(tuple(a[i] for i in range(7)),tuple(self.D[a[x],a[y+7]-7] for x,y in self.E))
                  for a in nx.isomorphism.GraphMatcher(H,H,node_match=lambda a,b:a==b).isomorphisms_iter()]

    @lru_cache(None)
    def prepare(self,mark):
        F,G,E,D=self.F,self.G,self.E,self.D
        dr=[5+(i==mark) for i in range(7)]; dc=[5]*8
        g=tuple(d-pc(f) for d,f in zip(dr+dc,F+G))
        rr,cc=mt(g[:7]),mt(g[7:])
        opts=[[] for _ in E]
        for I in range(1,128):
            N=M=0
            for v in bits(I): M|=N&F[v]; N|=F[v]
            for y in bits(N&~M):
                x=(G[y]&I).bit_length()-1; e=D[x,y]
                for extra in subs(255^N):
                    J=(1<<y)|extra
                    NJ=0
                    for v in bits(J): NJ|=G[v]
                    for a,b,t,u in profiles(pc(I),pc(J)):
                        # Expansion makes each witness maximal on either shore.
                        if not a+b and extra!=255^N: continue
                        if not t+u and I!=((1<<x)|(127^NJ)): continue
                        if (t,u) not in rr[I] or (a,b) not in cc[J]: continue
                        bad=False; forbid=0; need=[]
                        for H,w,ng,degs,z,low,un,rev in (
                            (I,x,F,dr,pc(I)+a+b,a+b,b,False),
                            (J,y,G,dc,pc(J)+t+u,t+u,u,True)):
                            for v in bits(H):
                                d=degs[v]-(v==w)
                                if d>z+2: bad=True; break
                                if d<z+2: continue
                                em=lambda c:1<<D[(c,v) if rev else (v,c)]
                                for q in bits(H&~(1<<v)&~(1<<w)):
                                    if ng[q]&~ng[v]: bad=True; break
                                    forbid|=sum(em(c) for c in bits(ng[q]))
                                if low:
                                    Z=ng[v]&~((1<<(x if rev else y)) if v==w else 0)
                                    need.append((sum(em(c) for c in bits(Z)),3+un))
                        if not bad: opts[e].append(((J,t,u),(I,a,b),forbid,tuple(need)))
        return g,opts

    def trim(self,mark,target):
        g,raw=self.prepare(mark)
        os={e:[(r,c) for r,c,F,K in raw[e] if not F&target and
               all(pc(m&~target)>=k for m,k in K)] for e in bits(target)}
        adj=[[] for _ in g]
        for e in os:
            if not os[e]: return None
            x,y=self.E[e]
            adj[x].append((y+7,e)); adj[y+7].append((x,e))
        @lru_cache(None)
        def allowed(v,skip):
            n=7+(v>=7); states={(0,0,0)}
            for w,e in adj[v]:
                if e==skip: continue
                choices={o[int(v>=7)] for o in os[e] if o[int(w>=7)] in allowed(w,e)}
                states={(I|J,t+a,u+b) for I,t,u in states for J,a,b in choices
                        if not I&J and t+a<=4 and u+b<=n-4 and t+a+u+b<=n-g[v]}
                if not states: return frozenset()
            return frozenset(p for p in {o[int(v>=7)] for o in os[skip]}
                             if any(not p[0]&I and p[1]+t<=4 and p[2]+u<=n-4
                                    and p[1]+t+p[2]+u<=n-g[v] for I,t,u in states))
        trimmed={}
        for e in os:
            x,y=self.E[e]; xs,ys=allowed(x,e),allowed(y+7,e)
            trimmed[e]=[(r,c) for r,c in os[e] if r in xs and c in ys]
            if not trimmed[e]: return None
        return trimmed if any(t+u and a+b for pairs in trimmed.values()
                              for (_,t,u),(_,a,b) in pairs) else None

def exact(fam,mark,opts,budget):
    F,G,E=fam.F,fam.G,fam.E; g,_=fam.prepare(mark)
    V=IDPool().id; cnf=[]; add=cnf.append
    def ge(xs,k,guard=()):
        if k:
            for c in C(xs,len(xs)-k+1): add([*guard,*c])
    def le(xs,k,guard=()):
        if k<len(xs):
            for c in C(xs,k+1): add([*guard,*(-x for x in c)])
    def eq(xs,k,guard=()):
        le(xs,k,guard); ge(xs,k,guard)
    B=[[[V(('b',s,i,j)) for j in range(n)] for i in range(n)] for s,n in enumerate((7,8))]
    @lru_cache(None)
    def avoid(s,H,j):
        z=V(('avoids',s,H,j))
        xs=[B[s][i][j] for i in bits(H)]
        add([z,*xs])
        for x in xs: add([-z,-x])
        return z

    for s,n in enumerate((7,8)):
        ng=(F,G)[s]; block=B[s]
        matching=[[V(('matching',s,i,j)) for j in range(n)] for i in range(n)]
        for i in range(n):
            eq(block[i],g[s*7+i])
            eq(matching[i],1)
            for x,m in zip(block[i],matching[i]): add([-m,x])
        for j in range(n):
            eq([r[j] for r in block],3+(j>=4))
            le([r[j] for r in matching],1)
        for j in range(n-1):
            if j==3 or (j<3 and s): continue
            guard=[]
            for i in range(n):
                x,y=block[i][j:j+2]
                add(guard+[-x,y])
                if i+1<n:
                    z=V(('prefix',s,j,i))
                    add(guard+[-x,-y,z]); add(guard+[x,y,z]); guard=[-z]
        for J in range(1,1<<(n-4)):
            cols=[4+j for j in bits(J)]
            for C0 in C(range(n),n-len(cols)-2):
                add([block[i][j] for i in C0 for j in cols])
        for H in range(1,1<<n):
            N=0
            for i in bits(H): N|=ng[i]
            k=n+pc(N)-pc(H)-3
            if k<0: return 'UNSAT',None
            if k<n: le([avoid(s,H,j) for j in range(n)],k)

    @lru_cache(None)
    def supports(s,H,matched,un,otherlow):
        z=V(('sizes',s,H,matched,un,otherlow))
        n=7+s
        A=[avoid(s,H,j) for j in range(4)]
        T=[avoid(s,H,j) for j in range(4,n)]
        # Every eligible unmatched copy is necessarily in the maximal
        # rectangle. So is every eligible matched copy if the other shore
        # contains no lows. Otherwise its matching partner may block it.
        eq(T,un,[-z])
        (ge if otherlow else eq)(A,matched,[-z])
        return z

    endpoints=[[] for _ in range(15)]
    both=[]
    for e,pairs in opts.items():
        choices=[]; x,y=E[e]
        for h,(r,c) in enumerate(pairs):
            J,t,u=r; I,a,b=c
            z=V(('choice',e,h)); choices.append(z)
            add([-z,supports(0,I,t,u,bool(a+b))])
            add([-z,supports(1,J,a,b,bool(t+u))])
            if a+b and t+u:
                assert a+t==4
                both.append(z)
                for j in range(4): add([-z,avoid(0,I,j),avoid(1,J,j)])
            # With an empty low shore all its eligible matched copies
            # must be blocked by selected partners on the other shore.
            elif a+b or t+u:
                for j in range(4):
                    # If both copies are eligible, the one on the nonempty
                    # shore is selected automatically. An eligible copy on
                    # the empty shore needs an eligible opposite copy.
                    s=int(not (a+b))  # s=1 is the low-row block
                    L0=avoid(0,I,j); L1=avoid(1,J,j)
                    empty,full=(L1,L0) if s else (L0,L1)
                    add([-z,-empty,full])
            endpoints[x].append((e,z,r)); endpoints[7+y].append((e,z,c))
        add(choices)
    add(both)
    for v,es in enumerate(endpoints):
        n=7+(v>=7)
        for (e,z,(I,a,b)),(ee,zz,(J,c,d)) in C(es,2):
            if e!=ee and (I&J or a+c>4 or b+d>n-4 or a+b+c+d>n-g[v]):
                add([-z,-zz])

    with Solver(name='cadical195',bootstrap_with=cnf) as sl:
        for iteration in range(300):
            if time.monotonic()-start>266: return 'UNKNOWN',None
            sl.conf_budget(budget)
            ok=sl.solve_limited()
            if ok is not True: return ('UNSAT' if ok is False else 'UNKNOWN'),None
            pos=set(v for v in sl.get_model() if v>0)
            m=[[sum(1<<j for j,z in enumerate(row) if z in pos) for row in b] for b in B]
            rows=[f|(v<<8) for f,v in zip(F,m[0])]
            rows.extend(z|((1<<(8+i)) if i<4 else 0) for i,z in enumerate(tr(m[1],8)))
            neighborhoods=[0]*32768; score={}; mixed={}; cuts=set()
            for I in range(1,32768):
                i=(I&-I).bit_length()-1
                J=neighborhoods[I]=neighborhoods[I^(1<<i)]|rows[i]
                if pc(I)>12: continue
                if pc(J)<pc(I)+3:
                    cut=[]
                    for q in bits(I):
                        for c in bits(32767^J):
                            if q<7 and c>=8: cut.append(B[0][q][c-8])
                            if q>=7 and c<8: cut.append(B[1][c][q-7])
                    cuts.add(tuple(cut))
                elif pc(J)==pc(I)+3:
                    for e,(x,y) in enumerate(E):
                        if I>>x&1 and not neighborhoods[I^(1<<x)]>>y&1:
                            W=(32767^J)|(1<<y)
                            score[e]=(I,W)
                            if I>>7 and W>>8: mixed[e]=(I,W)
            if cuts:
                for cut in cuts: sl.add_clause(list(cut))
                continue
            assert set(opts)<=score.keys() and mixed
            M=[next(j+8 for j in range(7) if V(('matching',0,i,j)) in pos) for i in range(7)]
            M.extend(next(i for i in range(8) if V(('matching',1,i,j)) in pos) for j in range(8))
            return 'SAT',dict(rows=rows,matching=M,heavy=E,rectangles=score,both=mixed)
    return 'UNKNOWN',None

families=[(f,Family(f)) for f in forests]
for size in (10,9,8,7,6):
    stats=Counter(); found=False; pending=[]
    for f,fam in families:
        if size==10 and f not in [('P2','P2','P3'),('B2','P2','P3')]: continue
        cc=Counter()
        for mark in range(7):
            if min(a[mark] for a,_ in fam.aut)<mark: continue
            perms=[p for a,p in fam.aut if a[mark]==mark]
            misses=sorted(C(range(12),12-size),key=lambda m:(-len({e//4 for e in m}),m))
            for miss in misses:
                if any(tuple(sorted(p[e] for e in miss))<miss for p in perms): continue
                if time.monotonic()-start>265:
                    print('STOP',size,f,mark,miss,dict(cc),'pending',pending,flush=True)
                    raise SystemExit
                target=4095^sum(1<<e for e in miss)
                opts=fam.trim(mark,target)
                if opts is None: cc['projection']+=1; continue
                status,result=exact(fam,mark,opts,30000 if size==10 else 3000)
                cc[status]+=1
                if status=='UNKNOWN': pending.append((f,mark,miss))
                if result:
                    print('ATTAINED',size,f,mark,miss,result,flush=True)
                    found=True; break
            if found: break
        stats.update(cc)
        print(size,f,dict(cc),'elapsed',round(time.monotonic()-start,1),flush=True)
        if found: break
    print('LEVEL',size,dict(stats),'pending',pending,flush=True)
    if found: break
```
