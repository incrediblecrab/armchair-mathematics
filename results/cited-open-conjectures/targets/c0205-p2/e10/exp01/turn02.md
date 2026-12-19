```python
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache
from collections import Counter
import time
import networkx as nx
from pysat.solvers import Solver
from pysat.formula import IDPool

start = time.monotonic()
pc = int.bit_count

def bits(m):
    while m:
        z = m & -m
        yield z.bit_length()-1
        m ^= z

def subs(m):
    s = m
    while True:
        yield s
        if not s:
            break
        s = (s-1) & m

def trans(F,n):
    return tuple(sum(1<<i for i,f in enumerate(F) if f>>j&1) for j in range(n))

types = {}
for k,F,n in [('P',(3,6),3),('B',(7,4),3),('S',(15,),4)]:
    types[k+str(len(F))] = F,n
    types[k+str(n)] = trans(F,n),len(F)
forests = sorted((f for f in combinations_with_replacement(sorted(types),3)
                  if sum(len(types[t][0]) for t in f)==7),
                 key=lambda f:(-sum(t.startswith('P') for t in f),f))

@lru_cache(None)
def profiles(i,j):
    return [(a,b,t,u) for a,b,t,u in product(range(5),range(5),range(5),range(4))
            if a+t<=4 and i+j+a+b+t+u==13 and
            (not a+b or j<=5-b) and (not t+u or i<=4-u)]

@lru_cache(None)
def margin(P,Q,n):
    p=[0]; q=[0]
    for g in P: p.append(p[-1]+g)
    for g in Q: q.append(q[-1]+g)
    return {(t,u) for t in range(5) for u in range(n-3)
            if all(p[i]+q[j]<=t*min(3,j)+u*min(4,j)+(4-t)*min(3,i+j)
                   +(n-4-u)*min(4,i+j) for i in range(len(p)) for j in range(len(q)))}

def mt(g):
    return [margin(tuple(sorted((v for i,v in enumerate(g) if m>>i&1),reverse=True)),
                   tuple(sorted((v for i,v in enumerate(g) if not m>>i&1),reverse=True)),len(g))
            for m in range(1<<len(g))]

class Family:
    def __init__(self,f):
        F=[]; o=0
        for t in f:
            ff,n=types[t]
            F.extend(x<<o for x in ff); o+=n
        self.F=tuple(F); self.G=trans(F,8)
        self.E=[(x,y) for x,v in enumerate(F) for y in bits(v)]
        self.D={p:i for i,p in enumerate(self.E)}
        H=nx.Graph()
        H.add_nodes_from((v,{'shore':v<7}) for v in range(15))
        H.add_edges_from((x,y+7) for x,y in self.E)
        self.aut=[]
        for a in nx.isomorphism.GraphMatcher(H,H,node_match=lambda a,b:a==b).isomorphisms_iter():
            self.aut.append((tuple(a[i] for i in range(7)),
                             tuple(self.D[a[x],a[y+7]-7] for x,y in self.E)))
        self.options={}

    def prepare(self,mark):
        if mark in self.options:
            return self.options[mark]
        F,G,E,D=self.F,self.G,self.E,self.D
        dr=[5+(i==mark) for i in range(7)]; dc=[5]*8
        g=tuple(d-pc(f) for d,f in zip(dr+dc,F+G))
        rr,cc=mt(g[:7]),mt(g[7:])
        opts=[[] for _ in E]
        for I in range(1,128):
            N=M=0
            for v in bits(I):
                M|=N&F[v]; N|=F[v]
            for y in bits(N&~M):
                x=(G[y]&I).bit_length()-1; e=D[x,y]
                for extra in subs(255^N):
                    J=(1<<y)|extra
                    for a,b,t,u in profiles(pc(I),pc(J)):
                        if (t,u) not in rr[I] or (a,b) not in cc[J]:
                            continue
                        bad=False; forbid=0; need=[]
                        for H,w,ng,degs,z,low,un,rev in (
                            (I,x,F,dr,pc(I)+a+b,a+b,b,False),
                            (J,y,G,dc,pc(J)+t+u,t+u,u,True)):
                            for v in bits(H):
                                d=degs[v]-(v==w)
                                if d>z+2:
                                    bad=True; break
                                if d<z+2: continue
                                em=lambda c:1<<D[(c,v) if rev else (v,c)]
                                for q in bits(H&~(1<<v)&~(1<<w)):
                                    if ng[q]&~ng[v]:
                                        bad=True; break
                                    forbid|=sum(em(c) for c in bits(ng[q]))
                                if low:
                                    C=ng[v]&~((1<<(x if rev else y)) if v==w else 0)
                                    need.append((sum(em(c) for c in bits(C)),3+un))
                        if not bad:
                            opts[e].append(((J,t,u),(I,a,b),forbid,tuple(need)))
        self.options[mark]=g,opts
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
            n=7+(v>=7)
            states={(0,0,0)}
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
            x,y=self.E[e]
            xs,ys=allowed(x,e),allowed(y+7,e)
            trimmed[e]=[(r,c) for r,c in os[e] if r in xs and c in ys]
            if not trimmed[e]: return None
        if not any(t+u and a+b for pairs in trimmed.values()
                   for (_,t,u),(_,a,b) in pairs): return None
        return trimmed

def exact(fam,mark,options,budget):
    ids=IDPool(); V=ids.id
    clauses=[]; add=clauses.append
    def card(xs,k,guard=()):
        for C in combinations(xs,k+1): add([*guard,*(-x for x in C)])
        for C in combinations(xs,len(xs)-k+1): add([*guard,*C])
    F,G,E=fam.F,fam.G,fam.E
    g,_=fam.prepare(mark)
    blocks=[]
    for sh,n in enumerate((7,8)):
        B=[[V(('b',sh,i,j)) for j in range(n)] for i in range(n)]
        blocks.append(B)
        for i,row in enumerate(B): card(row,g[sh*7+i])
        for j in range(n): card([r[j] for r in B],3+(j>=4))
        # Lexicographically order exchangeable low copies. Matched-pair
        # labels are shared, so order their supports on just one shore.
        for j in range(n-1):
            if j==3 or (j<3 and sh): continue
            prefix=None
            for i in range(n):
                x,y=B[i][j:j+2]
                guard=[] if prefix is None else [-prefix]
                add(guard+[-x,y])
                if i+1<n:
                    z=V(('prefix',sh,j,i))
                    add(guard+[-x,-y,z]); add(guard+[x,y,z])
                    prefix=z
        # Expansion on low copies is equivalent here to expansion by three
        # on the nonempty subsets of unmatched low copies.
        for J in range(1,1<<(n-4)):
            cols=[4+j for j in bits(J)]
            for C in combinations(range(n), n-(len(cols)+2)):
                add([B[i][j] for i in C for j in cols])

    hasboth=[]
    def mem(e,sh,i): return V(('mem',e,sh,i))
    for e,pairs in options.items():
        sel={}
        for sh,n in enumerate((7,8)):
            # sh=0: opposite high columns J and low columns T; sh=1: I,A.
            nh=15-n
            for sig in sorted({p[sh] for p in pairs}):
                H,t,u=sig
                s=V(('sig',e,sh,sig)); sel[sh,sig]=s
                for i in range(nh):
                    add([-s,mem(e,sh,i) if H>>i&1 else -mem(e,sh,i)])
                card([mem(e,sh,nh+i) for i in range(4)],t,[-s])
                card([mem(e,sh,nh+i) for i in range(4,n)],u,[-s])
            for i in range(n):
                for j in range(n):
                    add([-mem(e,1-sh,i),-mem(e,sh,nh+j),-blocks[sh][i][j]])
        choices=[]
        for h,(r,c) in enumerate(pairs):
            z=V(('choice',e,h)); choices.append(z)
            add([-z,sel[0,r]]); add([-z,sel[1,c]])
            if sum(r[1:]) and sum(c[1:]): hasboth.append(z)
        add(choices)
        for j in range(4): add([-mem(e,0,8+j),-mem(e,1,7+j)])
    add(hasboth)
    for e,e2 in combinations(options,2):
        x,y=E[e]; xx,yy=E[e2]
        if x==xx or y==yy:
            sh=int(y==yy)
            for i in range(15): add([-mem(e,sh,i),-mem(e2,sh,i)])

    with Solver(name='cadical195',bootstrap_with=clauses) as solver:
        for iteration in range(256):
            solver.conf_budget(budget)
            ok=solver.solve_limited()
            if ok is not True: return ('UNSAT' if ok is False else 'UNKNOWN'),None
            pos={v for v in solver.get_model() if v>0}
            masks=[[sum(1<<j for j,z in enumerate(row) if z in pos) for row in B]
                   for B in blocks]
            cuts=[]
            for B,m in zip(blocks,masks):
                n=len(m)
                for I in range(1,1<<n):
                    J=0
                    for i in bits(I): J|=m[i]
                    if pc(J)<pc(I):
                        cuts.append([B[i][j] for i in bits(I) for j in bits(((1<<n)-1)^J)])
            rows=[f|(v<<8) for f,v in zip(F,masks[0])]
            rows.extend(z|((1<<(8+i)) if i<4 else 0) for i,z in enumerate(trans(masks[1],8)))
            neighborhoods=[0]*(1<<15); score=set(); both=set()
            for I in range(1,1<<15):
                i=(I&-I).bit_length()-1
                J=neighborhoods[I]=neighborhoods[I^(1<<i)]|rows[i]
                if pc(I)>12: continue
                if pc(J)<pc(I)+3:
                    cut=[]
                    for q in bits(I):
                        for c in bits(32767^J):
                            if q<7 and c>=8: cut.append(blocks[0][q][c-8])
                            if q>=7 and c<8: cut.append(blocks[1][c][q-7])
                    cuts.append(cut)
                if pc(J)==pc(I)+3:
                    for e,(x,y) in enumerate(E):
                        if (I>>x)&1 and not (neighborhoods[I^(1<<x)]>>y)&1:
                            score.add(e)
                            if I>>7 and (32767^J)>>8: both.add(e)
            if cuts:
                for cut in cuts: solver.add_clause(cut)
                continue
            assert set(options)<=score and both
            return 'SAT',(tuple(rows),sorted(score),sorted(both))
    return 'UNKNOWN',None

families=[(f,Family(f)) for f in forests]
for size in (12,11,10):
    stats=Counter(); found=False
    for f,fam in families:
        cc=Counter()
        for mark in range(7):
            if min(a[mark] for a,_ in fam.aut)<mark: continue
            perms=[p for a,p in fam.aut if a[mark]==mark]
            for miss in combinations(range(12),12-size):
                if any(tuple(sorted(p[e] for e in miss))<miss for p in perms): continue
                if time.monotonic()-start>260:
                    print('TIME BOUND',size,f,mark,miss,'completed types:',stats,'this type:',cc,flush=True)
                    raise SystemExit
                target=4095^sum(1<<e for e in miss)
                opts=fam.trim(mark,target)
                if opts is None: cc['projection rejects']+=1; continue
                status,result=exact(fam,mark,opts,3000)
                cc[status]+=1
                if result:
                    print('ATTAINED',size,f,mark,miss,result,flush=True)
                    found=True; break
            if found: break
        stats.update(cc)
        print(size,f,dict(cc),flush=True)
        if found: break
    print('LEVEL',size,dict(stats),'seconds',round(time.monotonic()-start,1),flush=True)
    if found: break
```
