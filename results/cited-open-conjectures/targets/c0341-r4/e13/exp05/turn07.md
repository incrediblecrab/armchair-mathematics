```python
import itertools as it
import time
from collections import Counter, defaultdict, deque
from fractions import Fraction
from functools import lru_cache
from math import gcd, lcm

import networkx as nx
import numpy as np
from pysat.solvers import Solver
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

start = time.monotonic()
deadline = start + 278

def edge(a,b):
    return min(a,b), max(a,b)

def parent():
    H=nx.cycle_graph(4); fs=[]
    for i in range(2):
        a,b,y,c,d,z=range(len(H),len(H)+6)
        H.add_nodes_from((a,b,y,c,d,z)); P={}
        for u,v,h in [(2+i,a,1),(2+i,b,1),(y,a,1),(y,b,1),(a,b,11),
                      (y,c,1),(y,d,1),(z,c,1),(z,d,1),(c,d,11),(z,i,7)]:
            p=[u,*range(len(H),len(H)+h-1),v]
            nx.add_path(H,p); P[u,v]=p; P[v,u]=p[::-1]
        for t in [(2+i,a,b),(y,b,a),(y,c,d),(z,d,c)]:
            fs.append(sum((P[u,v][:-1] for u,v in zip(t,t[1:]+t[:1])),[]))
        for h,j,mid in [(c,a,(i+1)%4),(d,b,(i-1)%4)]:
            t=[i,z,h,y,j,2+i]
            fs.append(sum((P[u,v][:-1] for u,v in zip(t,t[1:])),[])+[2+i,mid])
    mp={v:fs[0][(7+t)%13] for t,v in enumerate(fs[3])}
    for v in H:
        if v not in mp: mp[v]=len(H)+len(mp)-13
    return (nx.compose(H,nx.relabel_nodes(H,mp)),
            fs[1:]+[[mp[v] for v in f] for j,f in enumerate(fs) if j!=3])

def flip(P,faces,rem,add):
    a,b=rem
    i,j=[i for i,f in enumerate(faces) if rem in
         {edge(u,v) for u,v in zip(f,f[1:]+f[:1])}]
    def arc(f,s,t):
        k=f.index(s); sign=1 if f[(k+1)%13]!=t else -1
        p=[f[(k+sign*x)%13] for x in range(13)]
        assert p[-1]==t
        return p[:-1]
    rim=arc(faces[i],a,b)+arc(faces[j],b,a)
    for k in range(1,12):
        if edge(rim[k],rim[k+12])!=add: continue
        r=rim[k:]+rim[:k]; f1=r[:13];f2=r[12:]+r[:1]
        if len(set(f1))!=13 or len(set(f2))!=13: continue
        G=P.copy(); G.remove_edge(*rem)
        assert not G.has_edge(*add)
        G.add_edge(*add)
        return G,[f1 if h==i else f2 if h==j else f for h,f in enumerate(faces)]
    raise AssertionError((rem,add))

def chains(G):
    ps=[]; used=set()
    for u in sorted(G):
        if G.degree(u)==2: continue
        for v in sorted(G[u]):
            if edge(u,v) in used: continue
            p=[u,v]
            while G.degree(p[-1])==2:
                p.append(next(x for x in G[p[-1]] if x!=p[-2]))
            used.update(edge(a,b) for a,b in zip(p,p[1:]))
            ps.append(min(p,p[::-1]))
    assert len(used)==G.number_of_edges()
    return sorted(ps)

def oddg(G):
    D=nx.Graph()
    for u in G:
        D.add_nodes_from(((u,0),(u,1)))
    for a,b in G.edges():
        D.add_edges_from([((a,0),(b,1)),((b,0),(a,1))])
    inf=2*len(G)+1
    best=min(nx.single_source_shortest_path_length(D,(v,0)).get((v,1),inf) for v in G)
    return None if best==inf else best

def patterns(G,faces,ps):
    inc=defaultdict(list)
    for i,f in enumerate(faces):
        for a,b in zip(f,f[1:]+f[:1]): inc[edge(a,b)].append(i)
    dual=[]; adj=defaultdict(list); by=defaultdict(list); faceadj=defaultdict(list)
    def row(vs,es,t):
        f=sum(1<<v for v in vs); m=sum(1<<e for e in es)
        for v in vs: by[v].append((f,m,t))
    for j,p in enumerate(ps):
        pair=sorted(inc[edge(*p[:2])])
        assert len(set(pair))==2 and all(sorted(inc[edge(a,b)])==pair for a,b in zip(p,p[1:]))
        dual.append(pair)
        a,b=pair; row(pair,[j],0); faceadj[a].append((b,j)); faceadj[b].append((a,j))
        a,b,l=p[0],p[-1],len(p)-1
        adj[a].append((b,l,j)); adj[b].append((a,l,j))
    for v,ne in faceadj.items():
        for (a,e),(b,f) in it.combinations(ne,2):
            if a!=b: row((a,v,b),(e,f),1)
    short=set()
    def dfs(s,u,seen,n,mask):
        for v,l,i in adj[u]:
            d=n+l; bit=1<<i
            if d>13 or mask&bit: continue
            if v==s:
                if d%2:
                    assert d==13
                    short.add(mask|bit)
            elif v>s and v not in seen and d<13:
                seen.add(v); dfs(s,v,seen,d,mask|bit); seen.remove(v)
    for u in adj: dfs(u,u,{u},0,0)
    fm={sum(1<<j for j,ab in enumerate(dual) if i in ab) for i in range(22)}
    assert len(fm)==22 and fm<=short
    sep=short-fm
    @lru_cache(None)
    def suffix(rem,k):
        if not rem: return (0,) if k==0 else ()
        if rem.bit_count()<3*k: return ()
        v=(rem & -rem).bit_length()-1
        return tuple(m|s for f,m,t in by[v] if t<=k and rem&f==f
                     for s in suffix(rem^f,k-t))
    allh=suffix((1<<22)-1,2)
    good=[m for m in allh if all(m&c for c in sep)]
    assert len(set(good))==len(good)
    def residual(f):
        col={}
        for s in adj:
            if s in col: continue
            col[s]=0; q=[s]
            while q:
                u=q.pop()
                for v,l,i in adj[u]:
                    if f>>i&1: continue
                    want=col[u]^(l&1)
                    if v not in col: col[v]=want; q.append(v)
                    elif col[v]!=want: return True
        return False
    ans=[m for m in good if residual(m)]
    suffix.cache_clear()
    return len(short),len(allh),len(good),ans

def get_nonmaps(ps,hits):
    vs=sorted({v for p in ps for v in (p[0],p[-1])})
    ids={v:j*13+1 for j,v in enumerate(vs)}; first=13*len(vs)+1
    small=[]; large=[]
    for p in ps:
        l=len(p)-1
        small.append(sorted({(2*j-l)%13 for j in range(l+1)}))
        large.append(sorted({(2*j-l-2)%13 for j in range(l+3)}))
    remain=np.asarray(hits,dtype=np.uint64)
    fail=[]; wins=0
    with Solver(name='g3') as S:
        for v in vs:
            block=list(range(ids[v],ids[v]+13)); S.add_clause(block)
            for x,y in it.combinations(block,2): S.add_clause([-x,-y])
        root=max(vs,key=lambda v:sum(v==p[0] or v==p[-1] for p in ps))
        S.add_clause([ids[root]])
        ref=next(v for v in vs if v!=root)
        S.add_clause([ids[ref]+i for i in range(7)])
        for i,p in enumerate(ps):
            for u,v in [(p[0],p[-1]),(p[-1],p[0])]:
                for a in range(13):
                    if len(small[i])<13:
                        S.add_clause([-(ids[u]+a),first+i]+[ids[v]+(a+d)%13 for d in small[i]])
                    if len(large[i])<13:
                        S.add_clause([-(ids[u]+a)]+[ids[v]+(a+d)%13 for d in large[i]])
        while len(remain) and time.monotonic()<deadline:
            f=int(remain[0])
            ass=[-(first+i) for i in range(len(ps)) if not (f>>i&1)]
            if not S.solve(assumptions=ass):
                fail.append(f); remain=remain[1:]; continue
            model=set(S.get_model())
            label={v:next(i for i in range(13) if ids[v]+i in model) for v in vs}
            need=0
            for i,p in enumerate(ps):
                d=(label[p[-1]]-label[p[0]])%13
                if d not in small[i]: need|=1<<i
                assert d in (large[i] if f>>i&1 else small[i])
            assert f&need==need
            nm=np.uint64(need); keep=(remain&nm)!=nm
            wins+=len(remain)-int(keep.sum()); remain=remain[keep]
    return wins,fail,len(remain)

def bags(G):
    g=G.copy(); out=[]
    while g:
        v=min(g,key=lambda x:(g.degree(x),x))
        s=sorted(g[v]); out.append([v]+s)
        g.add_edges_from(it.combinations(s,2)); g.remove_node(v)
    return out

class Price:
    def __init__(self,G):
        B=bags(G); ix={b[0]:i for i,b in enumerate(B)}
        self.ops=[]; inc=defaultdict(list)
        for i,b in enumerate(B):
            pos={v:j for j,v in enumerate(b)}
            f=sum(1<<j for j,v in enumerate(b) if G.has_edge(b[0],v))
            n=1<<len(b); msg=[]
            for h,s in inc[i]:
                proj=[pos[v] for v in s]
                mp=[sum(((z>>k)&1)<<j for j,k in enumerate(proj)) for z in range(n)]
                msg.append((h,mp))
            self.ops.append((b[0],n,f,msg))
            if len(b)>1: inc[min(ix[v] for v in b[1:])].append((i,b[1:]))
            else: assert i==len(B)-1
    def __call__(self,w):
        t=[]
        for v,n,f,msg in self.ops:
            val=[0]*n
            for h,mp in msg: val=[a+t[h][j] for a,j in zip(val,mp)]
            t.append([a if (2*m)&f else max(a,w[v]+val[2*m+1]) for m,a in enumerate(val[::2])])
        return t[-1][0]

def exact_fractional(G):
    B=bags(G); order={b[0]:i for i,b in enumerate(B)}
    st=[]; base=[]; N=0; rows=[]; rhs=[]; demand=[]
    for b in B:
        forb=[(1<<i)|(1<<j) for i in range(len(b)) for j in range(i) if G.has_edge(b[i],b[j])]
        s=[z for z in range(1<<len(b)) if not any(z&f==f for f in forb)]
        base.append(N); st.append(s); N+=len(s)
    def add(expr,t): rows.append(expr); rhs.append(t)
    for i,b in enumerate(B):
        demand.append(len(rows))
        add([(base[i]+j,1) for j,z in enumerate(st[i]) if z&1]+[(N,-1)],0)
        if len(b)==1:
            add([(base[i]+j,1) for j in range(len(st[i]))],1); continue
        p=min(order[u] for u in b[1:]); pr=[B[p].index(u) for u in b[1:]]
        groups=defaultdict(list)
        for j,z in enumerate(st[i]): groups[z>>1].append((base[i]+j,1))
        for j,z in enumerate(st[p]):
            a=sum(((z>>k)&1)<<r for r,k in enumerate(pr))
            groups[a].append((base[p]+j,-1))
        for group in groups.values(): add(group,0)
    rr=[];cc=[];dd=[]
    for i,row in enumerate(rows):
        for j,d in row: rr.append(i);cc.append(j);dd.append(d)
    M=coo_matrix((dd,(rr,cc)),shape=(len(rows),N+1)).tocsr()
    obj=np.zeros(N+1);obj[-1]=-1
    res=linprog(obj,A_eq=M,b_eq=rhs,method="highs-ds",
                options={"primal_feasibility_tolerance":1e-9,"dual_feasibility_tolerance":1e-9})
    assert res.success
    # Reconstruct the common palette denominator and check every local count.
    den=None
    for lim in (500,10000,1000000):
        xs=[Fraction(float(x)).limit_denominator(lim) for x in res.x]
        den=lcm(*(x.denominator for x in xs))
        nums=[x.numerator*(den//x.denominator) for x in xs]
        if min(nums)>=0 and all(sum(d*nums[j] for j,d in row)==t*den for row,t in zip(rows,rhs)): break
    else: raise ArithmeticError("primal rational reconstruction")
    r=Fraction(den,nums[-1])
    # Agreement on bag intersections lets us literally glue the color lists.
    if den<=6000:
        color_states=[None]*len(B); masks={}
        for i in reversed(range(len(B))):
            b=B[i]; groups=defaultdict(deque)
            for j,z in enumerate(st[i]): groups[z>>1].extend([z]*nums[base[i]+j])
            if len(b)==1: colors=list(groups[0])
            else:
                p=min(order[u] for u in b[1:]); pr=[B[p].index(u) for u in b[1:]]
                colors=[groups[sum(((z>>k)&1)<<j for j,k in enumerate(pr))].popleft()
                        for z in color_states[p]]
            assert len(colors)==den
            color_states[i]=colors
            masks[b[0]]=sum(1<<j for j,z in enumerate(colors) if z&1)
        assert all(m.bit_count()==nums[-1] for m in masks.values())
        assert all(not(masks[a]&masks[b]) for a,b in G.edges())
    for lim in (500,10000,1000000):
        ds=[Fraction(abs(float(res.eqlin.marginals[j]))).limit_denominator(lim) for j in demand]
        d=lcm(*(x.denominator for x in ds)); w=[0]*len(G)
        for b,x in zip(B,ds): w[b[0]]=x.numerator*(d//x.denominator)
        g=gcd(*w); w=[x//g for x in w]; A=Price(G)(w)
        if Fraction(sum(w),A)==r: return r,w,A,den
    raise ArithmeticError("dual price mismatch")

P,faces=parent()
jobs=[((2,5),(12,30)),((2,3),(31,63)),((37,38),(46,65)),((0,3),(34,38)),
      ((95,96),(111,122)),((2,5),(16,34)),((14,74),(10,68)),((38,39),(3,53)),
      ((0,1),(34,66)),((3,36),(45,66)),((70,72),(82,85)),((68,71),(87,96)),
      ((1,2),(6,66)),((93,94),(71,108)),((6,8),(2,28)),((71,92),(99,117))]
total=Counter(); hist=Counter(); prices=Counter(); best=Fraction(0)
for rem,add in jobs:
    if time.monotonic()+2>deadline: break
    G,ff=flip(P,faces,rem,add); ps=chains(G)
    assert nx.check_planarity(G)[0] and oddg(G)==13
    pr=Price(G); assert pr([1]*123)==56
    nc,nf,ng,hits=patterns(G,ff,ps)
    mapped,failed,pending=get_nonmaps(ps,hits)
    assert mapped+len(failed)+pending==len(hits)
    print("CLASSIFY",rem,add,"13cycles,dual_patterns,full_hits,nonbip_residual,map,nonmap,unclassified",
          nc,nf,ng,len(hits),mapped,len(failed),pending,flush=True)
    total.update(map=mapped,nonmap=len(failed),seeds=1)
    hh=Counter()
    for f in failed:
        if time.monotonic()>deadline: break
        F=tuple(sorted(edge(*p[:2]) for i,p in enumerate(ps) if f>>i&1))
        assert len(F)==12
        L=G.copy()
        for u,v in F:
            a=len(L); L.remove_edge(u,v); nx.add_path(L,[u,a,a+1,v])
        assert len(L)==147 and L.number_of_edges()==167
        if not hh:
            R=G.copy(); R.remove_edges_from(F)
            assert oddg(L)==15 and oddg(R)>13 and nx.check_planarity(L)[0]
        r,w,A,den=exact_fractional(L)
        old=w[:123]; Ao=pr(old); W=sum(old); C=sum(min(old[a],old[b]) for a,b in F)
        margin=6*W-13*Ao-C
        assert Fraction(W+2*C,Ao+C)<=r
        hh[str(r)]+=1; hist[str(r)]+=1; prices[margin]+=1
        if r>best or r>Fraction(13,6):
            best=r
            print("RECORD",rem,add,"F",F,"ratio",r,"palette",den,
                  "old (W,A,C,margin)",(W,Ao,C,margin),"new (W,A)",(sum(w),A),
                  "old support runs",[(k,next(iter(g))[0]) for k,g in it.groupby(enumerate(old),lambda z:z[1])],
                  flush=True)
            if set(w)<={0,1}:
                I=L.subgraph([i for i,x in enumerate(w) if x]).copy()
                if nx.is_connected(I) and not all(d==2 for _,d in I.degree()):
                    S=sorted(v for v in I if I.degree(v)!=2); rank={v:i for i,v in enumerate(S)}
                    ch=[(rank[p[0]],rank[p[-1]],len(p)-1) for p in chains(I)]
                    print("standalone induced witness: private paths (branch_a,branch_b,length)",
                          ch,"odd girth",oddg(I),flush=True)
            if r>Fraction(13,6):
                print("FULL COUNTEREXAMPLE WEIGHT VECTOR",w,flush=True)
    solved=sum(hh.values())
    total.update(exact=solved,complete=int(solved==len(failed) and not pending))
    print("PRICE",rem,add,"exact nonmap histogram",dict(hh),"unpriced",len(failed)-solved,
          "elapsed",round(time.monotonic()-start,1),flush=True)
print("TOTAL",dict(total),"exact nonmap histogram",dict(hist),"old margins",dict(prices),flush=True)
```
