```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter, defaultdict
from functools import lru_cache
import time
import networkx as nx
from pysat.solvers import Solver

start = time.monotonic()
def bits(z):
    while z:
        b = z & -z
        yield b.bit_length()-1
        z -= b

def tr(H,n):
    return tuple(sum(1<<i for i,z in enumerate(H) if z>>j&1) for j in range(n))

def families(h):
    types = {(0,1,()), (1,0,(0,))}
    for n in range(2,9):
        for G in nx.nonisomorphic_trees(n):
            if n + sum(d==1 for _,d in G.degree()) > 10:
                continue
            color = nx.bipartite.color(G)
            for s in (0,1):
                a = [i for i in G if color[i]==s]
                b = [i for i in G if color[i]!=s]
                if max(len(a),len(b)) > 4:
                    continue
                t = min(tuple(sorted(sum(1<<j for j,v in enumerate(p) if v in G[u]) for u in a))
                        for p in permutations(b))
                types.add((len(a),len(b),t))
    ans = []
    for F in combinations_with_replacement(sorted(types),15-h):
        if sum(a for a,b,t in F)!=8 or sum(b for a,b,t in F)!=7:
            continue
        H=[]; off=0
        for a,b,t in F:
            H.extend(z<<off for z in t); off+=b
        planted = sorted((a,b) for a,b,t in F)==[(2,3),(3,2),(3,2)]
        ans.append((planted,tuple(H)))
    return sorted(ans,reverse=True)

def split(d,m):
    return tuple(tuple(sorted((v for i,v in enumerate(d) if (m>>i&1)==s),reverse=True))
                 for s in (1,0))

@lru_cache(None)
def possible(hi,ho,li,lo):
    # First cover all high minima using the low margins as capacities.
    # Afterwards each low vertex can independently fill to its exact margin.
    if li and li[0]>len(ho): return False
    return all(sum(hi[:s])+sum(ho[:t]) <=
               sum(min(t,d) for d in li)+sum(min(s+t,d) for d in lo)
               for s in range(len(hi)+1) for t in range(len(ho)+1))

def half(light,heavy):
    n=len(heavy)
    lows=[5-z.bit_count() for z in light]
    highs=[6-z.bit_count() for z in heavy]
    ls=defaultdict(list)
    for x in range(1<<n):
        ls[split(lows,x)].append(x)
    out={}
    for j in range(1,1<<n):
        hs=split(highs,j); bysize=defaultdict(list)
        for key,masks in ls.items():
            if possible(*hs,*key):
                bysize[len(key[0])].extend(masks)
        out[j]=bysize
    return out

def matching(rows,n):
    p=[-1]*n
    def aug(i,seen):
        for j in bits(rows[i]):
            if j in seen: continue
            seen.add(j)
            if p[j]<0 or aug(p[j],seen):
                p[j]=i
                return True
        return False
    return sum(aug(i,set()) for i in range(len(rows)))

def expansion(M):
    u=[0]*(1<<15)
    for x in range(1,1<<15):
        b=x&-x; u[x]=u[x-b]|M[b.bit_length()-1]
    return min(u[x].bit_count()-x.bit_count() for x in range(1,1<<15) if x.bit_count()<=11)

def solve(H,extra):
    C=tr(H,7)
    L=[1<<i if i<4 else 0 for i in range(7)]
    if extra: L[extra[0]] |= 1<<extra[1]
    T=tr(L,8)
    A=half(L,C); B=half(T,H)
    edges=[(i,j) for i,h in enumerate(H) for j in bits(h)]
    opts={e:defaultdict(set) for e in edges}
    ban=[sum(0 for _ in ())]*128
    for x in range(1,128):
        b=x&-x; ban[x]=ban[x-b]|L[b.bit_length()-1]
    unions=[0]*256; repeats=[0]*256
    for i in range(1,256):
        b=i&-i; h=H[b.bit_length()-1]
        unions[i]=unions[i-b]|h
        repeats[i]=repeats[i-b]|(unions[i-b]&h)
        for j in range(1,128):
            z=unions[i]&j
            if not z or z&(z-1) or z&repeats[i]: continue
            c=z.bit_length()-1; r=(i&C[c]).bit_length()-1
            g=opts[r,c]; n=12-i.bit_count()-j.bit_count()
            for xs,xx in A[j].items():
                yy=B[i].get(n-xs)
                if yy:
                    for x in xx:
                        for y in yy:
                            if not ban[x]&y:
                                g[(j,x) if x else (0,0)].add((i,y) if y else (0,0))
    if not all(opts.values()): return "local",None

    # A and B are both stored low-by-high. One variable per mixed entry.
    a=[[1+7*i+j for j in range(7)] for i in range(7)]
    b=[[50+8*i+j for j in range(8)] for i in range(8)]
    nv=113; clauses=[]
    def fresh():
        nonlocal nv
        nv+=1; return nv
    def bounds(xx,lo,hi):
        for comb in combinations(xx,len(xx)-lo+1): clauses.append(list(comb))
        for comb in combinations(xx,hi+1): clauses.append([-v for v in comb])
    for block,low,high in ((a,L,C),(b,T,H)):
        for row,l in zip(block,low):
            d=5-l.bit_count(); bounds(row,d,d)
        for col,h in zip(zip(*block),high): bounds(col,6-h.bit_count(),len(col))
    true=fresh(); clauses.append([true])
    def marker_cache(block):
        @lru_cache(None)
        def marker(j,x):
            if not x: return true
            v=fresh()
            for p in bits(x):
                for q in bits(j): clauses.append([-v,-block[p][q]])
            return v
        return marker
    ma,mb=marker_cache(a),marker_cache(b)
    for g in opts.values():
        selectors=[]
        for (j,x),bs in g.items():
            v=fresh(); selectors.append(v)
            clauses.append([-v,ma(j,x)])
            clauses.append([-v]+[mb(*p) for p in sorted(bs)])
        clauses.append(selectors)
    with Solver(name='g4',bootstrap_with=clauses) as s:
        s.conf_budget(12000)
        res=s.solve_limited()
        if res is None: return "budget",None
        if not res: return "UNSAT",None
        model=set(s.get_model())
    AA=[sum(1<<j for j,v in enumerate(row) if v in model) for row in a]
    BB=tr([sum(1<<j for j,v in enumerate(row) if v in model) for row in b],8)
    M=[h|(z<<7) for h,z in zip(H,BB)]+[z|(l<<7) for z,l in zip(AA,L)]
    cols=tr(M,15)
    assert all(v.bit_count()>=6 for v in M[:8]+list(cols[:7]))
    assert all(v.bit_count()==5 for v in M[8:]+list(cols[7:]))
    for r,c in edges:
        resid=[v&~M[r] for v in M if not (v>>c&1)]
        assert len(resid)+15-M[r].bit_count()-matching(resid,15)>=10
    ex=expansion(M); diag=(matching(AA,7),matching(BB,8))
    return "SAT",(tuple(M),ex,diag)

F12=families(12); F13=families(13)
tasks=[("planted",[(H,None) for plant,H in F12 if plant]),
       ("4/13",[(H,None) for _,H in F13]),
       ("5/13",[(H,e) for _,H in F13 for e in ((0,1),(0,4),(4,0),(4,4))]),
       ("other 4/12",[(H,None) for plant,H in F12 if not plant])]
for label,jobs in tasks:
    counts=Counter(); hits=set(); gap=Counter(); missed=[]; done=0
    for ix,(H,e) in enumerate(jobs):
        if time.monotonic()-start>265: break
        status,obj=solve(H,e)
        counts[status]+=1; done+=1
        if status=="budget": missed.append((H,e))
        if obj:
            M,ex,diag=obj; hits.add(H); gap[ex]+=1
            if len(hits)==1 or (ex>=4 and diag==(7,8)):
                print("raw joint rectangle witness",label,H,e,M,"expansion",ex,"mixed matchings",diag,flush=True)
        if ix%40==39: print("progress",label,ix+1,dict(counts),flush=True)
    print(label,"done/total",done,len(jobs),"counts",dict(counts),"raw joint forest hits",len(hits),
          "expansion histogram",dict(gap),"budget cases",missed[:8],"seconds",round(time.monotonic()-start,1),flush=True)
```
