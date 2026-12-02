```python
from itertools import combinations
from collections import Counter
import networkx as nx
from pysat.solvers import Minisat22
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from time import monotonic
from hashlib import sha256

def bits(m):
    while m:
        t = m & -m
        yield t.bit_length()-1
        m ^= t

def transpose(rows, n):
    return [sum(1 << i for i,r in enumerate(rows) if r >> j & 1) for j in range(n)]

def unions(rows):
    a = [0] * (1 << len(rows))
    for w in range(1,len(a)):
        a[w] = a[w & (w-1)] | rows[(w & -w).bit_length()-1]
    return a

def types():
    out = {}
    for n in range(1,9):
        graphs = nx.nonisomorphic_trees(n) if n > 1 else [nx.empty_graph(1)]
        for G in graphs:
            if n > 1 and n-1 + sum(G.degree(u)==1 for u in G) > 9:
                continue
            c = nx.single_source_shortest_path_length(G,0)
            for s in (0,1):
                def code(u,p,z):
                    return str((c[u]+z)%2) + '(' + ''.join(sorted(code(v,u,z) for v in G[u] if v!=p)) + ')'
                key, rev = (min(code(u,None,z) for u in G) for z in (s,1-s))
                if key in out:
                    continue
                a,b = ([u for u in G if (c[u]+s)%2==i] for i in (0,1))
                out[key] = (rev,len(a),len(b),[sum(1<<j for j,v in enumerate(b) if G.has_edge(u,v)) for u in a])
    return out

tree = types()
keys = sorted(tree)
def shapes(x,y,h):
    def rec(pre,start,p,q,c):
        if not c:
            if p or q: return
            if x==y and pre > tuple(sorted(tree[k][0] for k in pre)): return
            shift=0; H=[]
            for k in pre:
                _,a,b,r=tree[k]
                H.extend(m << shift for m in r)
                shift+=b
            yield pre,H
            return
        if not c<=p+q<=8*c: return
        for i in range(start,len(keys)):
            k=keys[i]; _,a,b,_=tree[k]
            if a<=p and b<=q:
                yield from rec(pre+(k,),i,p-a,q-b,c-1)
    yield from rec((),0,y,x,14-h)

def options(H,labels):
    p=len(H); allp=(1<<p)-1
    un=unions(H)
    out={}
    for w in range(1,allp+1):
        g=un[w].bit_count()
        if not 1<=g<=3: continue
        b=3-g; outside=allp^w
        if outside.bit_count()<b: continue
        if any(4-H[i].bit_count()>w.bit_count()+b-1 for i in bits(w)): continue
        tsize=outside.bit_count()-b
        if tsize and (tsize<g or outside.bit_count()<3): continue
        e=0
        for i in bits(w):
            for j in bits(H[i] & ~un[w^(1<<i)]):
                e |= 1<<labels[i,j]
        if not e: continue
        for B in combinations(bits(outside),b):
            T=outside^sum(1<<v for v in B)
            rect=(w,T) if T else (0,0)
            out[rect]=out.get(rect,0)|e
    return out

def prepare(x,y,h):
    records=[]
    for key,H in shapes(x,y,h):
        J=transpose(H,x)
        E=[(i,j) for i,r in enumerate(H) for j in bits(r)]
        assert len(E)==h
        opts=[options(H,{e:k for k,e in enumerate(E)}),
              options(J,{(j,i):k for k,(i,j) in enumerate(E)})]
        sup=0
        for o in opts:
            for m in o.values(): sup |= m
        records.append((sup.bit_count(),key,H,J,opts))
    return sorted(records,key=lambda r:(-r[0],sum(map(len,r[4])),r[1]))

def solve_record(H,J,opts,h,best,deadline):
    pool=IDPool()
    new=pool.id
    cnf=[]; models=[]
    sm=[[] for _ in range(h)]
    def atmost(L,k):
        if k<0: cnf.append([])
        elif k<len(L): cnf.extend([[-v for v in c] for c in combinations(L,k+1)])
    def atleast(L,k):
        atmost([-v for v in L],len(L)-k)
    for G,opt in zip((H,J),opts):
        p=len(G)
        A=[[new() if i!=j else 0 for j in range(p)] for i in range(p)]
        M=[new() for _ in G]
        atmost(M,3); atleast(M,3)
        for i,r in enumerate(G):
            atleast([v for v in A[i] if v],max(0,4-r.bit_count()))
        for j in range(p):
            col=[A[i][j] for i in range(p) if i!=j]+[M[j]]
            atmost(col,3); atleast(col,3)
        for (w,T),mask in opt.items():
            f=new()
            for i in bits(w):
                for j in bits(T):
                    cnf.append([-f,-A[i][j]])
            for e in bits(mask): sm[e].append(f)
        models.append((G,unions(G),A,M))
    score=[new() for _ in range(h)]
    cnf.extend([[-s]+o for s,o in zip(score,sm)])
    calls=0; cuts=0
    att=None
    with Minisat22(bootstrap_with=cnf) as sl:
        while best<h:
            if monotonic()>deadline: return best,att,calls,cuts,'deadline'
            for cl in CardEnc.atleast(score,bound=best+1,vpool=pool,encoding=EncType.seqcounter).clauses:
                sl.add_clause(cl)
            while True:
                if monotonic()>deadline: return best,att,calls,cuts,'deadline'
                sl.conf_budget(18000)
                sat=sl.solve_limited(); calls+=1
                if sat is None: return best,att,calls,cuts,'budget'
                if not sat: return best,att,calls,cuts,'done'
                pos=set(v for v in sl.get_model() if v>0)
                bad=[]; interiors=[]; matches=[]; witnessed=0
                for (G,ug,A,M),o in zip(models,opts):
                    p=len(G); allp=(1<<p)-1
                    mat=[sum(1<<j for j,v in enumerate(row) if v in pos) for row in A]
                    m=sum(1<<j for j,v in enumerate(M) if v in pos)
                    out,inc=unions(mat),unions(transpose(mat,p))
                    interiors.append(mat); matches.append(m)
                    for w in range(1,allp+1):
                        cap=allp^w
                        b=out[w]&cap
                        if b.bit_count()+ug[w].bit_count()<3:
                            bad.append([A[i][j] for i in bits(w) for j in bits(cap^b)])
                        b=inc[w]&cap
                        if b.bit_count()+(m&w).bit_count()<3:
                            bad.append([A[i][j] for i in bits(cap^b) for j in bits(w)]+[M[j] for j in bits(w&~m)])
                    for (w,T),s in o.items():
                        if not out[w]&T: witnessed|=s
                if bad:
                    for cl in bad: sl.add_clause(cl)
                    cuts+=len(bad)
                    continue
                sc=witnessed.bit_count()
                assert sc>best
                Y,XR=interiors; x=len(XR)
                D=transpose(XR,x)+[(r<<x)|g for r,g in zip(Y,H)]
                for i,j in zip(bits(matches[1]),bits(matches[0])): D[i]|=1<<(x+j)
                best,att=sc,D
                break
    return best,att,calls,cuts,'done'

def audit(D,x):
    n=len(D); alln=(1<<n)-1
    S=[sum(1<<v for v in vs) for k in range(3) for vs in combinations(range(n),k)]
    def reach(rows,u,live):
        seen=todo=1<<u
        while todo:
            b=todo&-todo; todo^=b
            fresh=rows[b.bit_length()-1]&live&~seen
            todo|=fresh; seen|=fresh
        return seen
    def passes(rows):
        rev=transpose(rows,n); ok=0
        for s in S:
            live=alln^s; u=(live&-live).bit_length()-1
            ok+=reach(rows,u,live)==live and reach(rev,u,live)==live
        return ok
    assert passes(D)==106
    R=transpose(D,n)
    assert all((D[i].bit_count()==3,R[i].bit_count()==3)==(i<x,i>=x) for i in range(n))
    witnesses=[]; removable=[]
    for u,r in enumerate(D):
        for v in bits(r):
            d=D.copy(); d[u]^=1<<v
            if passes(d)==106:
                assert u>=x and v<x
                removable.append((u,v))
            elif u>=x and v<x:
                for s in S:
                    if s & ((1<<u)|(1<<v)): continue
                    L=reach(d,u,alln^s)
                    if not L>>v&1:
                        witnesses.append((u,v,L,s)); break
    return witnesses,removable

for x,y,h in [(7,7,10),(7,7,11),(6,8,11)]:
    start=monotonic()
    recs=prepare(x,y,h)
    u=Counter(r[0] for r in recs)
    digest=sha256(repr([(r[1],r[2],r[0]) for r in recs]).encode()).hexdigest()
    print('PROFILE',x,y,h,'shape_count',len(recs),'individual_structural_upper_hist',sorted(u.items()),'digest',digest,flush=True)
    best=-1; att=None; solved=skipped=calls=cuts=0; pending=Counter()
    for up,key,H,J,opts in recs:
        if up<=best: skipped+=1; continue
        if monotonic()-start>83: pending[up]+=1; continue
        b,d,c,k,status=solve_record(H,J,opts,h,best,start+83)
        calls+=c; cuts+=k
        if status=='done': solved+=1
        else: pending[up]+=1
        if d is not None:
            best,att=b,d
            W,rem=audit(att,x)
            assert len(W)==best and len(rem)+len(W)==h
            print('attained',best,'rows',att,'passed',106,'heavy_cut_tuples_(u,v,Lmask,Smask)',W,'removable',len(rem),flush=True)
    print('PROFILE_RESULT',x,y,h,'best',best,'proved_record_bounds',solved,'upper_skips',skipped,
          'unresolved_by_upper',sorted(pending.items()),'sat_calls',calls,'lazy_cuts',cuts,'seconds',round(monotonic()-start,2),flush=True)
```
