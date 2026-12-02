```python
from pathlib import Path
w = Path("/tmp/mader12-axk3y0mx")
assert (w/"shapes.json").is_file()
(w/"search.py").write_text(r'''
import sys, json, gzip, hashlib, time, threading
from collections import defaultdict
from itertools import combinations
from pathlib import Path
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

W = Path(__file__).resolve().parent
CASES = json.loads((W/'shapes.json').read_text())
V = tuple(range(12))
FULL = (1<<12)-1
DELS = [sum(1<<i for i in s) for k in range(3) for s in combinations(V,k)]
assert len(DELS)==79

def vertices(mask):
    while mask:
        b=mask&-mask
        yield b.bit_length()-1
        mask ^= b

def reach(out, alive, start):
    seen=todo=1<<start
    while todo:
        b=todo&-todo
        todo ^= b
        new=out[b.bit_length()-1]&alive&~seen
        todo |= new
        seen |= new
    return seen

def transpose(out):
    return [sum(1<<i for i in V if out[i]>>j&1) for j in V]

def check(out):
    rev=transpose(out)
    bad=set()
    for s in DELS:
        alive=FULL^s
        root=next(vertices(alive))
        for t,adj in enumerate((out,rev)):
            l=reach(adj,alive,root)
            r=alive^l
            if r:
                bad.add((r,l) if t else (l,r))
    return sorted(bad)

def certify(out):
    import networkx as nx
    d=nx.DiGraph()
    d.add_nodes_from(V)
    d.add_edges_from((i,j) for i in V for j in vertices(out[i]))
    passed=[s for s in DELS if nx.is_strongly_connected(d.subgraph(list(vertices(FULL^s))))]
    assert len(passed)==79 and not check(out)
    dp=[(d.in_degree(i),d.out_degree(i)) for i in V]
    assert all(min(p)>=3 and max(p)>3 for p in dp)
    cuts=[]
    for i,j in sorted(d.edges):
        arr=out.copy()
        arr[i]^=1<<j
        for s in DELS:
            if s & ((1<<i)|(1<<j)): continue
            l=reach(arr,FULL^s,i)
            r=FULL^s^l
            if not (r>>j&1): continue
            assert [(u,v) for u in vertices(l) for v in vertices(out[u]&r)]==[(i,j)]
            cuts.append([i,j,l,s,r])
            break
        else: raise AssertionError(('noncritical',i,j))
    return dict(out_masks=out,degree_in_out=dp,passed_deletion_masks=passed,cuts_uvLSR=cuts)

class Instance:
    def __init__(self,num):
        a,b,z,q,rows=CASES[num-1]
        rows=rows+[0]*(a-len(rows))
        X=tuple(range(a)); Y=tuple(range(a,a+b))
        H=Y+tuple(range(a+b,12)); C=X+tuple(range(a+b,12))
        pool=self.pool=IDPool(start_from=2)
        f=self.f=[[1]]
        def cl(*args):
            if 1 in args: return
            f.append(list(dict.fromkeys(l for l in args if l!=-1)))
        self.cl=cl
        def card(lits,lo,hi):
            lo-=lits.count(1); hi-=lits.count(1)
            ls=[l for l in lits if abs(l)!=1]
            if hi<0 or lo>len(ls) or hi<lo:
                cl(); return
            for sign,m in ((1,hi),(-1,len(ls)-lo)):
                if m>=len(ls): continue
                args=[sign*l for l in ls]
                if len(ls)<=11:
                    for part in combinations(args,m+1): cl(*(-p for p in part))
                else: f.extend(CardEnc.atmost(args,bound=m,vpool=pool,encoding=EncType.seqcounter).clauses)
        A=self.A={}
        for i in V:
            for j in V:
                if i==j: A[i,j]=-1
                elif i in X and j in Y: A[i,j]=1 if (rows[i]>>(j-a)&1) else -1
                else: A[i,j]=pool.id()
        E=[(i,j) for i in H for j in C if i!=j]
        hmax=len(H)+len(C)-1
        for i in V:
            card([A[i,j] for j in V],3 if i in X else 4,
                 3 if i in X else 4+hmax-(q+b+4*z))
            card([A[j,i] for j in V],3 if i in Y else 4,
                 3 if i in Y else 4+hmax-(q+a+4*z))
        card([A[e] for e in E],q+b+4*z,hmax)
        for i,k in combinations(H,2):
            for j,m in combinations(C,2):
                cl(-A[i,j],-A[k,j],-A[i,m],-A[k,m])

        # Simultaneous relabelings preserving the fixed interface. Every orbit
        # has a lexicographic maximum satisfying all these inequalities.
        cols=[sum(1<<i for i in X if rows[i]>>j&1) for j in range(b)]
        perms=set()
        for j,k in combinations(Y,2):
            if cols[j-a]==cols[k-a]:
                p=list(V); p[j],p[k]=p[k],p[j]; perms.add(tuple(p))
        for i,k in combinations(X,2):
            p=list(V); p[i],p[k]=p[k],p[i]
            transformed=[sum(1<<p[u] for u in vertices(c)) for c in cols]
            if sorted(cols)!=sorted(transformed): continue
            permuted=defaultdict(list)
            for t,c in enumerate(cols): permuted[c].append(t)
            for t,c in enumerate(transformed):
                p[a+t]=a+permuted[c].pop(0)
            perms.add(tuple(p))
        order=E+[(i,j) for i in V for j in V if A[i,j]>1 and (i,j) not in E]
        for p in sorted(perms):
            assert all((A[i,j]>1 and A[p[i],p[j]]>1) or A[i,j]==A[p[i],p[j]] for i in V for j in V)
            pairs=[(A[i,j],A[p[i],p[j]]) for i,j in order if A[i,j]!=A[p[i],p[j]]]
            pref=1
            for it,(l,r) in enumerate(pairs):
                cl(-pref,l,-r)
                if it+1<len(pairs):
                    nxt=pool.id()
                    cl(-pref,l,nxt); cl(-pref,-r,nxt)
                    pref=nxt

        # Exact necessary connectivity cuts for subsets in the two low classes
        # and for pairs anywhere; separate other cuts on completed SAT models.
        xmask=(1<<a)-1; ymask=((1<<b)-1)<<a
        unique=set()
        for side in range(1,FULL):
            for rev,allowed in ((False,xmask),(True,ymask)):
                if side.bit_count()!=2 and side&~allowed: continue
                for s in DELS[13:]:
                    if s&side: continue
                    other=FULL^side^s
                    if not other: continue
                    ls=tuple(sorted({(A[j,i] if rev else A[i,j]) for i in vertices(side) for j in vertices(other)}-{-1}))
                    if 1 not in ls: unique.add(ls)
        f.extend(list(ls) for ls in sorted(unique))

        left={}; right={}
        for i,j in E:
            e=A[i,j]
            L=left[i,j]=[0]*12; R=right[i,j]=[0]*12; S=[0]*12
            L[i]=R[j]=e
            L[j]=R[i]=S[i]=S[j]=-1
            other=[t for t in V if t not in (i,j)]
            for t in other:
                l,r,s=[pool.id() for _ in range(3)]
                L[t],R[t],S[t]=l,r,s
                cl(-e,l,r,s)
                for x in (l,r,s): cl(-x,e)
                cl(-l,-r); cl(-r,-s); cl(-l,-s)
            for ts in combinations(other,3): cl(*(-S[t] for t in ts))
            for t in other: cl(-e,*(S[x] for x in other if x!=t))
            cl(-e,*(L[t] for t in other)); cl(-e,*(R[t] for t in other))
            for u in V:
                for v in V:
                    if (u,v)!=(i,j) and u!=v: cl(-L[u],-A[u,v],-R[v])
            # N+(L\{i})={i} union S, N-(R\{j})={j} union S.
            for rev,part,end in ((False,L,i),(True,R,j)):
                for t in [end]+other:
                    gates=[]
                    for x in other:
                        edge=A[t,x] if rev else A[x,t]
                        if edge==-1 or x==t: continue
                        if edge==1: gates.append(part[x]); continue
                        g=pool.id()
                        cl(-g,part[x]); cl(-g,edge)
                        gates.append(g)
                    cl(-(e if t==end else S[t]),*gates)
        for e,g in combinations(E,2):
            if e[0]==g[0] or e[1]==g[1]:
                parts=right if e[0]==g[0] else left
                for t in V: cl(-parts[e][t],-parts[g][t])

    def cut(self,l,r):
        return sorted({self.A[i,j] for i in vertices(l) for j in vertices(r)}-{-1})

def solve(num,seconds,engine='g4'):
    t=time.monotonic()
    ins=Instance(num)
    stem=W/('case%02d'%num)
    if stem.with_suffix('.drup.gz').exists(): return 'retained proof'
    with Solver(name=engine,bootstrap_with=ins.f,with_proof=True) as sol:
        timer=threading.Timer(seconds,sol.interrupt)
        timer.daemon=True; timer.start()
        rounds=0
        try:
            while True:
                ret=sol.solve_limited(expect_interrupt=True)
                if ret is None: return ('unknown',rounds,sol.accum_stats()['conflicts'])
                if ret==False:
                    trace=sol.get_proof()
                    if not trace or trace[-1].strip()!='0': trace.append('0')
                    with gzip.open(stem.with_suffix('.cnf.gz'),'wt',compresslevel=2) as fp:
                        fp.write('p cnf %d %d\n'%(ins.pool.top,len(ins.f)))
                        for c in ins.f: fp.write(' '.join(map(str,c))+' 0\n')
                    with gzip.open(stem.with_suffix('.drup.gz'),'wt',compresslevel=2) as fp:
                        fp.writelines(x+'\n' for x in trace)
                    return ('UNSAT-trace',rounds,len(trace),sol.accum_stats()['conflicts'])
                vals=set(l for l in sol.get_model() if l>0)
                out=[sum(1<<j for j in V if ins.A[i,j] in vals) for i in V]
                failures=check(out)
                if not failures:
                    cert=certify(out)
                    stem.with_suffix('.json').write_text(json.dumps(cert))
                    print('COUNTEREXAMPLE',num,cert,flush=True)
                    return 'SAT'
                for l,r in failures:
                    c=ins.cut(l,r)
                    assert 1 not in c
                    sol.add_clause(c); ins.f.append(c)
                rounds+=1
                if time.monotonic()>t+seconds+3: return ('unknown',rounds)
        finally:
            timer.cancel()
''')
import sys, time
sys.path.insert(0,str(w))
import search
start=time.monotonic()
for n in [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]:
    if time.monotonic()-start>265: break
    ans=search.solve(n,5)
    print(n,ans,"elapsed",round(time.monotonic()-start,1),flush=True)
    if ans=='SAT': break
```
