```python
from pathlib import Path
src = r'''
import inspect, itertools as it, time
from collections import Counter
import numpy as np
from pysat.formula import CNF
from pysat.solvers import Solver
import ktt_anchor_rank7_dim_v1 as h

prefix=Path("ktt_r7_anchor_static_v2.cnf")
ledger=Path("ktt_r7_anchor_cuts_v2.txt")
def prepare():
    # Keep exactly the previous strict-Horn, gap and balance clauses.
    base=inspect.getsource(h.setup).split("    cheap=np.array")[0]
    base=base.replace('sol=Solver(name="g4")','sol=CNF()').replace('sol.add_clause','sol.append')
    env=dict(vars(h),CNF=CNF)
    exec(base+"\n    return pool,sol,T,G\n",env)
    pool,cnf,T,G=env["setup"](6)
    D=h.D.astype(np.int8); k=h.k; m=h.m
    cheap=np.array(list(h.moves([1]*m,1)),dtype=np.int8)
    binary=np.array(list(it.product((0,1),repeat=k))[1:],dtype=np.int8)
    V=np.unique(np.vstack((cheap,binary,-binary)),axis=0)
    neg=V[np.arange(len(V)),np.argmax(V!=0,axis=1)]<0
    q=np.maximum(0,-V@D.T)
    pos=q[~neg]
    raw=np.vstack((q[neg],pos,2*pos,3*pos))
    assert raw.max()<=6
    # Distinct positive vectors with the same requirement count separately.
    uq,inv=np.unique(raw,axis=0,return_inverse=True)
    inv=inv.ravel(); nn=int(neg.sum())
    nc=np.bincount(inv[:nn],minlength=len(uq))
    pc=np.bincount(inv[nn:],minlength=len(uq))
    order=np.argsort(uq.sum(axis=1),kind="stable")
    uq,pc,nc=uq[order],pc[order],nc[order]
    print("static move vectors, distinct orthants:",len(raw),len(uq),flush=True)
    # A packed lookup intersects five rhombus threshold tests at a time.
    allpat=(1<<len(uq))-1
    groups=[];tables=[]
    for i in range(0,m,5):
        e=min(i+5,m)
        word=uq[:,i:e].astype(np.int32)@(8**np.arange(e-i,dtype=np.int32))
        vals,ind=np.unique(word,return_inverse=True)
        allowed=[[h.bits(uq[:,j]<=s) for s in range(7)] for j in range(i,e)]
        table=[]
        for a in vals:
            b=allpat
            for j,row in enumerate(allowed): b&=row[(int(a)>>(3*j))&7]
            table.append(b)
        tables.append(table);groups.append(ind)
    signatures=np.stack(groups,axis=1).tolist()
    forbidden=ones=twos=0
    leaves=[];cnt=Counter()
    def add(*c):cnf.append([int(a) for a in c])
    for j,(r,signature) in enumerate(zip(uq,signatures)):
        b=allpat
        for tab,s in zip(tables,signature):b&=tab[s]
        if b&forbidden:continue
        weight=int(pc[j])
        if nc[j] or weight+(b&ones).bit_count()+2*(b&twos).bit_count()>=3:
            add(*(-T[i][r[i]] for i in np.flatnonzero(r)))
            forbidden|=1<<j
            cnt["lex orthants" if nc[j] else "three-move orthants"]+=1
        else:
            assert weight in (1,2)
            g=pool.id()
            add(g,*(-T[i][r[i]] for i in np.flatnonzero(r)))
            leaves.append((g,g if weight==2 else 0))
            if weight==1:ones|=1<<j
            else:twos|=1<<j
            cnt["guard weight "+str(weight)]+=1
    # Balanced, forward-only totalizer, with a hard upper bound of two.
    while len(leaves)>1:
        nxt=[]
        for i in range(0,len(leaves)-1,2):
            (a,b),(c,d)=leaves[i:i+2]
            s,t=pool.id(),pool.id()
            add(-a,s);add(-c,s);add(-a,-c,t)
            if b:add(-b,t);add(-b,-c)
            if d:add(-d,t);add(-d,-a)
            nxt.append((s,t))
        if len(leaves)%2:nxt.append(leaves[-1])
        leaves=nxt
    print("minimal static constraints",dict(cnt),"CNF clauses",len(cnf.clauses),flush=True)
    # Thresholds are the first variables of the original setup.
    assert T==[[0]+list(range(6*i+1,6*i+7)) for i in range(m)]
    cnf.to_file(str(prefix))

def permutations():
    out=[]
    for p in it.permutations(range(3)):
        def tr(xy):
            b=(*xy,h.n-sum(xy))
            return b[p[0]],b[p[1]]
        inds=[h.I.index(tr(x)) for x in h.I]
        rows=[h.edges.index(tuple(sorted((tr(a),tr(b))))) for a,b in h.edges]
        assert np.array_equal(h.D[np.ix_(rows,inds)],h.D)
        out.append((np.argsort(inds),np.argsort(rows)))
    return out

def run(seconds=265):
    start=time.monotonic()
    if not prefix.exists():prepare()
    cnf=CNF(from_file=str(prefix));sol=Solver(name="cadical195",bootstrap_with=cnf.clauses)
    del cnf
    seen=set()
    if ledger.exists():
        for line in ledger.read_text().splitlines():
            if not line:continue
            c=tuple(map(int,line.split()))
            if c not in seen:seen.add(c);sol.add_clause(list(c))
    print("loaded dynamic clauses",len(seen),"setup seconds",int(time.monotonic()-start),flush=True)
    sym=permutations();stats=Counter()
    with ledger.open("a",buffering=1) as log:
        def add(c):
            c=tuple(sorted(map(int,c)))
            if c not in seen:
                sol.add_clause(list(c));seen.add(c)
                log.write(" ".join(map(str,c))+"\n")
        while time.monotonic()-start<seconds:
            sol.conf_budget(14000);ret=sol.solve_limited()
            if ret is False:
                print("EXACT UNSAT, rank 7 strict Horn dimension >=3",dict(stats),
                      "total recorded cuts",len(seen),flush=True);return
            if ret is None:
                stats["conflict continuations"]+=1;continue
            model=sol.get_model()
            r=np.sum(np.array(model[:6*h.m]).reshape(h.m,6)>0,axis=1)
            assert all(abs(model[i])==i+1 for i in range(6*h.m))
            found=[]
            for B in (1,2,3,4):
                found=list(it.islice(h.moves(r.tolist(),B),5))
                if len(found)>=3 or any(h.lexneg(v) for v in found):break
            if len(found)<3 and not any(h.lexneg(v) for v in found):
                cut=h.dimcut(np.flatnonzero(r==0))
                if cut is not None:
                    for pi,ri in sym:
                        z=np.zeros(h.m,dtype=bool);z[cut]=True
                        add(6*i+1 for i in np.flatnonzero(z[ri]))
                    stats["dimension models"]+=1
                    continue
                print("unresolved clipped box",r.tolist(),"bounded moves",found,dict(stats),flush=True);return
            u=np.array(found,dtype=np.int64)
            q=np.maximum(0,-u@h.D.T)
            assert np.all(q<=r) and len(set(found))==len(found)
            for pi,ri in sym:
                costs=q[:,ri]; vs=u[:,pi]
                neg=[h.lexneg(v) for v in vs]
                for i in np.flatnonzero(neg):
                    w=costs[i];add(-(6*j+w[j]) for j in np.flatnonzero(w))
                for js in it.combinations(np.flatnonzero(np.logical_not(neg)),3):
                    w=costs[list(js)].max(axis=0)
                    add(-(6*j+w[j]) for j in np.flatnonzero(w))
            stats["move models"]+=1
            if stats["move models"]%500==0:
                print("models",dict(stats),"persistent cuts",len(seen),flush=True)
    print("time budget only",dict(stats),"persistent cuts",len(seen),flush=True)
if __name__=="__main__":run()
'''
p=Path("ktt_anchor_rank7_dim_v2.py")
if p.exists(): assert p.read_text()==src
else:
    with p.open("x") as f:f.write(src)
exec(compile(src,str(p),"exec"))
```
