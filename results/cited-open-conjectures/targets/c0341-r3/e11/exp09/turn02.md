```python
from pathlib import Path
import time, json
work = Path("/home/runner/work/_temp/w/ico24_p2m6n6_7")
assert (work/"screen.json").is_file()
module = r'''
import math, json
from fractions import Fraction
import numpy as np
import networkx as nx
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

def integers(x):
    for cap in (100,10000,1000000,10000000):
        fs = [Fraction(float(t)).limit_denominator(cap) for t in x]
        d = math.lcm(*(f.denominator for f in fs))
        if d <= 10**11:
            yield d, np.array([f.numerator*(d//f.denominator) for f in fs], dtype=np.int64)

def solve(edges,p):
    edges=[tuple(e) for e in edges]
    p=np.asarray(p,dtype=np.int64)
    q=4-p
    H=nx.Graph(edges)
    width,tree=nx.approximation.treewidth_min_fill_in(H)
    root=min(tree,key=lambda b:(len(b),sorted(b)))
    bags=[root]
    parents=[-1]
    for b,c in nx.bfs_edges(tree,root):
        parents.append(bags.index(b))
        bags.append(c)
    units=[e for e,l in zip(edges,p) if l==4]
    masks=[]
    for b in bags:
        ar=np.array([0],dtype=np.int64)
        for v in sorted(b):
            ar=np.r_[ar,ar|(1<<v)]
        for u,v in units:
            if u in b and v in b:
                ar=ar[((ar>>u)&(ar>>v)&1)==0]
        masks.append(ar)
    off=np.cumsum([0]+[len(m) for m in masks])
    ai=int(off[-1])
    ids=[np.arange(off[i],off[i+1]) for i in range(len(bags))]
    def owner(vs):
        return min((i for i,b in enumerate(bags) if all(v in b for v in vs)),
                   key=lambda i:len(masks[i]))
    vo=[owner((v,)) for v in range(24)]
    eo=[owner(e) for e in edges]
    er=[]; ec=[]; ev=[]; rhs=[]
    ur=[]; uc=[]; uv=[]; ub=[]
    def put(r,c,v,row,ind,coef):
        ind=np.atleast_1d(ind)
        r.extend(np.broadcast_to(row,ind.shape))
        c.extend(ind)
        v.extend(np.broadcast_to(coef,ind.shape))
    for v,b in enumerate(vo):
        put(er,ec,ev,len(rhs),ids[b][(masks[b]>>v)&1!=0],1)
        rhs.append(1)
    put(er,ec,ev,len(rhs),ids[0],1)
    put(er,ec,ev,len(rhs),ai,-1)
    rhs.append(0)
    seps=[None]
    for i,b in enumerate(parents[1:],1):
        sep=sum(1<<v for v in bags[i]&bags[b])
        ka=masks[i]&sep; kb=masks[b]&sep
        keys=np.unique(ka)
        assert np.array_equal(keys,np.unique(kb))
        ka=np.searchsorted(keys,ka); kb=np.searchsorted(keys,kb)
        seps.append((ka,kb,len(keys)))
        put(er,ec,ev,len(rhs)+ka,ids[i],1)
        put(er,ec,ev,len(rhs)+kb,ids[b],-1)
        rhs.extend([0]*len(keys))
    even=[]; odd=[]
    for j,((u,v),b) in enumerate(zip(edges,eo)):
        joint=ids[b][((masks[b]>>u)&(masks[b]>>v)&1)!=0]
        even.append(len(ub))
        put(ur,uc,uv,len(ub),ai,-p[j])
        put(ur,uc,uv,len(ub),joint,-1)
        ub.append(-2*p[j]-1)
        if q[j]:
            odd.append(len(ub))
            put(ur,uc,uv,len(ub),ai,-q[j])
            put(ur,uc,uv,len(ub),joint,1)
            ub.append(-2*q[j])
        else:
            odd.append(-1)
    def sparse(r,c,v,n):
        return coo_matrix((np.array(v,dtype=np.int64),(r,c)),shape=(n,ai+1)).tocsr()
    eq=sparse(er,ec,ev,len(rhs)); iq=sparse(ur,uc,uv,len(ub))
    rhs=np.array(rhs); ub=np.array(ub)
    obj=np.zeros(ai+1); obj[ai]=1
    sol=linprog(obj,A_ub=iq,b_ub=ub,A_eq=eq,b_eq=rhs,method="highs-ds",
                options={"primal_feasibility_tolerance":1e-9,"dual_feasibility_tolerance":1e-9})
    if not sol.success:
        raise RuntimeError(sol.message)
    cert={"width":width,"variables":ai+1,"approx":sol.fun}
    # Translate the compact LP dual into vertex weights on the actual paths.
    y=-sol.ineqlin.marginals[even]
    w=np.array([-sol.ineqlin.marginals[j] if j>=0 else 0 for j in odd])
    t=sol.eqlin.marginals[:24].copy()
    for (u,v),a in zip(edges,y):
        t[u]+=a; t[v]+=a
    for d,weights in integers(np.r_[t,y,w]):
        if min(weights)<0 or not np.any(weights):
            continue
        weights//=math.gcd(*weights.tolist())
        t,y,w=np.split(weights,[24,84])
        z=t.copy()
        for (u,v),a in zip(edges,y):
            z[u]-=a; z[v]-=a
        score=[np.zeros(len(m),dtype=np.int64) for m in masks]
        for v,b in enumerate(vo):
            score[b]+=z[v]*((masks[b]>>v)&1)
        for j,((u,v),b) in enumerate(zip(edges,eo)):
            score[b]+=(y[j]-w[j])*((masks[b]>>u)&(masks[b]>>v)&1)
        # Exact max-sum pricing: both sheets are free, subject only to unit edges.
        for i in reversed(range(1,len(bags))):
            ka,kb,n=seps[i]
            best=np.full(n,-2**62,dtype=np.int64)
            np.maximum.at(best,ka,score[i])
            score[parents[i]]+=best[kb]
        A=int(max(score[0])+p@y+q@w)
        W=int(t.sum()+(2*p-1)@y+(2*q)@w)
        cert.update(W=W,A=A,t=t.tolist(),even=y.tolist(),odd=w.tolist())
        if abs(W/A-sol.fun)<1e-8:
            break
    for den,xx in integers(sol.x):
        if min(xx)<0 or np.any(eq@xx!=den*rhs) or np.any(iq@xx>den*ub):
            continue
        total=int(xx[ai])
        # Decompose the integer bag marginals into actual 24-bit color masks.
        tables=[xx[ix].copy() for ix in ids]
        law={}
        while np.any(tables[0]):
            choice=[int(np.flatnonzero(tables[0])[0])]
            for i in range(1,len(bags)):
                ka,kb,n=seps[i]
                wanted=kb[choice[parents[i]]]
                choice.append(int(np.flatnonzero((ka==wanted)&(tables[i]>0))[0]))
            amt=int(min(t[c] for t,c in zip(tables,choice)))
            mask=0
            for m,t,c in zip(masks,tables,choice):
                mask|=int(m[c]); t[c]-=amt
            law[mask]=law.get(mask,0)+amt
        assert all(not np.any(t) for t in tables)
        assert sum(law.values())==total
        assert all(sum(a for m,a in law.items() if m>>v&1)==den for v in range(24))
        for (u,v),l in zip(edges,p.tolist()):
            r=sum(a for m,a in law.items() if (m>>u)&(m>>v)&1)
            assert den-r<=l*(total-2*den) and r<=(4-l)*(total-2*den)
        cert.update(upper=[total,den],law=law)
        break
    return cert
'''
(work/"price.py").write_text(module)
import sys
sys.path.insert(0,str(work))
from price import solve
from fractions import Fraction
data=json.loads((work/"screen.json").read_text())
start=time.monotonic()
for s,i in data["survivors"]:
    if time.monotonic()-start>210:
        break
    fn=work/f"price_{s}_{i}.json"
    c=solve(data["cores"][s],data["A"]+data["Bs"][i])
    fn.write_text(json.dumps(c))
    lo=Fraction(c["W"],c["A"]) if "W" in c else None
    hi=Fraction(*c["upper"]) if "upper" in c else None
    print(s,i,"lower",lo,"upper",hi,"width",c["width"],"variables",c["variables"],
          "masks",len(c.get("law",{})),"seconds",round(time.monotonic()-start,1),flush=True)
```
