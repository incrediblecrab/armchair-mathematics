```python
import itertools as it
import time, json, hashlib
from collections import defaultdict, Counter
from functools import lru_cache

import networkx as nx
import numpy as np
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

start = time.monotonic()
V = range(15)
P, Q, FULL = 127, 32640, 32767
B = np.arange(32768, dtype=np.int32)
pc = np.array([i.bit_count() for i in range(32768)], dtype=np.int32)
dels = [sum(1 << v for v in s) for k in range(3) for s in it.combinations(V, k)]
assert len(dels) == 121

def rooted(g, c, u, par=None):
    return c[u] + "(" + "".join(sorted(rooted(g,c,v,u) for v in g[u] if v != par)) + ")"

def forests():
    trees = defaultdict(list)
    for n in range(1,15):
        seen = set()
        for g in ([nx.empty_graph(1)] if n == 1 else nx.nonisomorphic_trees(n)):
            dist = nx.single_source_shortest_path_length(g,next(iter(g)))
            centers = nx.center(g)
            for flip in range(2):
                c = {v:"PQ"[(dist[v]+flip)%2] for v in g}
                p = sum(a=="P" for a in c.values())
                if p>7 or n-p>8:
                    continue
                key = min(rooted(g,c,u) for u in centers)
                if key not in seen:
                    seen.add(key)
                    trees[n,p].append((g,c))
    cnt = 0
    found = []
    for n in range(1,8):
        for p in range(n+1):
            for g,h in it.product(trees[n,p], trees[15-n,7-p]):
                fid = cnt
                cnt += 1
                if any(max(Counter(c.values()).values())>5 or
                       len(t)+sum(t.degree(u)==1 for u in t)>11 for t,c in (g,h)):
                    continue
                E, reps = [], []
                ip,iq = 0,7
                for t,c in (g,h):
                    ids, orb = {}, defaultdict(list)
                    for v in sorted(t):
                        if c[v]=="P":
                            ids[v]=ip
                            ip+=1
                            orb[rooted(t,c,v)].append(ids[v])
                        else:
                            ids[v]=iq
                            iq+=1
                    reps.extend((vs[0],len(vs)) for vs in orb.values())
                    for u,v in t.edges:
                        if c[u]=="P":
                            u,v=v,u
                        E.append((ids[u],ids[v]))
                assert (ip,iq,len(E))==(7,15,13)
                found.append((fid,sorted(E),reps))
    assert (cnt,len(found)) == (5388,52)
    return found

def size_domains(E, inc, exc):
    lo = [2+int(len(inc[u])==1) for u,v in E]
    hi = [13-max(2+int(len(inc[v])==1),2+int(v==exc)) for u,v in E]
    while True:
        old = lo[:],hi[:]
        for w,js in enumerate(inc):
            cap = 10-(w==exc)+len(js)
            if w<7:
                slack=cap-sum(lo[j] for j in js)
                for j in js:
                    hi[j]=min(hi[j],lo[j]+slack)
            else:
                slack=cap-sum(13-hi[j] for j in js)
                for j in js:
                    lo[j]=max(lo[j],hi[j]-slack)
            if slack<0:
                return None
        if any(a>b for a,b in zip(lo,hi)):
            return None
        if old==(lo,hi):
            return list(zip(lo,hi))

# Enumerate the actual ordered shores, not just shore cardinalities.
xx,yy=[],[]
for s in dels:
    if s.bit_count()==2:
        x=B[((B&s)==0)&(pc>=2)&(pc<=11)]
        xx.append(x)
        yy.append(FULL^s^x)
XX,YY=np.concatenate(xx),np.concatenate(yy)
del xx,yy
wx,zy=pc[XX&P],pc[YY>>7]
sp=7-wx-pc[YY&P]
sq=2-sp
nw=np.where(wx>0,np.maximum(3-sp,wx*np.maximum(0,4-wx-sp)),0)
nz=np.where(zy>0,np.maximum(3-sq,zy*np.maximum(0,4-zy-sq)),0)
ok=(nw+nz<=5)&((pc[XX]>2)|(pc[XX>>7]<=1))&((pc[YY]>2)|(pc[YY&P]<=1))
XX,YY=XX[ok],YY[ok]

def unique_heavy(E):
    cross=np.zeros((256,128),dtype=np.int32)
    for j,(u,v) in enumerate(E):
        cross += ((B[:256,None]>>(u-7))&1)*((B[None,:128]>>v)&1)*(1<<j)
    flags=cross[XX>>7,YY&P]
    return [np.flatnonzero(flags==1<<j) for j in range(13)]

def marg(deg):
    n=len(deg)
    masks=B[:1<<n]
    mx=np.zeros(len(masks),dtype=np.int32)
    cap=np.zeros((n+1,len(masks)),dtype=np.int32)
    high=np.zeros(n+1,dtype=np.int32)
    for i,d in enumerate(deg):
        has=(masks>>i)&1
        mx=np.maximum(mx,d*has)
        for t in range(n+1):
            cap[t]+=min(d,t)*has
            high[t]|=int(d>=t)<<i
    return n,mx,cap,high

def needs(T,ban,separator_count,data):
    # For W=X∩P (dually Z=Y∩Q), count light arcs needed by:
    # external neighbors, individual row capacity, aggregate column capacity.
    n,mx,cap,high=data
    nt,nb=pc[T],pc[ban]
    ordinary=cap[nt,((1<<n)-1)^ban]-pc[T&high[nt]]
    need=np.maximum.reduce((np.where(nt>0,3-separator_count,0),
                            nt*np.maximum(0,4-n+nb),3*nt-ordinary))
    fits=mx[ban]<=n-1-nt
    return need,fits

def cut_domains(E,inc,idx,exc,bounds):
    pp=marg([4+(w==exc)-len(inc[w]) for w in range(7)])
    qq=marg([4-len(inc[w]) for w in range(7,15)])
    domains=[]
    for j,(u,v) in enumerate(E):
        x,y=XX[idx[j]],YY[idx[j]]
        lo,hi=bounds[j]
        ok=(pc[x]>=lo)&(pc[x]<=hi)
        if exc!=v:
            ok &= ((y&(1<<exc))==0)|(pc[y]>=4)
        x,y=x[ok],y[ok]
        s=FULL^x^y
        a,ap=needs(x&P,y&P,pc[s&P],pp)
        b,bq=needs(y>>7,x>>7,pc[s>>7],qq)
        ok=ap&bq&(a+b<=5)
        domains.append((x[ok],y[ok]))
    return domains

def asbits(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")

one=tuple(asbits((B&(1<<i))!=0) for i in V)

@lru_cache(12000)
def sup(m):
    if not m:
        return (1<<32768)-1
    bit=m&-m
    return sup(m^bit)&one[bit.bit_length()-1]

@lru_cache(None)
def reserve(mask,d):
    return asbits(pc[B&mask]>=d)

def minima(vals):
    m=np.unique(vals)
    good=np.zeros(32768,dtype=bool)
    good[m]=True
    for i in V:
        z=good.reshape(-1,2,1<<i)
        z[:,1,:] |= z[:,0,:]
    keep=np.ones(len(m),dtype=bool)
    for i in V:
        keep &= ((m&(1<<i))==0)|(~good[m^(1<<i)])
    return m[keep].tolist()

def pack(dom,inc,exc):
    # At w, test exact simultaneous disjointness of all incident shores,
    # reserving enough same-class vertices for w's ordinary neighbors.
    while True:
        changed=False
        for w,js in enumerate(inc):
            if len(js)<2:
                continue
            side=int(w>=7)
            ms={j:minima(dom[j][side]) for j in js}
            base=reserve((Q if side else P)^(1<<w),4+(w==exc)-len(js))
            for j in js:
                avail=base
                for k in sorted((k for k in js if k!=j),key=lambda k:len(ms[k])):
                    nxt=0
                    for m in ms[k]:
                        nxt |= (avail<<m)&sup(m)
                    avail=nxt
                good=np.unpackbits(np.frombuffer(avail.to_bytes(4096,"little"),dtype=np.uint8),
                                   bitorder="little")
                keep=good[FULL^dom[j][side]].astype(bool)
                if not keep.any():
                    return False
                if not keep.all():
                    dom[j]=tuple(a[keep] for a in dom[j])
                    changed=True
        if not changed:
            return True

def graphcheck(A,skip=None):
    rows=[0]*15
    for i,j in A:
        if (i,j)!=skip:
            rows[i]|=1<<j
    cuts=set()
    for s in dels:
        live=FULL^s
        for i in V:
            if not (live>>i)&1:
                continue
            seen=front=1<<i
            while front:
                b=front&-front
                front^=b
                new=rows[b.bit_length()-1]&live&~seen
                seen|=new
                front|=new
            if seen!=live:
                if skip is not None:
                    return seen,s,live^seen
                cuts.add((seen,live^seen))
    return cuts if skip is None else None

def common(E,inc,exc,dom):
    pool=IDPool()
    var=pool.id
    C=[]
    a={(i,j):var(('a',i,j)) for i in V for j in V if i!=j and not(i>=7 and j<7)}
    def eq(ls,k):
        if not 0<=k<=len(ls):
            C.append([])
        elif k in (0,len(ls)):
            C.extend([[l if k else -l] for l in ls])
        else:
            C.extend(CardEnc.equals(ls,k,vpool=pool,encoding=EncType.seqcounter).clauses)
    for i in V:
        eq([b for (u,v),b in a.items() if u==i],3 if i<7 else 4-len(inc[i]))
        eq([b for (u,v),b in a.items() if v==i],4+(i==exc)-len(inc[i]) if i<7 else 3)
    eq([b for (i,j),b in a.items() if i<7<=j],5)
    for s in dels:
        if s.bit_count()==2:
            C.append([b for (i,j),b in a.items() if i<7<=j and not s&((1<<i)|(1<<j))])
    X,Y=[],[]
    for t,(xs,ys) in enumerate(dom):
        x=[var(('x',t,i)) for i in V]
        y=[var(('y',t,i)) for i in V]
        X.append(x); Y.append(y)
        # Factored table: choose a permitted X and a compatible Y.
        # Both refer to the SAME adjacency variables in all 13 tables.
        tables=[]
        for axis,masks,ls in ((0,xs,x),(1,ys,y)):
            tb={}
            for m in np.unique(masks).tolist():
                v=var(('mask',t,axis,m))
                tb[m]=v
                for i in V:
                    if m>>i&1:
                        C.append([-v,ls[i]])
            eq(list(tb.values()),1)
            tables.append(tb)
        compat=defaultdict(list)
        for m,n in zip(xs.tolist(),ys.tolist()):
            compat[m].append(tables[1][n])
        for m,vs in compat.items():
            C.append([-tables[0][m]]+vs)
        for (i,j),b in a.items():
            C.append([-x[i],-y[j],-b])
    for w,js in enumerate(inc):
        lab=Y if w>=7 else X
        for t,r in it.combinations(js,2):
            C.extend([[-lab[t][b],-lab[r][b]] for b in V])
    models=cuts=0
    with Solver(name='cadical195',bootstrap_with=C) as sl:
        while True:
            sl.conf_budget(8000)
            ok=sl.solve_limited()
            if ok is not True:
                return ('unsat' if ok is False else 'unknown'),models,cuts
            models+=1
            pos=set(sl.get_model())
            A=sorted(set(E)|{e for e,l in a.items() if l in pos})
            assert len(A)==53 and all(sum(v==i for u,v in A)==(4+(i==exc) if i<7 else 3) and
                    sum(u==i for u,v in A)==(3 if i<7 else 4) for i in V)
            bad=graphcheck(A)
            if not bad:
                cert=[graphcheck(A,e) for e in A]
                for e,(x,s,y) in zip(A,cert):
                    assert [b for b in A if (x>>b[0]&1) and (y>>b[1]&1)]==[e]
                print("CANDIDATE",json.dumps(dict(arcs=A,all_start_deletions_passed=121,
                      witnesses_XSY_bitmasks=cert)),flush=True)
                return 'candidate',models,cuts
            for x,y in bad:
                assert not any((x>>u&1) and (y>>v&1) for u,v in E)
                sl.add_clause([b for (u,v),b in a.items() if (x>>u&1) and (y>>v&1)])
            cuts+=len(bad)

F=forests()
print("regenerated",5388,"component_size_pass",len(F),"generic_cut_count",len(XX),flush=True)
stats=Counter()
records=[]
pending=[]
for fi,(fid,E,reps) in enumerate(F):
    inc=[[j for j,e in enumerate(E) if w in e] for w in V]
    idx=unique_heavy(E)
    for exc,mult in reps:
        bounds=size_domains(E,inc,exc)
        if bounds is None:
            continue
        stats['size_pass']+=1
        stats['positions']+=mult
        D=cut_domains(E,inc,idx,exc,bounds)
        if any(not len(x) for x,y in D):
            result='no_individual_cut'
        elif not pack(D,inc,exc):
            result='incompatible_shores'
        else:
            sizes=[len(x) for x,y in D]
            pending.append((fid,E,inc,exc,mult,D))
            result='send_to_SAT'
            if len(pending)<=5:
                print("SAT table sizes",fid,exc,sizes,flush=True)
        stats[result]+=1
        records.append((fid,exc,mult,result))
    if (fi+1)%10==0:
        print("forest progress",fi+1,dict(stats),"seconds",round(time.monotonic()-start,1),flush=True)
print("pre-SAT",dict(stats),"seconds",round(time.monotonic()-start,1),flush=True)
for fid,E,inc,exc,mult,D in sorted(pending,key=lambda r:sum(len(x) for x,y in r[-1])):
    if time.monotonic()-start>267:
        break
    result,models,cuts=common(E,inc,exc,D)
    stats[result]+=1; stats['models']+=models; stats['learned_cuts']+=cuts
    records.append((fid,exc,mult,result))
    print("joint",fid,exc,result,models,cuts,"elapsed",round(time.monotonic()-start,1),flush=True)
    if result=='candidate':
        break
print("FINAL COUNTS",dict(stats),"coverage_sha256",
      hashlib.sha256(json.dumps(records,separators=(',',':')).encode()).hexdigest(),flush=True)
```
