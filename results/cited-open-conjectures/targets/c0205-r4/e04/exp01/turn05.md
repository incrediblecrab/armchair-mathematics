```python
from collections import Counter
from functools import cache, lru_cache
from itertools import combinations, product
from math import factorial, prod
from pathlib import Path
import gzip, hashlib, json, tempfile, time
import networkx as nx
import numpy as np
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

# Independent run: no fragment-disjointness lemma or sibling pruning.
profiles=[(0,4,7,3,10),(0,5,6,3,9),(0,5,6,3,10),(0,5,6,4,10),(1,5,5,2,11)]
coverage=[(73,1404928),(194,5400000),(132,4050000),(132,4050000),(4835,41990400)]
V=range(11)
ALL=2047
start=time.monotonic()
work=Path(tempfile.mkdtemp(prefix="direct311-",dir=".")).resolve()

def root(G,c,v,parent):
    return c[v],tuple(sorted(root(G,c,w,v) for w in G[v] if w!=parent))

@cache
def aut(t):
    return prod(map(aut,t[1]))*prod(factorial(i) for i in Counter(t[1]).values())

@cache
def stock(n,marked):
    out=set()
    for G in ([nx.empty_graph(1)] if n==1 else nx.nonisomorphic_trees(n)):
        centers=nx.center(G)
        b=nx.bipartite.color(G)
        for flip in (0,1):
            c=[b[i]^flip for i in range(n)]
            A=[i for i in G if not c[i]]
            B=[i for i in G if c[i]]
            if marked and (len(A),len(B))!=(6,6): continue
            marks=[(u,v) for u,v in product(A,B) if v not in G[u]] if marked else [(None,None)]
            for u,v in marks:
                d=c.copy()
                if marked: d[u],d[v]=2,3
                out.add(min(root(G,d,i,None) for i in centers))
    return sorted(out)

@cache
def ntails(t):
    return int(t[0]%2==0)+sum(map(ntails,t[1]))

@cache
def forests(r,p,q,h):
    n=11+r
    keys=([(k,) for k in stock(n,bool(r))] if h==n-1 else
          [(a,b) for i in range(1,n//2+1)
           for a,b in product(stock(i,False),stock(n-i,False))
           if i!=n-i or a<=b])
    rows=[]
    for ks in keys:
        if sum(map(ntails,ks))!=q+r: continue
        labels=[p,0]; E=[]
        def visit(t):
            c,ch=t
            if c>=2: u=10
            else:
                u=labels[c];labels[c]+=1
            for subtree in ch:
                v=visit(subtree)
                E.append((v,u) if c%2 else (u,v))
            return u
        for t in ks: visit(t)
        a=prod(map(aut,ks))*prod(factorial(v) for v in Counter(ks).values())
        m,rem=divmod(factorial(p)*factorial(q),a)
        assert not rem and len(E)==h and all(u!=v for u,v in E)
        rows.append((tuple(sorted(E)),m))
    return sorted(rows)

members=[tuple(i for i in V if w>>i&1) for w in range(2048)]
pairs=[(1<<u)|(1<<v) for u,v in combinations(V,2)]
def packed(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")

def precompute(r,p,q,l,h):
    P=(1<<p)-1; Q=((1<<q)-1)<<p; C=P|(r<<10); T=Q|(r<<10)
    cuts=[(x,ALL^s^x) for s in pairs for x in range(1,2048)
          if not x&s and 2<=x.bit_count()<=7]
    x,y=np.array(cuts,dtype=np.int32).T
    pc=np.array([i.bit_count() for i in range(2048)],dtype=np.int32)
    def inside(mask,i): return (mask&(1<<i))!=0
    def avail(i,pool,outgoing):
        a,b=(x,y) if outgoing else (y,x)
        return (pool&~(1<<i)).bit_count()-inside(a,i)*pc[b&pool]
    lightmax=l-(3-r)+1
    ok=np.ones(len(x),dtype=bool)
    for verts,pool,other,total,going in [
        (members[P],C,Q,3*p-l,True),(members[Q],T,P,3*q-l,False)]:
        cap=np.zeros(len(x),dtype=np.int32)
        for v in verts:
            n=avail(v,pool,going)
            ok &= (n+np.minimum(lightmax,avail(v,other,going))>=3)
            cap+=np.minimum(n,3)
        ok &= cap>=total
    x,y=x[ok],y[ok]
    cross={(u,v):packed(inside(x,u)&inside(y,v))
           for u,v in product(members[T],members[C]) if u!=v}
    dc={(v,d):packed(avail(v,P,False)+d>=4)
        for v in members[C] for d in range(12)}
    dt={(v,d):packed(avail(v,Q,True)+d>=4)
        for v in members[T] for d in range(12)}
    return x.tolist(),y.tolist(),cross,dc,dt,P,Q,C,T

def domains(prof,pre,E):
    r,p,q,l,h=prof; x,y,cross,dc,dt,P,Q,C,T=pre
    good=(1<<len(x))-1
    for v in members[C]:
        d=sum(j==v for i,j in E)
        if d>4+h-l-p-4*r: good=0
        good &= dc[v,d]
    for u in members[T]:
        d=sum(i==u for i,j in E)
        if d>4+h-l-q-4*r: good=0
        good &= dt[u,d]
    seen=multi=0
    for e in E:
        multi |= seen&cross[e]; seen |= cross[e]
    return [good&cross[e]&~multi for e in E]

def indexes(w):
    while w:
        b=w&-w
        yield b.bit_length()-1
        w ^= b

def arc(u,v): return 1+11*u+v

def encode(prof,pre,E,ds):
    r,p,q,l,h=prof; xs,ys,cross,dc,dt,P,Q,C,T=pre
    fixed=set(E); optional={(u,v) for u,v in product(V,V)
                             if u!=v and (u,v) not in cross}
    F=[]; top=121
    def new():
        nonlocal top
        top+=1
        return top
    def bounds(a,lo,hi):
        nonlocal top
        if lo>len(a) or hi<0 or lo>hi:
            F.append([]);return
        lo=max(0,lo); hi=min(len(a),hi)
        if len(a)<=10:
            if lo: F.extend(map(list,combinations(a,len(a)-lo+1)))
            if hi<len(a): F.extend([-v for v in c] for c in combinations(a,hi+1))
        else:
            for fn,k in [(CardEnc.atleast,lo),(CardEnc.atmost,hi)]:
                if (fn==CardEnc.atleast and k==0) or (fn==CardEnc.atmost and k==len(a)): continue
                z=fn(lits=a,bound=k,top_id=top,encoding=EncType.seqcounter)
                F.extend(z.clauses);top=max(top,z.nv)
    light=[arc(u,v) for u,v in product(members[P],members[Q])]
    bounds(light,l,l)
    for u in members[P]:
        bounds([arc(u,j) for j in V if u!=j],3,3)
        bounds([arc(u,j) for j in members[Q]],0,l-2+r)
    for v in members[Q]:
        bounds([arc(i,v) for i in V if i!=v],3,3)
        bounds([arc(i,v) for i in members[P]],0,l-2+r)
    for v in members[C]:
        d=sum(j==v for i,j in E)
        bounds([arc(i,v) for i in members[P] if i!=v],4-d,4+h-l-p-4*r-d)
    for u in members[T]:
        d=sum(i==u for i,j in E)
        bounds([arc(u,j) for j in members[Q] if u!=j],4-d,4+h-l-q-4*r-d)
    for e,domain in zip(E,ds):
        if domain.bit_count()<=96:
            sels=[]
            for j in indexes(domain):
                z=new();sels.append(z)
                F.extend([-z,-arc(u,v)] for u,v in product(members[xs[j]],members[ys[j]])
                         if (u,v) in optional)
            F.append(sels)
        else:
            X=[new() for i in V];Y=[new() for i in V];S=[new() for i in V]
            F.extend([[X[e[0]]],[Y[e[1]]]])
            for i in V:
                F.extend([[X[i],Y[i],S[i]],[-X[i],-Y[i]],[-X[i],-S[i]],[-Y[i],-S[i]]])
            bounds(S,2,2)
            for u,v in sorted(fixed-{e}): F.append([-X[u],-Y[v]])
            for u,v in sorted(optional): F.append([-X[u],-Y[v],-arc(u,v)])
    return F,optional

def reachable(a,u,live):
    reached=front=1<<u
    while front:
        nxt=0
        for v in members[front]: nxt |= a[v]
        front=nxt&live&~reached; reached|=front
    return reached

def sinks(a,s):
    live=ALL^s
    rs={reachable(a,u,live) for u in members[live]}
    return sorted(x for x in rs if x!=live and not any(z!=x and (z&x)==z for z in rs))

def publish(prof,E,a):
    r,p,q,l,h=prof
    deg=[(sum((b>>i)&1 for b in a),a[i].bit_count()) for i in V]
    assert all(min(d)>=3 and d!=(3,3) for d in deg)
    checks=[]
    for s in [0]+[1<<v for v in V]+pairs:
        live=ALL^s
        checks.append((s,sorted({reachable(a,u,live) for u in members[live]})))
        assert checks[-1][1]==[live]
    cert=[]
    for u in V:
        for v in members[a[u]]:
            b=a.copy();b[u]^=1<<v
            for s in pairs:
                if s&((1<<u)|(1<<v)): continue
                x=reachable(b,u,ALL^s)
                if x>>v&1: continue
                y=ALL^s^x
                assert [(i,j) for i in members[x] for j in members[y] if a[i]>>j&1]==[(u,v)]
                cert.append((u,v,s,x,y));break
            else: raise AssertionError(("dispensable",u,v))
    print("SURVIVOR",prof,"heavy",E,"masks",a,"(in,out)",deg,
          "all checks",checks,"all witnesses",cert,flush=True)

def checked(F,trace):
    # Deletions can be omitted from a RUP proof; the verifier never calls solve().
    with Solver(name="m22",bootstrap_with=F) as v:
        for i,c in enumerate(trace):
            if v.get_status() is not False and v.propagate(assumptions=[-z for z in c])[0]:
                raise AssertionError(("non-RUP",i,c))
            v.add_clause(c)
    assert trace[-1]==[]

def solve(prof,pre,E,ds):
    F,optional=encode(prof,pre,E,ds); lazy=0
    with Solver(name="g3",bootstrap_with=F,with_proof=True) as s:
        while True:
            s.conf_budget(18000)
            sat=s.solve_limited()
            if sat is None: return "budget",len(F),lazy,0,None
            if not sat: break
            pos={v for v in s.get_model() if v>0}
            a=[0]*11
            for i,j in E: a[i]|=1<<j
            for i,j in optional:
                if arc(i,j) in pos: a[i]|=1<<j
            cuts=set()
            for sm in pairs:
                for x in sinks(a,sm):
                    y=ALL^sm^x
                    assert all(not(x>>i&1 and y>>j&1) for i,j in E)
                    cuts.add(tuple(arc(i,j) for i,j in product(members[x],members[y])
                                   if (i,j) in optional))
            if not cuts:
                publish(prof,E,a)
                return "SAT",len(F),lazy,0,None
            for c in sorted(cuts):
                F.append(list(c));s.add_clause(c)
            lazy+=len(cuts)
        trace=[list(map(int,line.split()))[:-1] for line in s.get_proof() if not line.startswith("d")]
    if not trace or trace[-1]: trace.append([])
    checked(F,trace)
    return "proved",len(F),lazy,len(trace),(F,trace)

def raw(obj): return json.dumps(obj,separators=(",",":")).encode()
def digest(b): return hashlib.sha256(b).hexdigest()

# Retain a common certificate for trivial classes; for nontrivial classes store
# both the CNF and its checked proof. Print manifests, not large binary blobs.
checked([[]],[[]])
seen=set()
for idx,prof in enumerate(profiles):
    r,p,q,l,h=prof; rows=forests(r,p,q,h)
    assert (len(rows),sum(m for E,m in rows))==coverage[idx]
    pre=precompute(*prof)
    hist=Counter(); weights=Counter(); maxcf=maxpr=totalpr=lazy=0; manifest=[]
    outdir=work/str(idx);outdir.mkdir()
    for j,(E,m) in enumerate(rows):
        ds=domains(prof,pre,E)
        if not all(ds):
            result="empty-domain"; data=ds.index(0)
        elif time.monotonic()-start>235:
            result="time"; data=None
        else:
            result,n,c,k,art=solve(prof,pre,E,ds)
            if result=="SAT": raise SystemExit
            lazy+=c;maxcf=max(maxcf,n);maxpr=max(maxpr,k);totalpr+=k
            if art is not None:
                fbytes,pbytes=map(raw,art)
                data=(digest(fbytes),digest(pbytes))
                (outdir/f"{j}.json.gz").write_bytes(gzip.compress(raw(art),compresslevel=1,mtime=0))
            else: data=None
        hist[result]+=1;weights[result]+=m
        manifest.append((j,E,m,result,data))
    mb=raw(manifest);(outdir/"manifest.json").write_bytes(mb)
    print(idx,"direct status",dict(hist),"labeled",dict(weights),
          "added sink clauses",lazy,"max CNF clauses",maxcf,"max/total RUP additions",maxpr,totalpr,
          "manifest",digest(mb),"elapsed",round(time.monotonic()-start,2),flush=True)
print("scratch archive bytes",sum(f.stat().st_size for f in work.rglob("*") if f.is_file()),flush=True)
```
