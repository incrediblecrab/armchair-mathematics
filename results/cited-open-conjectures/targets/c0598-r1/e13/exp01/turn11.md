```python
import ctypes as ct
import hashlib
import itertools as I
import json
import subprocess
import tempfile
import time
from collections import Counter
from pathlib import Path
from pysat.solvers import Solver

# Replay the positive frontier from turn 10, both as an exhaustive witness
# tree and as a type/edge SAT instance. Do not count untested root siblings.
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def seed(m):
    g=[0]*12
    es=[(i,i+1) for i in range(6)]+[(j,7+i) for i in range(5) for j in (i,6)]
    es += [e for j,e in enumerate(I.combinations(range(7,12),2)) if m>>j&1]
    for i,j in es:g[i]|=1<<j;g[j]|=1<<i
    return tuple(g)

def add(g,a):
    return tuple(x|((a>>i&1)<<len(g)) for i,x in enumerate(g))+(a,)

ROOT=tuple([(tuple(range(5)),6)]+[(tuple(j for j in range(6) if j!=i),7+i) for i in range(5)])
H=add(seed(267),912)
states=ROOT+(((1,2,3,6,10),12),)
requirements=[(6,4378),(12,1113),(8,59),(12,115),(12,2131)]
paircover=[261,299,386,388,512,777,905,1000,1044,1082,1299,1425,1554,1681,1809,1891,1893,2504,2701,2729,2993,3686,3813,4000,4126,4196,4247,4251,4253,4290,4296,4585,4817,5290,5300,5421,5427,5433,5585,5670,5792,6113,6180,6184,6210,6212,6473,6569,6579,6593,6834,6837,6963,6977,7075,7168,7523,7905,7969]

cpp=r'''
#include <cstdint>
using U=uint32_t;
bool go(const U*g,int v,U av,int d,int*p){
 p[d]=v;if(d==7)return true;
 for(U x=g[v]&av;x;x&=x-1)
  if(go(g,__builtin_ctz(x),av&~g[v],d+1,p))return true;
 return false;
}
extern "C" bool path(int n,const U*g,int*p){
 for(int i=0;i<n;i++)if(go(g,i,((1u<<n)-1)^(1u<<i),0,p))return true;
 return false;
}
'''
def path(g):
    out=(ct.c_int*8)()
    return tuple(out) if lib.path(len(g),(ct.c_uint32*len(g))(*g),out) else None

def checked(g,p):
    return len(p)==len(set(p))==8 and all(bool(g[p[i]]>>p[j]&1)==(j==i+1)
              for i in range(8) for j in range(i+1,8))

def obligations(g,sts):
    nb=[x|1<<i for i,x in enumerate(g)];opt=[tuple(bits(x)) for x in nb];ob={}
    for C,r in sts:
        assert all(not nb[c]>>r&1 for c in C)
        for M in I.product(*(opt[c] for c in C)):
            cov=d=0
            for j in M:cov|=nb[j];d|=1<<j
            if not nb[r]&~cov:ob.setdefault((r,d),(C,M))
    return ob

def types(g,k):
    n=len(g);r,d=k;ans=[]
    for t in range(1<<n):
        if t>>r&1 and not t&d:
            h=add(g,t);p=path(h)
            if p:assert checked(h,p)
            else:ans.append(t)
    return ans

def checkmove(g,k,C,M):
    r,d=k;nb=[x|1<<i for i,x in enumerate(g)]
    assert len(C)==len(M)==5 and all(nb[c]>>v&1 for c,v in zip(C,M))
    assert d==sum(1<<v for v in set(M))
    assert all(not nb[c]>>r&1 for c in C)
    assert not any(all(not nb[v]>>x&1 for v in M) for x in bits(nb[r]))

def graph(ts,edge):
    h=H
    for i,t in enumerate(ts):
        h=add(h,t|sum(1<<(len(H)+j) for j in range(i) if edge(ts[j],t)))
    return h

def certify():
    n=len(H)
    assert not path(H)
    old=obligations(seed(267),ROOT)
    key=(7,sum(1<<i for i in (1,2,10,3,6)))
    checkmove(seed(267),key,(1,2,3,4,5),(1,2,10,3,6))
    print("267 root branch and siblings",key,types(seed(267),key),flush=True)
    ob=obligations(H,states)
    for k in requirements:checkmove(H,k,*ob[k])
    assert len(set(paircover))==len(paircover)
    for t in paircover:assert not path(add(H,t))
    assert all(any(t>>r&1 and not t&d for t in paircover) for r,d in ob)
    E={}
    for x,y in I.combinations(paircover,2):
        es=[i for i in (0,1) if not path(add(add(H,x),y|(i<<n)))]
        assert es
        E[x,y]=es[0]
    print("full pair-relaxation certificate:",len(ob),"distinct uncovered named moves;",
          len(paircover),"types;",len(E),"pairs;",sum(E.values()),"forced-present edges",flush=True)

    raw={k:types(H,k) for k in requirements}
    alltypes=sorted(set(t for D in raw.values() for t in D))
    ids={t:i+1 for i,t in enumerate(alltypes)}
    edges={}
    def eid(x,y):
        k=tuple(sorted((x,y)))
        if k not in edges:edges[k]=len(ids)+len(edges)+1
        return edges[k]
    cuts={};tree=[];arity=Counter()
    def cut(h,sel,p):
        assert checked(h,p)
        ii=sorted(x-n for x in p if x>=n)
        assert len(ii)>=2
        c=[-ids[sel[i]] for i in ii]
        for i,j in I.combinations(ii,2):
            v=eid(sel[i],sel[j])
            c.append(-v if h[n+i]>>(n+j)&1 else v)
        ck=tuple(sorted(c))
        if ck not in cuts:
            cuts[ck]=(tuple(sel[i] for i in ii),
                      tuple(x if x<n else n+ii.index(x-n) for x in p))
            arity[len(ii)]+=1
    def treevisit(h,sel,ix):
        if ix==len(requirements):raise AssertionError("all five demands met")
        k=requirements[ix];r,d=k
        if any(t>>r&1 and not t&d for t in sel):
            return treevisit(h,sel,ix+1)
        good=[]
        for t in raw[k]:
            assert t not in sel
            for b in range(1<<len(sel)):
                a=t|(b<<n);hh=add(h,a);p=path(hh)
                if p:cut(hh,sel+[t],p)
                else:good.append(a)
        tree.append((ix,tuple(sel),tuple(good)))
        for a in good:treevisit(add(h,a),sel+[a% (1<<n)],ix+1)
    treevisit(H,[],0)
    print("certified frozen demands (r,d,C,labelled D,domain size):",
          [(r,d,*ob[r,d],len(raw[r,d])) for r,d in requirements])
    print("tree (demand index, prior seed-types, permissible full masks):",tree)
    print("distinct path clauses by number of fresh vertices:",sorted(arity.items()))

    # Independent replay: recover all representative edge values from each
    # clause, reconstruct its graph, and verify every one of the 28 pairs.
    inv={v:k for k,v in edges.items()}
    for c,(ts,p) in cuts.items():
        assert sorted(-x for x in c if abs(x)<=len(ids))==sorted(ids[t] for t in ts)
        setting={inv[abs(x)]:int(x<0) for x in c if abs(x)>len(ids)}
        assert len(setting)==len(ts)*(len(ts)-1)//2
        hh=graph(ts,lambda a,b:setting[tuple(sorted((a,b)))])
        assert checked(hh,p)
    ds=[[ids[t] for t in raw[k]] for k in requirements]
    cnf=ds+[list(c) for c in cuts]
    with Solver(name="g4",bootstrap_with=cnf,with_proof=True) as s:
        assert not s.solve()
        proof=s.get_proof()
    # Independent, plain unit propagation, including when preprocessing
    # finds a unit contradiction before emitting a proof line.
    def conflict(formula,assumptions):
        a=set(assumptions)
        if any(-l in a for l in a):return True
        while True:
            old=len(a)
            for c in formula:
                if any(l in a for l in c):continue
                pending=[l for l in c if -l not in a]
                if not pending:return True
                if len(pending)==1:a.add(pending[0])
            if len(a)==old:return False
    f=list(cnf);added=0
    for line in proof:
        if line.startswith("d"):continue
        c=list(map(int,line.split()))
        assert c.pop()==0
        assert conflict(f,[-l for l in c])
        f.append(c);added+=1
    assert conflict(f,[])
    print("replayed UNSAT:",len(cnf),"base clauses,",added,"RUP additions; path trace SHA256",
          hashlib.sha256(repr(sorted(cuts.items())).encode()).hexdigest(),flush=True)

    # Determine whether the five specified moves are all needed. A SAT
    # answer here is exhibited by a full P8-free graph, not by the pair test.
    def submodel(keys,deadline):
        def rec(h,chosen,left):
            if time.monotonic()>deadline:raise TimeoutError
            left=[k for k in left if not any(t>>k[0]&1 and not t&k[1] for t in chosen)]
            if not left:return h
            opts=None
            for k in left:
                avail=[]
                for t in raw[k]:
                    for b in range(1<<len(chosen)):
                        a=t|(b<<n)
                        if not path(add(h,a)):avail.append(a)
                    if opts is not None and len(avail)>=len(opts):break
                else:
                    if opts is None or len(avail)<len(opts):opts=avail
                if opts==[]:return None
            for a in opts:
                sol=rec(add(h,a),chosen+[a% (1<<n)],left)
                if sol is not None:return sol
            return None
        return rec(H,[],list(keys))
    for j in range(len(requirements)):
        ks=requirements[:j]+requirements[j+1:]
        try:h=submodel(ks,time.monotonic()+8)
        except TimeoutError:
            print("omitting",j,"budget");continue
        if h is None:print("omitting",j,"still UNSAT")
        else:
            assert not path(h)
            a=[h[v]&((1<<v)-1) for v in range(n,len(h))]
            assert all(any(t>>r&1 and not t&d for t in a) for r,d in ks)
            print("omitting",j,"P8-free append masks",a)
    # Probe the first unavoidable actual path in the pair-cover graph, using
    # Python bitsets because the reconstructed graph has more than 64 vertices.
    big=graph(paircover,lambda a,b:E[a,b])
    def dfs(p,av):
        if len(p)==8:return p
        a=big[p[-1]]
        for j in bits(a&av):
            h=dfs(p+(j,),av&~a)
            if h:return h
    for i in range(len(big)):
        p=dfs((i,),((1<<len(big))-1)^(1<<i))
        if p:break
    assert p and checked(big,p) and sum(x>=n for x in p)>=3
    print("one induced P8 in pair-cover graph:",p,"fresh types in order:",
          [paircover[x-n] for x in p if x>=n])
with tempfile.TemporaryDirectory() as td:
    w=Path(td);(w/"p.cc").write_text(cpp)
    subprocess.run(["c++","-std=c++17","-O3","-shared","-fPIC",str(w/"p.cc"),"-o",str(w/"p.so")],check=True)
    lib=ct.CDLL(str(w/"p.so"))
    lib.path.argtypes=[ct.c_int,ct.POINTER(ct.c_uint32),ct.POINTER(ct.c_int)]
    lib.path.restype=ct.c_bool
    certify()
```
