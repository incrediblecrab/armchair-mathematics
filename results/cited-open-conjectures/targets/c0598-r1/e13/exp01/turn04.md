```python
import itertools as I, ctypes as ct, subprocess, tempfile, time
from pathlib import Path
from collections import Counter
from functools import lru_cache
from pysat.solvers import Solver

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
ROOT=((tuple(range(5)),6),)+tuple((tuple(j for j in range(6) if j!=i),7+i) for i in range(5))

# Enumerate induced orders; on a fixed model, paths with exactly the same
# fresh vertices give precisely the same blocking clause.
src=r'''
#include <cstdint>
#include <vector>
using U=uint64_t;
struct Find {
 const U*g; int n,base,cap,nout=0; U*out; std::vector<char> seen;
 void go(int v,U av,int d,U code,U fresh){
  if(v>=base)fresh|=1ull<<(v-base);
  code|=U(v)<<(6*d);
  if(d==7){if(!seen[fresh]){seen[fresh]=1;out[nout++]=code;}return;}
  U a=g[v];
  for(U w=a&av;w && nout<cap;w&=w-1)go(__builtin_ctzll(w),av&~a,d+1,code,fresh);
 }
 void run(){
  U all=(1ull<<n)-1;
  for(int i=0;i<n&&nout<cap;i++)go(i,all^(1ull<<i),0,0,0);
 }
};
extern "C" int paths(const U*g,int n,int base,int cap,U*out){
 Find f{g,n,base,cap,0,out,std::vector<char>(1u<<(n-base))};f.run();return f.nout;
}
extern "C" void ones(const U*g,int n,unsigned char*out){
 std::vector<U> h(n+1); U ans;
 for(U t=0;t<(1ull<<n);t++){
  for(int i=0;i<n;i++)h[i]=g[i]|((t>>i&1)<<n);
  h[n]=t;Find f{h.data(),n+1,n,1,0,&ans,std::vector<char>(2)};f.run();out[t]=!f.nout;
 }
}
'''
tmp=tempfile.TemporaryDirectory()
w=Path(tmp.name)
(w/"p.cc").write_text(src)
subprocess.run(["c++","-O3","-std=c++17","-shared","-fPIC",str(w/"p.cc"),"-o",str(w/"p.so")],check=True)
lib=ct.CDLL(str(w/"p.so"))
U=ct.c_uint64; B=ct.c_ubyte
lib.paths.argtypes=[ct.POINTER(U),ct.c_int,ct.c_int,ct.c_int,ct.POINTER(U)]
lib.ones.argtypes=[ct.POINTER(U),ct.c_int,ct.POINTER(B)]
def paths(g,n,cap):
    out=(U*cap)();ctn=lib.paths((U*len(g))(*g),len(g),n,cap,out)
    return [tuple((out[i]>>(6*j))&63 for j in range(8)) for i in range(ctn)]

def domains(g,states):
    n=len(g); nb=[x|1<<j for j,x in enumerate(g)]
    opts=[tuple(bits(x)) for x in nb]; moves={}
    for C,r in states:
        assert all(not(nb[c]>>r&1) for c in C)
        for M in I.product(*(opts[c] for c in C)):
            cov=d=0
            for v in M:cov|=nb[v];d|=1<<v
            if not nb[r]&~cov:moves.setdefault((r,d),(C,M))
    ok=(B*(1<<n))();lib.ones((U*n)(*g),n,ok)
    raw={}
    for r,d in moves:
        assert not d>>r&1
        a=((1<<n)-1)^d^(1<<r);x=a;ls=[]
        while True:
            t=x|1<<r
            if ok[t]:ls.append(t)
            if not x:break
            x=(x-1)&a
        raw[r,d]=tuple(reversed(ls))
    keys=sorted(raw,key=lambda k:(len(raw[k]),k[0],tuple(bits(k[1]))))
    small=[];sets=[]
    for k in keys:
        d=sum(1<<t for t in raw[k])
        if not any(d&a==a for a in sets):small.append(k);sets.append(d)
    return moves,raw,small

def graph(g,ts,edge):
    h=list(g);n=len(g)
    for i,t in enumerate(ts):
        a=t
        for j in range(i):
            if edge(ts[j],t):a|=1<<(n+j)
        for j in bits(a):h[j]|=1<<(n+i)
        h.append(a)
    return h
def checked(g,p):
    return len(p)==len(set(p))==8 and all((g[p[i]]>>p[j]&1)==(j==i+1)
             for i in range(8) for j in range(i+1,8))

def experiment(m,seconds=12):
    g=seed(m);n=len(g);moves,raw,sm=domains(g,ROOT)
    types=sorted(set(t for k in sm for t in raw[k]))
    ids={t:i+1 for i,t in enumerate(types)}
    # All demand clauses are present even when separation focuses on a prefix.
    ds=[list(map(ids.get,raw[k])) for k in sm]
    demands=[tuple(raw[k]) for k in sm]
    ev={};cuts={};pairseen=set();start=time.monotonic();rounds=0
    def var(a,b):
        key=tuple(sorted((a,b)))
        if key not in ev:ev[key]=len(ids)+len(ev)+1
        return ev[key]
    with Solver(name="g4",bootstrap_with=ds) as s:
        def block(h,ts,p):
            assert checked(h,p)
            ii=sorted(v-n for v in p if v>=n)
            assert len(ii)>=2
            c=[-ids[ts[i]] for i in ii]
            for i,j in I.combinations(ii,2):
                v=var(ts[i],ts[j])
                c.append(-v if h[n+i]>>(n+j)&1 else v)
            key=tuple(sorted(c))
            if key not in cuts:
                cuts[key]=(tuple(ts[i] for i in ii),tuple(v if v<n else n+ii.index(v-n) for v in p))
                s.add_clause(c)
        while time.monotonic()-start<seconds:
            if not s.solve():
                # Extract a core of demand clauses without relying on proof logging.
                q=len(ids)+len(ev)
                with Solver(name="m22",bootstrap_with=list(cuts)) as ck:
                    for i,d in enumerate(ds):ck.add_clause(d+[-q-i-1])
                    assert not ck.solve(assumptions=[q+i+1 for i in range(len(ds))])
                    a=ck.get_core()
                    for v in a[:]:
                        if v in a:
                            b=[j for j in a if j!=v]
                            if not ck.solve(assumptions=b):a=ck.get_core()
                ks=[sm[x-q-1] for x in sorted(a)]
                return ("UNSAT",rounds,Counter(len(v[0]) for v in cuts.values()),
                        [(r,moves[r,d],raw[r,d]) for r,d in ks])
            rounds+=1
            model={i for i in s.get_model() if i>0}
            positives={t for t in types if ids[t] in model}
            chosen=[];sel=set()
            for D in demands:
                if sel.isdisjoint(D):
                    t=next(t for t in D if t in positives)
                    chosen.append(t);sel.add(t)
            # Look at the most constrained demands first. If they cause no
            # conflict, look at overlapping windows and then a mixed window.
            count=len(cuts)
            windows=[chosen[:h] for h in (5,10,16)]
            windows += [chosen[i:i+15] for i in range(9,len(chosen),10)]
            if len(chosen)>15:
                import random
                windows.append(random.Random(rounds).sample(chosen,15))
            for ts in windows:
                if not ts:continue
                for a,b in I.combinations(ts,2):
                    pair=tuple(sorted((a,b)))
                    if pair in pairseen:continue
                    pairseen.add(pair)
                    for e in (0,1):
                        h=graph(g,pair,lambda u,v:e)
                        for p in paths(h,n,1):block(h,pair,p)
                def edge(a,b):
                    return ev.get(tuple(sorted((a,b)))) in model
                h=graph(g,ts,edge)
                for p in paths(h,n,96):block(h,ts,p)
                if len(cuts)>count:break
            if len(cuts)==count:
                # Not a certified P8-free model: windows are not exhaustive.
                return ("windows-clear",rounds,len(chosen),len(cuts))
        return ("budget",rounds,len(pairseen),Counter(len(v[0]) for v in cuts.values()))

start=time.monotonic()
for m in (1023,31,1022,27,1020,102,1007,38,943,95,511,639,895,255,831,447,127,959):
    if time.monotonic()-start>235:break
    if paths(seed(m),12,1):continue
    print(m,experiment(m),flush=True)
tmp.cleanup()
```
