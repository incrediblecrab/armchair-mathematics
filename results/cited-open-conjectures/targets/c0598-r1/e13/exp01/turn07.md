```python
import ctypes as ct
import itertools as I
import subprocess, tempfile, time
from pathlib import Path
from functools import lru_cache
from collections import Counter
from pysat.solvers import Solver

# One distinct slot per activated demand is lossless for this round. If two
# demands use the same host vertex, duplicate it as independent false twins.
# An induced P8 cannot contain two false twins: P8 has no equal open
# neighborhoods. This argument makes no assertion about future robber states.
cpp=r'''
#include <cstdint>
using U=uint64_t;
struct Search {
 const U*g; int n,cap,num=0,p[8]; unsigned char*out;
 void go(int v,U av,int d){
  p[d]=v;
  if(d==7){
   if(p[0]<v){for(int j=0;j<8;j++)out[8*num+j]=p[j];num++;}
   return;
  }
  U a=g[v];
  for(U w=a&av;w&&num<cap;w&=w-1)go(__builtin_ctzll(w),av&~a,d+1);
 }
};
extern "C" int paths(const U*g,int n,int cap,unsigned char*out){
 Search s{g,n,cap,0,{},out};U all=(U(1)<<n)-1;
 for(int i=0;i<n&&s.num<cap;i++)s.go(i,all^(U(1)<<i),0);
 return s.num;
}
'''
def bits(x):
    while x:
        b=x&-x;yield b.bit_length()-1;x^=b

def seed(m):
    g=[0]*12
    es=[(i,i+1) for i in range(6)]+[(j,7+i) for i in range(5) for j in (i,6)]
    es += [e for j,e in enumerate(I.combinations(range(7,12),2)) if m>>j&1]
    for i,j in es:g[i]|=1<<j;g[j]|=1<<i
    return tuple(g)
ROOT=((tuple(range(5)),6),)+tuple((tuple(j for j in range(6) if j!=i),7+i) for i in range(5))
def add(g,a):
    return tuple(x|((a>>i&1)<<len(g)) for i,x in enumerate(g))+(a,)
def paths(g,cap):
    assert len(g)<64
    U=ct.c_uint64;n=len(g);out=(ct.c_ubyte*(8*cap))()
    k=lib.paths((U*n)(*g),n,cap,out)
    return [tuple(out[8*i:8*i+8]) for i in range(k)]
def checked(g,p):
    return len(p)==len(set(p))==8 and all(bool(g[p[i]]>>p[j]&1)==(j==i+1)
               for i in range(8) for j in range(i+1,8))

def instance(g,states):
    n=len(g);nb=[x|1<<i for i,x in enumerate(g)];opt=[tuple(bits(x)) for x in nb];ob={}
    for C,r in states:
        assert len(C)==5 and all(not nb[c]>>r&1 for c in C)
        for M in I.product(*(opt[c] for c in C)):
            cov=d=0
            for j in M:cov|=nb[j];d|=1<<j
            if not nb[r]&~cov:ob.setdefault((r,d),(C,M))
    @lru_cache(None)
    def good(t):return not paths(add(g,t),1)
    raw={}
    for r,d in ob:
        a=((1<<n)-1)^d^(1<<r);x=a;ls=[]
        assert not d>>r&1
        while True:
            t=x|1<<r
            if good(t):ls.append(t)
            if not x:break
            x=(x-1)&a
        raw[r,d]=tuple(reversed(ls))
    ks=sorted(raw,key=lambda k:(len(raw[k]),k[0],tuple(bits(k[1]))))
    return ob,raw,ks

# Rebuild a nonincremental proof, then replay each addition by reverse unit
# propagation. Ignore deletions (strengthening the replay database is safe).
def rup(cnf):
    with Solver(name='g4',bootstrap_with=cnf,with_proof=True) as prover:
        assert not prover.solve()
        proof=prover.get_proof()
    def read(line):
        return list(map(int,line.split()[:-1]))
    with Solver(name="m22",bootstrap_with=cnf) as ck:
        count=0
        for line in proof:
            if line.startswith("d"):continue
            c=read(line)
            ok,_=ck.propagate(assumptions=[-x for x in c])
            assert not ok,("non-RUP",c)
            ck.add_clause(c);count+=1
        assert not ck.propagate()[0]
    return count

def run(g,states,seconds=8,maxslots=36):
    n=len(g);ob,raw,ks=instance(g,states)
    deadline=time.monotonic()+seconds
    used=[];dom=[];xs=[];edge={};aux={};trace=[];cnf=[];clauses=set()
    rounds=0;nv=0;hist=Counter()
    def new():
        nonlocal nv
        nv+=1;return nv
    with Solver(name="g4") as s:
        def clause(c):
            c=list(c);cnf.append(c);s.add_clause(c)
        def activate(k):
            # All other demands remain pending and are rechecked on every
            # path-free assignment. Supersets are not dropped on branching.
            i=len(used);used.append(k);D=raw[k];dom.append(D)
            x=[new() for _ in D];xs.append(x);clause(x)
            for a,b in I.combinations(x,2):clause([-a,-b])
            for j in range(i):edge[j,i]=new()
        def mismatch(i,mask,pat):
            D=dom[i];x=xs[i]
            same=tuple(j for j,t in enumerate(D) if t&mask==pat)
            assert same
            if len(same)==len(D):return []
            if len(same)==1:return [-x[same[0]]]
            diff=[x[j] for j,t in enumerate(D) if t&mask!=pat]
            if len(diff)<=2:return diff
            key=(i,same)
            if key not in aux:
                v=new();aux[key]=v
                for j in same:clause([-x[j],v])
                clause([-v]+[x[j] for j in same])
            return [-aux[key]]
        if not ks:return ("MODEL",[],list(g))
        activate(ks[0])
        last_acc=0
        while time.monotonic()<deadline:
            if not s.solve():
                proof=rup(cnf)
                return ("closed",len(used),rounds,sorted(hist.items()),proof,
                        [(k[0],ob[k][0],ob[k][1],len(raw[k])) for k in used])
            rounds+=1
            model={v for v in s.get_model() if v>0}
            chosen=[next(t for t,x in zip(D,X) if x in model) for D,X in zip(dom,xs)]
            h=g
            for i,t in enumerate(chosen):
                h=add(h,t|sum(1<<(n+j) for j in range(i) if edge[j,i] in model))
            ps=paths(h,80)
            if not ps:
                last_acc=len(used)
                missing=next((k for k in ks if not any(t>>k[0]&1 and not t&k[1] for t in chosen)),None)
                if missing is None:
                    return ("MODEL",chosen,list(h))
                if len(used)>=maxslots:return ("slot-limit",len(used),rounds,len(trace))
                assert missing not in used
                activate(missing)
                continue
            before=len(trace)
            for p in ps:
                assert checked(h,p)
                slot=sorted(v-n for v in p if v>=n)
                assert len(slot)>=2
                named=sum(1<<v for v in p if v<n)
                c=[]
                for i in slot:c+=mismatch(i,named,chosen[i]&named)
                for i,j in I.combinations(slot,2):
                    v=edge[i,j];c.append(-v if v in model else v)
                key=tuple(sorted(c))
                if key not in clauses:
                    clauses.add(key);clause(c)
                    # The order and fixed domains determine the clause exactly.
                    trace.append(p);hist[len(slot)]+=1
            assert len(trace)>before
        return ("budget",len(used),last_acc,rounds,sorted(hist.items()))

with tempfile.TemporaryDirectory() as td:
    w=Path(td);(w/"p.cc").write_text(cpp)
    subprocess.run(["c++","-O3","-std=c++17","-shared","-fPIC",str(w/"p.cc"),"-o",str(w/"p.so")],check=True)
    lib=ct.CDLL(str(w/"p.so"))
    lib.paths.argtypes=[ct.POINTER(ct.c_uint64),ct.c_int,ct.c_int,ct.POINTER(ct.c_ubyte)]
    lib.paths.restype=ct.c_int
    start=time.monotonic();summary=Counter()
    for m in (23,1023,27,1022,31,1020,38,1007,943,95,511,639,895,255,831,447,127,959,563,803,75,47,63,79,165,191,361,239,975,879,941,937,911,909,905):
        if time.monotonic()-start>242:break
        res=run(seed(m),ROOT)
        summary[res[0]]+=1
        print("mask",m,res,flush=True)
    print("summary",summary,"seconds",round(time.monotonic()-start,1))
```
