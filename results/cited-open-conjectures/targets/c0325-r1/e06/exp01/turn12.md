```python
from itertools import combinations as C
from pathlib import Path
from tempfile import mkdtemp
from hashlib import sha256
from collections import Counter
import gzip, shutil, subprocess, time, zlib, base64
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# Independently audit the large-class exclusions. Fix the initial color word
# BEFORE generating CNF. Labels are in increasing initial wire order, so the
# order after t layers needs no guessed determinant or parity auxiliary:
# i still precedes j iff their crossing has not happened by t.
root=Path(mkdtemp(prefix="nice18_proofs_",dir="."))
start=time.monotonic()
checker=r'''
#include <algorithm>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
struct RUP {
    vector<vector<int>> clauses,watch;
    vector<int> val,trail;
    bool inconsistent=false;
    int head=0;
    RUP(int n):watch(2*n+2),val(n+1){}
    static int idx(int x){return 2*abs(x)+(x<0);}
    int value(int x){return x>0?val[x]:-val[-x];}
    bool enqueue(int x){
        if(value(x))return value(x)>0;
        val[abs(x)]=x>0?1:-1;trail.push_back(x);return true;
    }
    bool propagate(){
        while(head<(int)trail.size()){
            int f=-trail[head++];
            auto& w=watch[idx(f)];
            for(size_t i=0;i<w.size();){
                auto& c=clauses[w[i]];
                if(c[1]==f)swap(c[0],c[1]);
                if(c[0]!=f)abort();
                if(value(c[1])>0){i++;continue;}
                size_t k=2;while(k<c.size()&&value(c[k])<0)k++;
                if(k<c.size()){
                    swap(c[k],c[0]);watch[idx(c[0])].push_back(w[i]);
                    w[i]=w.back();w.pop_back();
                }else{
                    if(!enqueue(c[1]))return false;
                    i++;
                }
            }
        }
        return true;
    }
    void insert(const vector<int>& c){
        if(inconsistent)return;
        vector<int>d;
        for(int x:c){if(value(x)>0)return;if(!value(x))d.push_back(x);}
        if(d.empty()){inconsistent=true;return;}
        if(d.size()==1){inconsistent=!enqueue(d[0])||!propagate();return;}
        int id=clauses.size();
        watch[idx(d[0])].push_back(id);watch[idx(d[1])].push_back(id);
        clauses.push_back(move(d));
    }
    bool rup(const vector<int>&c){
        if(inconsistent)return true;
        int n=trail.size();
        bool ok=true;for(int x:c)if(!enqueue(-x)){ok=false;break;}
        if(ok)ok=propagate();
        while((int)trail.size()>n){val[abs(trail.back())]=0;trail.pop_back();}
        head=n;return !ok;
    }
};
int main(int argc,char**argv){
    ifstream f(argv[1]),p(argv[2]);string s;int n,m;
    f>>s;if(s!="p")return 2;f>>s>>n>>m;if(s!="cnf")return 2;
    RUP ck(n);
    for(int k=0;k<m;k++){
        vector<int>c;int x;while(f>>x&&x)c.push_back(x);
        if(!f)return 2;ck.insert(c);
    }
    int rows=0;bool end=false;
    while(getline(p,s)){
        if(s.empty()||s[0]=='d')continue; // Retaining deletions only strengthens UCP.
        istringstream in(s);vector<int>c;int x;
        while(in>>x&&x){if(abs(x)>n)return 3;c.push_back(x);}
        if(!in||!ck.rup(c)){cerr<<"not RUP at addition "<<rows+1<<endl;return 3;}
        rows++;ck.insert(c);if(c.empty()){end=true;break;}
    }
    if(!end||!ck.inconsistent)return 4;
    cout<<rows<<endl;
}
'''
(root/"check.cpp").write_text(checker)
exe=(root/"check").resolve()
subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17",
                str(root/"check.cpp"),"-o",str(exe)],check=True)

def build(a,b,m,mask):
    d=a-m;n=d+b;W=tuple(range(n))
    R=tuple(i for i in W if mask>>i&1)
    B=tuple(i for i in W if not mask>>i&1)
    assert len(R)==d
    K=m+d*(b-m-1)
    pool=IDPool();one=pool.id("one");F=[[one]]
    def add(*c):
        s=set(c)
        if one in s or any(-i in s for i in s):return
        s.discard(-one);F.append(sorted(s))
    def and2(x,y):
        u=pool.id();add(-u,x);add(-u,y);add(u,-x,-y);return u
    A=[None]+[pool.id(("anchor",t)) for t in range(1,K+1)]
    F.extend(CardEnc.equals(A[1:],m,vpool=pool,encoding=EncType.seqcounter).clauses)
    hit={};by={};parallel={}
    def at(i,j,t):return hit[min(i,j),max(i,j),t]
    for i,j in C(W,2):
        # A p-parallel class must be a monochromatic initial interval.
        can=all((v in R)==(i in R) for v in range(i+1,j+1))
        z=parallel[i,j]=pool.id(("parallel",i,j)) if can else -one
        by[i,j,0]=-one
        for t in range(1,K+1):
            u=by[i,j,t-1]
            v=by[i,j,t]=pool.id(("by",i,j,t)) if t<K else -z
            h=hit[i,j,t]=pool.id(("at",i,j,t))
            add(-u,v);add(-h,-u);add(-h,v);add(u,-v,h)
    def equiv(x,y,z):
        add(-x,-y,z);add(-x,-z,y);add(-y,-z,x)
    for i,j,k in C(W,3):
        equiv(parallel[i,j],parallel[i,k],parallel[j,k])
        for t in range(1,K+1):
            # Inversion sets are precisely the transitive permutations.
            u,v,w=by[i,j,t],by[j,k,t],by[i,k,t]
            add(-u,-v,w);add(u,v,-w)
            equiv(at(i,j,t),at(j,k,t),at(i,k,t))
    unsafe={i:[] for i in W}
    for t in range(1,K+1):
        H=A[t]
        active=[]
        for r in R:
            U=[at(r,x,t) for x in B]
            act=pool.id();active.append(act)
            for u in U:add(-u,act)
            add(-act,*U);add(-H,act)
            for u,v in C(U,2):
                add(-H,-u,-v)
                unsafe[r].append(and2(u,v))
            if b==m+2:
                for u in U:add(H,-u,*(v for v in U if v!=u))
                for u,v,w in C(U,3):add(H,-u,-v,-w)
        for x in B:
            U=[at(r,x,t) for r in R]
            unsafe[x].extend(and2(H,u) for u in U)
            unsafe[x].extend(and2(u,v) for u,v in C(U,2))
        add(-H,*(at(x,y,t) for x,y in C(B,2)))
        for x,y in C(B,2):
            u=at(x,y,t)
            add(-u,H,*(at(r,x,t) for r in R))
            for r,s in C(R,2):add(-u,-at(r,x,t),-at(s,x,t))
        for r,s in C(R,2):
            add(-at(r,s,t),*(at(r,x,t) for x in B))
        # Unmarked crossings can be scheduled separately, including when
        # originally simultaneous at disjoint blocks.
        for (r,u),(s,v) in C(list(zip(R,active)),2):
            if b==m+2:add(H,-u,-v)
            else:add(H,-u,-v,at(r,s,t))
        if b==m+2:add(H,*active)
    for U in unsafe.values():add(*U)
    return pool.top,F

def serialize(n,F):
    return (f"p cnf {n} {len(F)}\n"+
            "".join(" ".join(map(str,c))+" 0\n" for c in F)).encode()
manifest=[];smallest=None
for a,b,m in [(9,8,6),(8,9,6),(9,8,5)]:
    n=a+b-m
    masks=[v for v in range(1<<n) if v.bit_count()==a-m and
           v<=int(f"{v:0{n}b}"[::-1],2)]
    results=Counter();unresolved=[];totals=[0,0];t0=time.monotonic()
    for pos,mask in enumerate(masks):
        if time.monotonic()-start>253:
            unresolved+=masks[pos:];break
        nv,F=build(a,b,m,mask)
        stem=f"{a}_{b}_{m}_{mask}"
        dim=serialize(nv,F)
        with Solver(name="g4",bootstrap_with=F,with_proof=True) as s:
            s.conf_budget(18000)
            res=s.solve_limited()
            if res is None:
                unresolved.append(mask);continue
            if res:raise AssertionError(("SAT: inspect this word",stem))
            proof=("\n".join(s.get_proof())+"\n").encode()
        cf=root/(stem+".cnf");pf=root/(stem+".drup")
        cf.write_bytes(dim);pf.write_bytes(proof)
        q=subprocess.run([str(exe),str(cf),str(pf)],text=True,capture_output=True)
        if q.returncode:raise AssertionError((stem,q.returncode,q.stderr,proof[-120:]))
        count=int(q.stdout);results["independently verified UNSAT"]+=1
        cd,pd=sha256(dim).hexdigest(),sha256(proof).hexdigest()
        manifest.append(f"{stem} {nv} {len(F)} {count} {cd} {pd}")
        totals[0]+=count;totals[1]+=len(proof)
        (root/(stem+".cnf.gz")).write_bytes(gzip.compress(dim,compresslevel=1,mtime=0))
        (root/(stem+".drup.gz")).write_bytes(gzip.compress(proof,compresslevel=1,mtime=0))
        cf.unlink();pf.unlink()
        size=len(zlib.compress(proof,9)) if len(proof)<5000 else 5000
        if smallest is None or size<smallest[0]:smallest=size,stem,proof
    print((a,b,m),"initial-word orbits",len(masks),dict(results),
          "verified additions/ASCII bytes",totals,"seconds",round(time.monotonic()-t0,1),
          "unresolved",unresolved,flush=True)
text=("\n".join(manifest)+"\n").encode()
(root/"manifest.txt").write_bytes(text)
print("Proof directory",root,"manifest entries/hash",len(manifest),sha256(text).hexdigest())
if smallest and smallest[0]<1800:
    _,stem,pr=smallest
    print("Smallest portable checked proof",next(x for x in manifest if x.startswith(stem+" ")),
          "DRUP zlib-base64",base64.b64encode(zlib.compress(pr,9)).decode())
```
