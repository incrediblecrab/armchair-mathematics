```python
from itertools import combinations
from functools import lru_cache
from threading import Timer
from time import monotonic
from tempfile import TemporaryDirectory
from pathlib import Path
import hashlib, shutil, subprocess
from pysat.formula import CNF, IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4, Minisat22

start = monotonic()
V = range(22)
pairs = list(combinations(V,2))
B = {2:3,3:5,4:8,5:10,6:13,7:15,8:18,9:20}
facts = {
    4:[(0,1),(0,2),(5,6)],5:[(7,8)],
    6:[(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(8,11),(9,10),(9,11),(10,11)],
    7:[(12,13)],
    8:[(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),(1,4),(1,5),(2,3),
       (2,4),(11,16),(12,15),(12,16),(13,14),(13,15),(13,16),(14,15),(14,16),(15,16)],
    9:[(17,18)]}

# Forward RUP only. Retain all original clauses and permanent root
# implications; remove matching learned clauses on deletion. Bounded
# memory without throwing away the reason for previously established units.
cpp = r'''
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
struct DB {
    vector<signed char> val;
    vector<vector<int>> watch, clauses;
    unordered_multimap<uint64_t,int> learned;
    vector<int> trail;
    size_t head=0;
    bool bad=false;
    DB(int n): val(n+1,0),watch(2*n+2) {}
    int ix(int l) const { return 2*abs(l)+(l<0); }
    int status(int l) const {return l<0?-val[-l]:val[l];}
    bool push(int l) {
        if(status(l)) return status(l)>0;
        val[abs(l)]=l>0?1:-1; trail.push_back(l); return true;
    }
    bool prop() {
        while(head<trail.size()){
            int u=-trail[head++];
            auto &w=watch[ix(u)];
            for(size_t i=0;i<w.size();){
                int id=w[i]; auto &c=clauses[id];
                if(c.empty()){ w[i]=w.back(); w.pop_back(); continue; }
                if(c[0]==u) swap(c[0],c[1]);
                if(c[1]!=u) throw runtime_error("stale live watch");
                if(status(c[0])>0){++i;continue;}
                size_t j=2;
                while(j<c.size() && status(c[j])<0) ++j;
                if(j<c.size()){
                    swap(c[1],c[j]); watch[ix(c[1])].push_back(id);
                    w[i]=w.back(); w.pop_back();
                } else {
                    if(!push(c[0])) return false;
                    ++i;
                }
            }
        }
        return true;
    }
    uint64_t key(const vector<int>&c) {
        uint64_t a=0;
        for(int v:c){
            uint64_t x=uint32_t(v); x+=0x9e3779b97f4a7c15ULL;
            x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
            x=(x^(x>>27))*0x94d049bb133111ebULL; a+=x^(x>>31);
        }
        return a;
    }
    void add(const vector<int>&c,bool learn){
        if(bad) return;
        vector<int> a;
        for(int l:c){ if(status(l)>0) return; if(!status(l)) a.push_back(l); }
        if(a.empty()){bad=true;return;}
        if(a.size()==1){bad=!push(a[0])||!prop();return;}
        int id=clauses.size();
        watch[ix(a[0])].push_back(id);watch[ix(a[1])].push_back(id);
        clauses.emplace_back(move(a));
        if(learn) learned.emplace(key(c),id);
    }
    void del(const vector<int>&c){
        // Even a hash collision could only DROP a proved clause, weakening
        // propagation. No deletion ever inserts a clause or implies a unit.
        auto it=learned.find(key(c));
        if(it!=learned.end()){vector<int>().swap(clauses[it->second]);learned.erase(it);}
    }
    bool rup(const vector<int>&c){
        if(bad) return true;
        size_t mark=trail.size();
        bool ok=true;
        for(int l:c) if(!push(-l)){ok=false;break;}
        if(ok) ok=prop();
        while(trail.size()>mark){val[abs(trail.back())]=0;trail.pop_back();}
        head=mark; return !ok;
    }
};
int main(int argc,char**argv){
    if(argc!=3)return 2;
    ifstream in(argv[1]);string line;int n=0,m=0;
    while(getline(in,line)) if(!line.empty()&&line[0]=='p'){
        string p,cnf;istringstream s(line);s>>p>>cnf>>n>>m;break;
    }
    if(!n||!m)return 2;
    DB db(n);vector<int> c;int x;int nc=0;
    while(in>>x){if(x){if(abs(x)>n)return 2;c.push_back(x);}else{db.add(c,false);c.clear();++nc;}}
    if(nc!=m||!c.empty())return 2;
    ifstream pf(argv[2]);unsigned long long cnt=0;
    while(getline(pf,line)){
        const char* s=line.c_str();if(!*s)continue;
        bool del=*s=='d';if(del)++s;c.clear();
        for(;;){
            while(*s==' '||*s=='\t'||*s=='\r')++s;
            if(!*s)return 2;
            int sign=1;if(*s=='-'){sign=-1;++s;}
            if(*s<'0'||*s>'9')return 2;
            int v=0;while(*s>='0'&&*s<='9'){v=10*v+(*s-'0');++s;}
            if(!v)break;
            if(v>n)return 2;c.push_back(sign*v);
        }
        if(del){db.del(c);continue;}
        ++cnt;
        if(!db.rup(c)){cerr<<"non-RUP "<<cnt<<endl;return 1;}
        if(c.empty()){cout<<"verified RUP additions through empty "<<cnt<<endl;return 0;}
        db.add(c,true);
    }
    if(db.bad){cout<<"verified root contradiction "<<cnt<<endl;return 0;}
    return 3;
}
'''

def build(l,r,mode):
    f,p=CNF(),IDPool()
    E={q:p.id() for q in pairs}
    def edge(i,j): return E[min(i,j),max(i,j)]
    def add(*c): f.append(list(c))
    def cap(xs,b):
        if len(xs)>b:
            f.extend(CardEnc.atmost(xs,bound=b,vpool=p,encoding=EncType.seqcounter).clauses)
    for i,j,h in combinations(V,3):
        add(-E[i,j],-E[i,h],-E[j,h])
    for i in V: cap([edge(i,j) for j in V if i!=j],9)
    for i,j in pairs:
        if mode==12:
            if i!=0 and j!=21 and not(j<=3 or i>=18): continue
        else:
            if i!=0 and j>=l and i<22-r: continue
        ws=[]
        for h in V:
            if h in (i,j): continue
            if mode==16 and ((i<l and h<l) or (j>=22-r and h>=22-r)): continue
            w=p.id();ws.append(w)
            add(-w,edge(i,h));add(-w,edge(j,h))
        add(E[i,j],*ws)
    ws=[]
    for i,j in combinations(range(1,22),2):
        if mode==16 and (j<l or i>=22-r):continue
        w=p.id();ws.append(w);add(-w,-E[0,i]);add(-w,-E[0,j]);add(-w,E[i,j])
    add(*ws)

    I,M,D,T={},{},{},{}
    for span in range(1,22):
        for i in range(22-span):
            j=i+span
            w=D[i,j]=p.id()
            terms=[E[i,j]]+([D[i+1,j],D[i,j-1]] if span>1 else [])
            for h in terms:add(-h,w)
            add(-w,*terms)
            if mode==12 and span>=9:add(w)
            for k in range(2,min(10,span+1)+1):
                for d in (0,1):
                    a,b=(i,j-1) if d==0 else (i+1,j)
                    c,h=(i+1,j) if d==0 else (i,j-1)
                    z=I[k,d,i,j]=p.id();m=M[k,d,i,j]=p.id()
                    add(-z,m)
                    if k==10:add(-m)
                    elif span+1>=B[k]:add(m)
                    old=I.get((k,d,a,b))
                    omit=[old] if old else []
                    if old:
                        add(-old,z);add(-M[k,d,c,h],m);add(-M[k,d,a,b],m)
                        add(-m,z,M[k,d,c,h])
                    else:add(-m,z)
                    add(-z,*omit,-E[i,j])
                    if k==2:add(E[i,j],z)
                    else:
                        tail=I[k-1,1-d,c,h]
                        add(E[i,j],-tail,z);add(-z,*omit,tail)
                        if mode==12:add(-z,I[k-1,d,i,j])
                        add(-m,M[k-1,d,i,j]);add(-m,M[k-1,1-d,i,j])
                    if mode==12 and k in facts and span+1==B[k]-1:
                        vs=list(range(i,j+1))[::1 if d==0 else -1]
                        for u,v in facts[k]:add(m,-edge(vs[u],vs[v]))
    for i,j in pairs:
        for c in range(i+1,j+1):
            for k in range(2,10):
                if i<c-1 and (k,1,c,j) in M:
                    add(-D[i,c-1],-M[k,1,c,j],M[k+1,0,i,j])
                if c<j and (k,0,i,c-1) in M:
                    add(-D[c,j],-M[k,0,i,c-1],M[k+1,1,i,j])
    for k in range(2,10):
        for d in (0,1):
            for i,j in pairs:
                s,o=(i,22-j) if d==0 else (21-j,i+1)
                if s<(k-1)//2 or o<k//2:continue
                z=T[k,d,i,j]=p.id()
                if k==2:add(E[i,j],z)
                else:
                    a,b=(i-1,j) if d==0 else (i,j+1)
                    h=T.get((k-1,1-d,a,b))
                    if h:add(E[i,j],-h,z)
                    if mode==12:add(-z,T[k-1,d,i,j])
                a,b=(i,j-1) if d==0 else (i+1,j)
                h=I.get((11-k,d,a,b))
                if h:add(-z,-h)
    for (k,d,i,j),z in T.items():
        a,b=(i,j+1) if d==0 else (i-1,j)
        h=T.get((k,d,a,b))
        if h:add(-h,z)

    if mode==12:
        def forb(vs,zs,t):
            length=len(vs);cap(zs,B[t]-1)
            if t<=4:
                zig=[h//2 if h%2==0 else t-1-h//2 for h in range(t)]
                for sub in combinations(range(length),t):
                    add(*[-zs[h] for h in sub],
                        *[edge(vs[sub[a]],vs[sub[b]]) for a,b in zip(zig,zig[1:])])
            m=B[t]-1
            if t not in facts or length<m:return
            @lru_cache(None)
            def marks(lo,hi,q):
                if q==0:return ()
                if hi-lo==q:return tuple(zs[lo:hi])
                z=p.id()
                add(*[-h for h in marks(lo,hi-1,q)],z)
                add(-zs[hi-1],*[-h for h in marks(lo,hi-1,q-1)],z)
                return (z,)
            for a,b in facts[t]:
                for da in range(length-m+1):
                    for db in range(da,length-m+1):
                        i,j=a+da,b+db
                        cond=(*marks(0,i,a),zs[i],*marks(i+1,j,b-a-1),
                              zs[j],*marks(j+1,length,m-1-b))
                        add(*[-h for h in cond],-edge(vs[i],vs[j]))
            marks.cache_clear()
        for c in range(1,22):
            for d in (0,1):
                vs=list(range(c)) if d==0 else list(range(21,c-1,-1))
                for k in range(2,10):
                    tips=[(v,T[(k,0,v,c) if d==0 else (k,1,c-1,v)]) for v in vs
                          if ((k,0,v,c) if d==0 else (k,1,c-1,v)) in T]
                    if tips:
                        vertices,indicators=map(list,zip(*tips))
                        forb(vertices,indicators,11-k)
        one=p.id();add(one)
        for d in (0,1):
            for h in V:
                vs=list(range(h+1)) if d==0 else list(range(21,h-1,-1))
                for k in range(4,10):
                    if len(vs)<B[k]-1:continue
                    zs=[-I[k,d,min(v,h),max(v,h)] if abs(v-h)+1>=k else one for v in vs]
                    if len(vs)<=B[k]+1:forb(vs,zs,k)
                    else:
                        f.extend(CardEnc.atleast([-z for z in zs if z!=one],bound=len(vs)-B[k]+1,
                                                 vpool=p,encoding=EncType.seqcounter).clauses)
        for q in list(combinations(range(3),2))+list(combinations(range(19,22),2)):
            add(-E[q])
        if (l,r)==(3,3):
            add(D[0,3]);add(D[18,21])
        else:
            for a,b in pairs:
                if b<l or a>=22-r:add(-E[a,b])
            add(D[0,l]);add(D[21-r,21])
    else:
        for i,j in pairs:
            if j<l or i>=22-r:add(-E[i,j])
        add(*[E[i,l] for i in range(l)])
        add(*[E[21-r,j] for j in range(22-r,22)])
        for L,vs in ((l,list(V)),(r,list(reversed(V)))):
            outside=vs[L:];masks={}
            for size in range(1,L+1):
                for U in combinations(range(L),size):
                    best=len(outside)
                    for s in range(1,min(5,size)+1):
                        if 2*s+L-1-U[s-1]>=10:best=min(best,s-1)
                        best=min(best,s+B[10-2*s]-1 if s<5 else 4)
                    row=[]
                    for h in outside:
                        if size==1:z=-edge(vs[U[0]],h)
                        else:
                            prev=masks[U[:-1],h];w=-edge(vs[U[-1]],h);z=p.id()
                            add(-prev,-w,z);add(-z,prev);add(-z,w)
                        masks[U,h]=z;row.append(z)
                    cap(row,best)
                    bound=9-size
                    if best<=bound or size<2:continue
                    comp=[h for h in range(L) if h not in U]
                    for S in [(h,) for h in comp]+list(combinations(comp,3)):
                        mark=[]
                        for h,z in zip(outside,row):
                            q=p.id();mark.append(q)
                            ss=[edge(vs[u],h) for u in S]
                            for votes in combinations(ss,len(S)//2+1):
                                add(-z,*[-x for x in votes],q)
                        cap(mark,bound)
    return f,E

def digest(path):
    with path.open("rb") as fp:return hashlib.file_digest(fp,"sha256").hexdigest()

def recount(E,model):
    blue={ij for ij,z in E.items() if z in model}
    def b(i,j):return (min(i,j),max(i,j)) in blue
    for i,j in pairs:
        if not b(i,j) and not any(b(i,v) and b(j,v) for v in V):blue.add((i,j))
    print("Saturated BLUE",sorted(blue),flush=True)
    t=(0,9,1,8,2,7,3,6,4,5); orders=(t,tuple(9-i for i in t))
    hits=[0,0];ten=tri=triples=0
    for vs in combinations(V,10):
        ten+=1
        for d,o in enumerate(orders):
            hits[d]+=not any(b(vs[a],vs[c]) for a,c in zip(o,o[1:]))
    for i,j,k in combinations(V,3):
        triples+=1;tri+=b(i,j) and b(i,k) and b(j,k)
    print("ten-subsets direct reflection triples triangles",ten,*hits,triples,tri,flush=True)
    assert (ten,*hits,triples,tri)==(646646,0,0,1540,0)

with TemporaryDirectory(prefix="root22_rup_") as tmp:
    w=Path(tmp);src=w/"rup.cpp";binary=w/"rup";cnf=w/"instance.cnf";pf=w/"proof.drup"
    compiler=shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    if compiler:
        src.write_text(cpp,encoding="ascii")
        subprocess.run([compiler,"-O3","-std=c++17",str(src),"-o",str(binary)],check=True)
        cnf.write_text("p cnf 2 4\n1 2 0\n-1 2 0\n1 -2 0\n-1 -2 0\n",encoding="ascii")
        pf.write_text("0\n",encoding="ascii")
        assert subprocess.run([str(binary),str(cnf),str(pf)],capture_output=True).returncode==1
        pf.write_text("1 0\n0\n",encoding="ascii")
        subprocess.run([str(binary),str(cnf),str(pf)],check=True)
    for l,r,mode,seconds,expected in [
        (3,3,12,65,"fd6a762e0f129b0af810275ed2a9b74f3c2c46bf49ef8dbc3d8697ff7b39d674"),
        (7,7,16,125,"8294f2272a87b6e24ec8e8d0e239ace4ef9b40caa2b5a80c4361ddcec6680ee2"),
        (3,4,12,40,None),(4,3,12,40,None)]:
        if monotonic()>start+267:break
        f,E=build(l,r,mode);f.to_file(str(cnf));ch=digest(cnf)
        print((l,r),"CNF",f.nv,len(f.clauses),ch,flush=True)
        if expected:assert ch==expected
        with Glucose4(bootstrap_with=f.clauses,with_proof=True) as s:
            timer=Timer(max(.2,min(seconds,start+275-monotonic())),s.interrupt);timer.start()
            try:ans=s.solve_limited(expect_interrupt=True)
            finally:timer.cancel();timer.join()
            print((l,r),"status",ans,"conflicts",s.accum_stats()["conflicts"],
                  "elapsed",round(monotonic()-start,2),flush=True)
            if ans is True:
                recount(E,set(s.get_model()));break
            if ans is None:continue
            s.prfile.seek(0)
            with pf.open("wb") as out:shutil.copyfileobj(s.prfile,out)
        print((l,r),"proof",digest(pf),flush=True)
        if compiler:
            try:
                subprocess.run([str(binary),str(cnf),str(pf)],check=True,
                               timeout=max(1,start+290-monotonic()))
            except subprocess.TimeoutExpired:
                print((l,r),"proof not fully checked",flush=True);break
        else:
            with Minisat22(bootstrap_with=f.clauses) as chk,pf.open("rb") as stream:
                bad=not chk.propagate()[0];cnt=0
                for line in stream:
                    if line.startswith(b"d"):continue
                    c=list(map(int,line.split()));assert c.pop()==0
                    assert bad or not chk.propagate(assumptions=[-u for u in c])[0]
                    cnt+=1
                    if not c:break
                    if not bad:bad=not chk.add_clause(c,no_return=False)
                    if cnt%2048==0 and monotonic()>start+289:
                        print("RUP incomplete",cnt,flush=True);raise SystemExit
                else:assert bad
                print("verified RUP additions",cnt,flush=True)
        print("VERIFIED exact end lengths",l,r,"elapsed",round(monotonic()-start,2),flush=True)
```
