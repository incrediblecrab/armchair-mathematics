```python
from itertools import combinations
from pathlib import Path
from tempfile import mkdtemp
from hashlib import sha256
from shutil import which
from time import monotonic
import gzip, subprocess
from pysat.solvers import Glucose4

out = Path(mkdtemp(prefix="pentagon-rup-replay-"))
# Unlike periodically rebuilding a solver, this checker never discards a
# proved root implication. Every addition is checked by unit propagation;
# deletions are only a performance hint, never a source of implications.
checker = r'''
#include <algorithm>
#include <cassert>
#include <cstdlib>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
struct Watch {int c,block;};
struct RUP {
    vector<vector<int>> db;
    vector<vector<Watch>> w;
    vector<int> val, trail;
    vector<char> dead;
    unordered_map<uint64_t,int> learned;
    size_t head=0;
    bool consistent=true;
    explicit RUP(int n): w(2*n+2),val(n+1) {}
    static int idx(int p){return 2*abs(p)+(p<0);}
    int sign(int p) const{return p>0?val[p]:-val[-p];}
    bool setlit(int p){
        int v=sign(p); if(v)return v>0;
        val[abs(p)]=(p>0)?1:-1;trail.push_back(p);return true;
    }
    bool prop(){
        while(head<trail.size()){
            int f=-trail[head++];
            auto &a=w[idx(f)];
            size_t k=0;
            for(size_t j=0;j<a.size();++j){
                Watch z=a[j];
                if(dead[z.c])continue;
                if(sign(z.block)>0){a[k++]=z;continue;}
                auto &c=db[z.c];
                if(c[0]==f)swap(c[0],c[1]);
                assert(c[1]==f);
                z.block=c[0];
                if(sign(c[0])>0){a[k++]=z;continue;}
                size_t h=2;while(h<c.size()&&sign(c[h])<0)++h;
                if(h<c.size()){
                    swap(c[1],c[h]);
                    w[idx(c[1])].push_back({z.c,c[0]});
                    continue;
                }
                a[k++]=z;
                if(!setlit(c[0])){
                    for(++j;j<a.size();++j)a[k++]=a[j];
                    a.resize(k);return false;
                }
            }
            a.resize(k);
        }
        return true;
    }
    bool rup(const vector<int>& c){
        if(!consistent)return true;
        assert(head==trail.size());
        size_t root=head;
        bool ok=true;
        for(int p:c)if(!setlit(-p)){ok=false;break;}
        if(ok)ok=prop();
        while(trail.size()>root){val[abs(trail.back())]=0;trail.pop_back();}
        head=root;
        return !ok;
    }
    static uint64_t key(const vector<int>& c){
        uint64_t k=0;
        for(int p:c){
            uint64_t x=idx(p)+0x9e3779b97f4a7c15ULL;
            x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
            x=(x^(x>>27))*0x94d049bb133111ebULL;
            k+=x^(x>>31);
        }
        return k;
    }
    void add(vector<int> c,bool learned_clause){
        if(!consistent)return;
        size_t k=0;
        for(int p:c){
            if(sign(p)>0)return;
            if(sign(p)==0)c[k++]=p;
        }
        // Root-false literals can be dropped permanently because roots persist.
        c.resize(k);
        if(k==0){consistent=false;return;}
        if(k==1){consistent=setlit(c[0])&&prop();return;}
        int id=db.size();
        if(learned_clause)learned[key(c)]=id;
        w[idx(c[0])].push_back({id,c[1]});
        w[idx(c[1])].push_back({id,c[0]});
        db.push_back(move(c));dead.push_back(false);
    }
    void del(const vector<int>& c){
        auto it=learned.find(key(c));
        if(it!=learned.end()){dead[it->second]=true;learned.erase(it);}
    }
};
static vector<int> parse(const string& s,size_t p){
    vector<int> c;
    for(;;){
        while(p<s.size()&&s[p]<=' ')++p;
        assert(p<s.size());
        bool neg=s[p]=='-';p+=neg;
        int n=0;
        assert(s[p]>='0'&&s[p]<='9');
        while(p<s.size()&&s[p]>='0'&&s[p]<='9')n=10*n+(s[p++]-'0');
        if(!n)return c;
        c.push_back(neg?-n:n);
    }
}
int main(int argc,char**argv){
    ifstream in(argv[1]), pf(argv[2]);
    string line,p,fmt;int nv,nc;
    getline(in,line);istringstream(line)>>p>>fmt>>nv>>nc;
    assert(p=="p"&&fmt=="cnf"&&nv>0);
    RUP v(nv);
    for(int i=0;i<nc;++i){assert(getline(in,line));v.add(parse(line,0),false);}
    long long n=0, dels=0;
    while(getline(pf,line)){
        bool d=line[0]=='d';
        auto c=parse(line,d?1:0);
        if(d){if(argc==3)v.del(c);++dels;continue;}
        if(!v.rup(c)){cerr<<"non-RUP at addition "<<n+1<<"\n";return 2;}
        ++n;
        if(c.empty()){
            cout<<"verified RUP additions "<<n<<" deletions encountered "<<dels<<"\n";
            return 0;
        }
        v.add(move(c),true);
    }
    cerr<<"missing empty clause\n";return 3;
}
'''
(out/"checker.cpp").write_text(checker)
compiler = which("c++") or which("g++")
assert compiler
subprocess.run([compiler,"-O3","-std=c++17",str(out/"checker.cpp"),"-o",str(out/"checker")],check=True)
print("directory",out,"checker SHA256",sha256(checker.encode()).hexdigest(),flush=True)

def encode(w,A):
    T = [t for t,m in enumerate(w) for _ in range(m)]
    V = range(len(T))
    pre = [i-T.index(t) for i,t in enumerate(T)]
    post = [w[t]-1-pre[i] for i,t in enumerate(T)]
    C = [[1]]
    nv = 1
    def var():
        nonlocal nv
        nv += 1
        return nv
    def add(*xs):
        if 1 in xs:return
        c = list(dict.fromkeys(x for x in xs if x!=-1))
        if not any(-x in c for x in c):C.append(c)
    O = [[-1]*len(V) for _ in V]
    for i,j in combinations(V,2):
        o = 1 if T[i]==T[j] else var()
        O[i][j],O[j][i] = o,-o
    for i,j,k in combinations(V,3):
        add(-O[i][j],-O[j][k],O[i][k])
        add(O[i][j],O[j][k],-O[i][k])
    B = [[j for j in V if i!=j and not A[T[i]]>>T[j]&1] for i in V]
    F = {}
    for i in V:
        for j in B[i]:
            o = O[i][j]
            for r in range(1,14):
                d = 13-r
                if o==-1 or (pre[i]>=(d+1)//2 and post[j]>=d//2):f = -1
                elif r==1 or (T[i]==T[j] and j-i>=r):f = o
                else:
                    f = var()
                    add(-f,o)
                F[r,i,j] = f
                if r==1:add(-o,f)
                if r>=3:add(-f,F[r-2,i,j])
    for m in range(1,256):
        if any(A[t]&m for t in range(8) if m>>t&1):continue
        if any(not A[t]&m for t in range(8) if not m>>t&1):continue
        I = [int(bool(m>>t&1)) for t in T]
        n = sum(I)
        P = {}
        def ge(i,h):
            if h<=I[i]*pre[i]:return 1
            if h>n-I[i]*(1+post[i]):return -1
            if (i,h) not in P:P[i,h] = var()
            return P[i,h]
        for i in V:
            for h in range(1,n+1):add(-ge(i,h),ge(i,h-1))
            for j in V:
                if i==j or O[i][j]==-1 or not (I[i] or I[j]):continue
                for h in range(n+1):add(-O[i][j],-ge(i,h),ge(j,h+I[i]))
        for i in V:
            for j in B[i]:
                o = O[i][j]
                if o==-1 or not (I[i] or I[j]):continue
                for r in range(1,14):
                    f = F[r,i,j]
                    first,second = (i,j) if r%2 else (j,i)
                    if I[second] and r>=2:
                        gap = r-1+I[i]
                        for h in range(n-gap+1):add(-o,ge(i,h+1),-ge(j,h+gap),f)
                    if I[first] and r<13:
                        d = 13-r
                        add(-f,-ge(i,(d+1)//2),ge(j,n-I[j]-d//2+1))
    for i in V:
        for j in B[i]:
            if O[i][j]==-1:continue
            for r in range(1,13):
                f = F[r,i,j]
                if f==-1:continue
                if pre[i]:add(-f,F[r,i-1,j])
                if post[j]:add(-f,F[r,i,j+1])
                if r%2:
                    for k in B[i]:
                        if k!=j:add(-f,-O[j][k],F[r+1,i,k])
                    for k in B[j]:
                        if k!=i:add(-f,-O[k][i],F[r,k,j])
                else:
                    for k in B[j]:
                        if k!=i:add(-f,-O[k][i],F[r+1,k,j])
                    for k in B[i]:
                        if k!=j:add(-f,-O[j][k],F[r,i,k])
    return C,nv

graphs = [
    ([1,1,1,6,6,6,6,6],[164,84,11,196,162,81,42,25]),
    ([1,1,2,5,6,6,6,6],[138,69,50,49,140,76,162,81]),
    ([1,1,3,4,6,6,6,6],[138,69,50,49,140,76,162,81]),
    ([1,2,2,5,5,6,6,6],[134,81,41,84,42,148,138,97]),
    ([1,2,3,4,5,6,6,6],[134,73,49,50,76,140,146,97])]
start = monotonic()
for g in (1,2,0,3,4):
    if monotonic()-start>220:break
    C,nv = encode(*graphs[g])
    cnf = (f"p cnf {nv} {len(C)}\n"+"".join(" ".join(map(str,c))+" 0\n" for c in C)).encode()
    cfile,pfile = out/f"g{g+1}.cnf",out/f"g{g+1}.drup"
    cfile.write_bytes(cnf)
    ch = sha256(cnf).hexdigest()
    del cnf
    with Glucose4(bootstrap_with=C,with_proof=True) as S:
        S.conf_budget(650000)
        ans = S.solve_limited()
        print("graph",g+1,"CNF",ch,"result",ans,"conflicts",S.accum_stats()["conflicts"],flush=True)
        if ans is None:
            del C
            continue
        assert ans is False, "disagreement with exhaustive order enumeration"
        trace = S.get_proof()
    del C
    proof = ("\n".join(trace)+"\n").encode()
    del trace
    pfile.write_bytes(proof)
    ph = sha256(proof).hexdigest()
    print("graph",g+1,"DRUP",ph,"bytes",len(proof),flush=True)
    del proof
    tick = monotonic()
    cmd = [str(out/"checker"),str(cfile),str(pfile)]
    ret = subprocess.run(cmd)
    if ret.returncode==2:
        print("retrying with all previously verified additions retained",flush=True)
        subprocess.run(cmd+["ignore-deletions"],check=True)
    else:
        ret.check_returncode()
    print("graph",g+1,"CHECKED seconds",round(monotonic()-tick,2),
          "elapsed",round(monotonic()-start,2),flush=True)
    for f in (cfile,pfile):
        f.with_suffix(f.suffix+".gz").write_bytes(gzip.compress(f.read_bytes(),compresslevel=1,mtime=0))
        f.unlink()
```
