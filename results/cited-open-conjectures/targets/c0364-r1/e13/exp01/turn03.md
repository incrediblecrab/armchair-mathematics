```python
from pathlib import Path
from tempfile import TemporaryDirectory
from functools import lru_cache
from fractions import Fraction
from math import lcm
import ctypes as C
import shutil
import subprocess
import time
import traceback
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, eye, hstack
from sympy import Matrix

# Self-contained: do not assume that an earlier turn's files survived.
cpp = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <functional>
#include <map>
#include <set>
#include <stdexcept>
#include <utility>
#include <vector>
using namespace std;
using P=vector<int>;
using Word=array<unsigned char,32>;
using Bits=array<uint64_t,3>;
static void check(bool b,const char *s){if(!b)throw runtime_error(s);}
static P tr(const P&p){
    P q;
    for(int j=1;!p.empty()&&j<=p[0];j++){
        int k=0;while(k<(int)p.size()&&p[k]>=j)k++;
        q.push_back(k);
    }
    return q;
}
struct Rec{int c=0;array<Word,3>w{};};
static vector<P> parts,states;
static map<P,int> ids;
static vector<int> pid,lastletter;
static vector<array<P,2>> go;
static vector<Rec> buf,ends;
static int firststate;
static void genpart(int left,int mx,P&p){
    if(!left){ids[p]=parts.size();parts.push_back(p);return;}
    for(int i=min(left,mx);i;i--){
        p.push_back(i);genpart(left-i,i,p);p.pop_back();
    }
}
extern "C" void init(int maxarea){
    P tmp;
    for(int a=1;a<=maxarea;a++)genpart(a,a,tmp);
    states.resize(parts.size());
    for(int k=0;k<(int)parts.size();k++){
        const P&p=parts[k];states[k].assign(p.size(),-1);
        for(int i=0;i<(int)p.size();i++)if(i+1==(int)p.size()||p[i]>p[i+1]){
            states[k][i]=pid.size();pid.push_back(k);lastletter.push_back(i);
        }
    }
    go.resize(pid.size());
    for(int k=0;k<(int)parts.size();k++){
        const P&p=parts[k];int area=0;for(int x:p)area+=x;
        if(area==maxarea)continue;
        for(int i=0;i<=(int)p.size();i++){
            if(i&&i<(int)p.size()&&p[i]==p[i-1])continue;
            P q=p;if(i==(int)p.size())q.push_back(1);else q[i]++;
            int dest=states[ids.at(q)][i];
            for(int s:states[k])if(s>=0)go[s][i>lastletter[s]].push_back(dest);
        }
    }
    firststate=states[ids.at(P{1})][0];
    buf.resize(pid.size());ends.resize(parts.size());
}
static void merge_rec(Rec&to,const Rec&from,bool words,int t,int letter){
    int c=to.c+from.c;
    if(words&&c<=3)for(int j=0;j<from.c;j++){
        to.w[to.c+j]=from.w[j];
        if(t>=0)to.w[to.c+j][t]=letter;
    }
    to.c=min(4,c);
}
static vector<pair<int,Rec>> base(const P&rows,bool words){
    bool cuts[32]={};int a=0;
    for(int x:rows){a+=x;cuts[a]=true;}
    P cur{firststate},out;
    buf[firststate].c=1;buf[firststate].w[0][0]=0;
    for(int t=1;t<a;t++){
        out.clear();
        for(int s:cur){
            for(int d:go[s][cuts[t]]){
                if(!buf[d].c)out.push_back(d);
                merge_rec(buf[d],buf[s],words,t,lastletter[d]);
            }
            buf[s].c=0;
        }
        cur.swap(out);
    }
    out.clear();
    for(int s:cur){
        int k=pid[s];if(!ends[k].c)out.push_back(k);
        merge_rec(ends[k],buf[s],words,-1,0);buf[s].c=0;
    }
    vector<pair<int,Rec>> hits;
    for(int k:out){if(ends[k].c==3)hits.emplace_back(k,ends[k]);ends[k].c=0;}
    return hits;
}

using CB=int(*)(int,const int*,const int*,const int*,const int*);
struct Row{array<int,4> v;array<int,8> arc;Bits bits{};};
struct Geometry{
    int n,V,p=0,nodes,tick,cc;
    P internal,H,num,low,comp,stack;
    vector<P> adj;
    vector<Row> rows;
    vector<Bits> pivot;
    static int ix(int i,int j){return j*(j+1)/2+i;}
    Geometry(int N):n(N),V(ix(N,N)+1),internal(V,-1),H(3*V){
        for(int j=2;j<n;j++)for(int i=1;i<j;i++)internal[ix(i,j)]=p++;
        check(p<=192,"bitset width");
        map<pair<int,int>,int> names;
        auto edge=[&](int a,int b){
            auto key=make_pair(internal[a],internal[b]);
            if(key.first==key.second)key={-1,-1};
            auto it=names.emplace(key,(int)names.size());return it.first->second;
        };
        auto add=[&](int a,int b,int c,int d){
            Row r;r.v={a,b,c,d};
            r.arc={edge(d,b),edge(a,c),edge(c,a),edge(b,d),
                   edge(c,b),edge(a,d),edge(d,a),edge(b,c)};
            for(int v:r.v){int k=internal[v];if(k>=0)r.bits[k/64]^=uint64_t(1)<<(k%64);}
            rows.push_back(r);
        };
        for(int j=2;j<=n;j++)for(int i=1;i<j;i++){
            add(ix(i,j),ix(i-1,j-1),ix(i-1,j),ix(i,j-1));
            add(ix(i-1,j-1),ix(i,j-1),ix(i-1,j-2),ix(i,j));
            add(ix(i,j-1),ix(i,j),ix(i-1,j-1),ix(i+1,j));
        }
        nodes=names.size();adj.resize(nodes);num.resize(nodes);low.resize(nodes);
        comp.resize(nodes);stack.reserve(nodes);pivot.resize(p);
    }
    void visit(int x){
        num[x]=low[x]=++tick;stack.push_back(x);
        for(int y:adj[x]){
            if(!num[y]){visit(y);low[x]=min(low[x],low[y]);}
            else if(comp[y]<0)low[x]=min(low[x],num[y]);
        }
        if(low[x]==num[x]){
            for(;;){int y=stack.back();stack.pop_back();comp[y]=cc;if(y==x)break;}
            cc++;
        }
    }
    bool independent(Bits b){
        for(int j=2;j>=0;j--)while(b[j]){
            int k=64*j+63-__builtin_clzll(b[j]);
            if(!pivot[k][j]){pivot[k]=b;return true;}
            for(int t=0;t<=j;t++)b[t]^=pivot[k][t];
        }
        return false;
    }
    int classify(const P&L,const P&M,const P&N,const Rec&r,CB cb,int&lp){
        for(int w=0;w<3;w++){
            int *h=H.data()+w*V,pos=0,lam=0;P used(n,0);h[0]=0;
            for(int j=1;j<=n;j++){
                for(int t=0;t<N[j-1]-L[j-1];t++){
                    int i=r.w[w][pos++];check(i<j,"ballot row bound");used[i]++;
                }
                lam+=L[j-1];int s=lam;h[ix(0,j)]=s;
                for(int i=1;i<=j;i++){s+=used[i-1];h[ix(i,j)]=s;}
            }
            check(used==M,"hive content");
        }
        int k=0;while(k<V&&H[k]==H[V+k])k++;
        check(k<V,"repeated hive");
        int lb=1;
        for(int j=0;j<V;j++)
            if((H[V+k]-H[k])*(H[2*V+j]-H[j])!=(H[2*V+k]-H[k])*(H[V+j]-H[j])){lb=2;break;}
        for(auto&a:adj)a.clear();
        fill(pivot.begin(),pivot.end(),Bits{});
        P active;bool interior[3]={true,true,true};
        for(int i=0;i<(int)rows.size();i++){
            const Row&t=rows[i];int s[3];
            for(int w=0;w<3;w++){
                int*h=H.data()+w*V;
                s[w]=h[t.v[0]]+h[t.v[1]]-h[t.v[2]]-h[t.v[3]];
                check(s[w]>=0,"negative rhombus");
            }
            if(s[0]||s[1]||s[2])for(int w=0;w<3;w++)if(!s[w])interior[w]=false;
            if(!s[0]){
                active.push_back(i);
                for(int j=0;j<8;j+=2)adj[t.arc[j]].push_back(t.arc[j+1]);
            }
        }
        int rank=0;
        while(!active.empty()&&p-rank>lb){
            fill(num.begin(),num.end(),0);fill(comp.begin(),comp.end(),-1);
            tick=cc=0;stack.clear();for(int x=0;x<nodes;x++)if(!num[x])visit(x);
            P keep;bool changed=false;
            for(int i:active){
                const Row&t=rows[i];bool forced=false;
                for(int j=0;j<8;j+=2)if(comp[t.arc[j]]==comp[t.arc[j+1]]){forced=true;break;}
                if(!forced){keep.push_back(i);continue;}
                changed=true;rank+=independent(t.bits);
                for(int j=0;j<8;j+=2)adj[t.arc[j+1]].push_back(t.arc[j]);
                if(p-rank==lb)break;
            }
            if(!changed)break;
            active.swap(keep);
        }
        int I=interior[0]+interior[1]+interior[2];
        if(p-rank==lb&&!(lb==2&&I))return 4*lb+I;
        lp++;return cb(n,L.data(),M.data(),N.data(),H.data());
    }
};
extern "C" int sweep(int a,double seconds,int*out,CB cb){
    try{
        using Clock=chrono::steady_clock;
        auto start=Clock::now();
        int n=a-8,status=0;Geometry g(n);P orig(9,2);
        set<pair<unsigned,int>> seen;
        function<void(int,int)> gen=[&](int j,int extra){
            if(status)return;
            if(j!=8){
                for(int x=0;x<=extra&&!status;x++){orig[j]=2+x;gen(j+1,extra-x);}
                return;
            }
            if(chrono::duration<double>(Clock::now()-start).count()>seconds){status=1;return;}
            orig[8]=2+extra;out[0]++;
            auto src=base(orig,false);if(src.empty())return;
            out[1]++;
            P l(9),v(9);int b=0;
            for(int k=8;k>=0;k--){l[k]=b;v[k]=b+orig[k];b+=orig[k]-1;}
            P L=tr(l),N=tr(v);L.resize(n);check((int)N.size()==n,"conjugate rank");
            P rows(n);for(int k=0;k<n;k++)rows[k]=N[k]-L[k];
            auto dst=base(rows,true);
            set<int> want;for(auto&item:src)want.insert(ids.at(tr(parts[item.first])));
            check(dst.size()==want.size(),"conjugation changed number of base-three contents");
            unsigned mask=0;int t=0;for(int x:orig){t+=x;mask|=1u<<t;}
            for(auto&item:dst){
                check(want.erase(item.first)==1,"conjugation changed a content");
                check(seen.emplace(mask,item.first).second,"duplicate triple");
                P M=parts[item.first];M.resize(n);
                int code=g.classify(L,M,N,item.second,cb,out[3]);
                if(code<0){status=-1;return;}
                out[2]++;out[8+code]++;
                if(code/4>=3||(code/4==2&&code%4)){status=2;return;}
            }
        };
        gen(0,a-18);return status;
    }catch(const exception&e){fprintf(stderr,"sweep error: %s\n",e.what());return -1;}
}
'''

@lru_cache(None)
def system(n):
    def ix(i,j): return j*(j+1)//2+i
    rows = []
    for j in range(2,n+1):
        for i in range(1,j):
            rows.extend(((ix(i,j),ix(i-1,j-1),ix(i-1,j),ix(i,j-1)),
                         (ix(i-1,j-1),ix(i,j-1),ix(i-1,j-2),ix(i,j)),
                         (ix(i,j-1),ix(i,j),ix(i-1,j-1),ix(i+1,j))))
    Q = np.zeros((len(rows),ix(n,n)+1),dtype=np.int64)
    for k,(a,b,c,d) in enumerate(rows):
        Q[k,[a,b,c,d]] = [1,1,-1,-1]
    internal = [ix(i,j) for j in range(2,n) for i in range(1,j)]
    return Q,internal,np.ascontiguousarray(Q[:,internal])

def integerize(x):
    fs = [Fraction(float(t)).limit_denominator(10**6) for t in x]
    den = lcm(*(f.denominator for f in fs))
    return np.array([int(f*den) for f in fs],dtype=object)

@lru_cache(maxsize=256)
def exact_open(n,tightbytes):
    _,internal,R = system(n)
    tight = np.frombuffer(tightbytes,dtype=np.bool_)
    A = R[tight]
    k,p = A.shape
    lp = linprog(np.r_[np.zeros(p),-np.ones(k)],
                 A_ub=hstack((-csr_matrix(A),eye(k)),format="csr"),b_ub=np.zeros(k),
                 bounds=[(None,None)]*p+[(0,1)]*k,method="highs-ds")
    assert lp.success,lp.message
    v = integerize(lp.x[:p])
    y = integerize(-lp.ineqlin.marginals)
    s = A@v
    assert min(s)>=0 and min(y)>=0 and not any(A.T@y)
    assert np.array_equal(s==0,y>0)
    forced = tight.copy()
    forced[tight] = s==0
    E = Matrix(R[forced].tolist()) if forced.any() else Matrix.zeros(0,p)
    return int(p-E.to_DM().rank()),forced,v

def direct_count(B,M):
    L,mu,N=B
    target=tuple(M*x for x in mu)
    lengths=[M*(a-b) for a,b in zip(N,L)]
    @lru_cache(None)
    def f(r,c,p,above,tail):
        if r==len(N): return int(p==target)
        if c==lengths[r]: return f(r+1,0,p,tail,())
        count=0
        for i in range(min(r+1,len(target))):
            if p[i]==target[i] or (i and p[i]==p[i-1]): continue
            if (c and i>tail[-1]) or (r and c<M and i<=above[c]): continue
            q=p[:i]+(p[i]+1,)+p[i+1:]
            count+=f(r,c+1,q,above,(tail+(i,))[-M:])
        return count
    return f(0,0,(0,)*len(mu),(),())

IP = C.POINTER(C.c_int)
Callback = C.CFUNCTYPE(C.c_int,C.c_int,IP,IP,IP,IP)
@Callback
def fallback(n,l,m,nu,h):
    try:
        B=tuple(tuple(ptr[:n]) for ptr in (l,m,nu))
        Q,internal,R=system(n)
        H=np.array(h[:3*Q.shape[1]],dtype=np.int64).reshape(3,-1)
        sl=H@Q.T
        assert np.min(sl)>=0
        d,forced,v=exact_open(n,(sl[0]==0).tobytes())
        assert np.all(sl[:,forced]==0)
        I=int(np.all(sl[:,~forced]>0,axis=1).sum())
        if d>=3 or (d==2 and I):
            c=direct_count(B,1)
            assert c==3
            print("HIT: padded (lambda,mu,nu)",B,"independent LR base count",c,
                  "dimension",d,"interior count",I,"base hives",H.tolist(),flush=True)
            if d==2:
                doubled=direct_count(B,2)
                assert doubled==6+I
                print("exact doubled LR count",doubled,flush=True)
            else:
                t=1+max(abs(x) for x in R@v)
                center=t*H[0].astype(object)
                center[internal]+=v
                assert min((Q@center)[~forced])>0
                E=Matrix(R[forced].tolist()) if forced.any() else Matrix.zeros(0,len(v))
                dirs=[]
                for b in E.nullspace()[:3]:
                    den=lcm(*(int(x.q) for x in b))
                    delta=np.zeros(len(center),dtype=object)
                    delta[internal]=[int(x*den) for x in b]
                    dirs.append(delta)
                assert len(dirs)==3
                k=1+max(abs(x) for u in dirs for x in Q@u)
                pts=[k*center]+[k*center+u for u in dirs]
                assert all(min(Q@z)>=0 for z in pts)
                print("four rational hives, ordered by (j=0..n,i=0..j); common denominator",
                      k*t,"numerators",[z.tolist() for z in pts],flush=True)
        return 4*d+I
    except Exception:
        traceback.print_exc()
        return -1

start=time.monotonic()
with TemporaryDirectory(prefix="conjribbon_") as tmp:
    path=Path(tmp)
    (path/"run.cpp").write_text(cpp)
    cc=shutil.which("g++") or shutil.which("clang++")
    assert cc,"C++ compiler unavailable"
    subprocess.run([cc,"-std=c++17","-O3","-shared","-fPIC",str(path/"run.cpp"),
                    "-o",str(path/"run.so")],check=True)
    lib=C.CDLL(str(path/"run.so"))
    lib.init.argtypes=[C.c_int]
    lib.init.restype=None
    lib.sweep.argtypes=[C.c_int,C.c_double,IP,Callback]
    lib.sweep.restype=C.c_int
    lib.init(27)
    for area in range(18,28):
        remaining=248-(time.monotonic()-start)
        if remaining<=0: break
        out=(C.c_int*1024)()
        status=lib.sweep(area,remaining,out,fallback)
        hist={(i//4,i%4):out[8+i] for i in range(1016) if out[8+i]}
        print("rank",area-8,"area",area,"status",{0:"complete",1:"partial",2:"hit",-1:"error"}[status],
              "source shapes",out[0],"shapes with c=3",out[1],"distinct conjugate triples",out[2],
              "LP fallbacks",out[3],"(dimension,I)",hist,"seconds",round(time.monotonic()-start,1),flush=True)
        assert status!=-1
        if status: break
        if area<=21: assert out[2]=={18:0,19:0,20:21,21:168}[area]
```
