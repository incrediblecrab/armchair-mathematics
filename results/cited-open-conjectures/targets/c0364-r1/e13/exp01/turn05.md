```python
from pathlib import Path
from tempfile import TemporaryDirectory
from functools import lru_cache
from fractions import Fraction
from math import lcm
import ctypes as C
import shutil, subprocess, time, traceback
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import hstack, csr_matrix, eye
from sympy import Matrix

# Remove the minimum-row-length-two restriction. Enumerate *all* nine-row
# source ribbons in increasing conjugate rank, including consecutive unit rows.
cpp = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <vector>
using namespace std;
using P=vector<int>;
using Word=array<unsigned char,24>;
using Row=array<int,4>;
using Bits=unsigned __int128;
using CB=int(*)(int,const int*,const int*,const int*,const int*,int);
void ck(bool b,const char*s){if(!b)throw runtime_error(s);}
struct Rec{int c=0;array<Word,3>w{};};
vector<P> parts,states;
map<P,int> ids;
P part,last;
vector<array<P,2>> nexts;
vector<Rec> buf,ends;
int first;
void partitions(int a,int mx,P&p){
    if(!a){ids[p]=parts.size();parts.push_back(p);return;}
    for(int t=min(a,mx);t;t--){p.push_back(t);partitions(a-t,t,p);p.pop_back();}
}
extern "C" void init(int maxa){
    P p;for(int a=1;a<=maxa;a++)partitions(a,a,p);
    states.resize(parts.size());
    for(int k=0;k<(int)parts.size();k++){
        const P&s=parts[k];states[k].assign(s.size(),-1);
        for(int i=0;i<(int)s.size();i++)if(i+1==(int)s.size()||s[i]>s[i+1]){
            states[k][i]=part.size();part.push_back(k);last.push_back(i);
        }
    }
    nexts.resize(part.size());
    for(int k=0;k<(int)parts.size();k++){
        const P&s=parts[k];if(accumulate(s.begin(),s.end(),0)==maxa)continue;
        for(int i=0;i<=(int)s.size();i++)if(!i||i==(int)s.size()||s[i-1]>s[i]){
            P t=s;if(i==(int)s.size())t.push_back(1);else t[i]++;
            int dest=states[ids.at(t)][i];
            for(int j:states[k])if(j>=0)nexts[j][i>last[j]].push_back(dest);
        }
    }
    first=states[ids.at(P{1})][0];buf.resize(part.size());ends.resize(parts.size());
}
P tr(const P&p){
    P q;for(int j=1;!p.empty()&&j<=p[0];j++){
        int i=0;while(i<(int)p.size()&&p[i]>=j)i++;q.push_back(i);
    }
    return q;
}
void merge(Rec&a,const Rec&b,int t,int i,bool keep){
    if(keep&&a.c+b.c<=3)for(int j=0;j<b.c;j++){
        a.w[a.c+j]=b.w[j];if(t>=0)a.w[a.c+j][t]=i;
    }
    a.c=min(4,a.c+b.c);
}
vector<pair<int,Rec>> dp(const P&r,bool words){
    int a=0,mask=0;for(int x:r){a+=x;mask|=1<<a;}
    P cur{first},out;buf[first].c=1;buf[first].w[0][0]=0;
    for(int t=1;t<a;t++){
        out.clear();
        for(int s:cur){
            for(int d:nexts[s][(mask>>t)&1]){
                if(!buf[d].c)out.push_back(d);
                merge(buf[d],buf[s],t,last[d],words);
            }
            buf[s].c=0;
        }
        cur.swap(out);
    }
    out.clear();
    for(int s:cur){
        int k=part[s];if(!ends[k].c)out.push_back(k);
        merge(ends[k],buf[s],-1,0,words);buf[s].c=0;
    }
    vector<pair<int,Rec>> res;
    for(int k:out){if(ends[k].c==3)res.emplace_back(k,ends[k]);ends[k].c=0;}
    return res;
}
struct Geom{
    int n,V,p=1;
    P internal,H;
    vector<Row> rh,rr;
    static int idx(int i,int j){return j*(j+1)/2+i;}
    Geom(int n):n(n),V(idx(n,n)+1),internal(V,0),H(3*V){
        for(int j=2;j<n;j++)for(int i=1;i<j;i++)internal[idx(i,j)]=p++;
        ck(p<=128,"order size");
        for(int j=2;j<=n;j++)for(int i=1;i<j;i++){
            int a=idx(i,j),b=idx(i-1,j-1),c=idx(i-1,j),d=idx(i,j-1);
            rh.push_back({a,b,c,d});rh.push_back({b,d,idx(i-1,j-2),a});
            rh.push_back({d,a,b,idx(i+1,j)});
        }
        for(Row r:rh){for(int&x:r)x=internal[x];rr.push_back(r);}
    }
    bool close(const vector<Row>&active,int k,int j){
        Bits ord[128],bit[128];
        for(int i=0;i<p;i++)ord[i]=bit[i]=Bits(1)<<i;
        ord[0]|=bit[k]|bit[j];ord[k]|=1;ord[j]|=1;
        for(;;){
            for(int w=0;w<p;w++)for(int x=0;x<p;x++)
                if(ord[x]&bit[w])ord[x]|=ord[w];
            bool change=false;
            auto link=[&](int a,int b){
                if(!(ord[a]&bit[b])){ord[a]|=bit[b];change=true;}
            };
            for(auto[a,b,c,d]:active){
                if(ord[a]&bit[c])link(d,b);
                if(ord[a]&bit[d])link(c,b);
                if(ord[b]&bit[c])link(d,a);
                if(ord[b]&bit[d])link(c,a);
            }
            if(!change)break;
        }
        for(int x=1;x<p;x++)if(!(ord[x]&1)||!(ord[0]&bit[x]))return false;
        return true;
    }
    int classify(const P&L,const P&M,const P&N,const Rec&r,int*o,CB cb){
        for(int w=0;w<3;w++){
            int*h=H.data()+w*V,pos=0,lam=0;P used(n,0);h[0]=0;
            for(int j=1;j<=n;j++){
                for(int t=0;t<N[j-1]-L[j-1];t++){
                    int i=r.w[w][pos++];ck(i<j,"ballot bound");used[i]++;
                }
                lam+=L[j-1];h[idx(0,j)]=lam;
                for(int i=1;i<=j;i++)h[idx(i,j)]=h[idx(i-1,j)]+used[i-1];
            }
            ck(used==M,"content");
        }
        P u(p),v(p),cand;
        for(int i=0;i<V;i++){
            int x=internal[i];u[x]=H[V+i]-H[i];v[x]=H[2*V+i]-H[i];
            ck(x||(!u[x]&&!v[x]),"boundary");
            if(u[x]||v[x])cand.push_back(x);
        }
        ck(!cand.empty(),"repeated hives");
        int k=cand.front(),j=0;for(int x:cand)if(u[k]*v[x]!=v[k]*u[x]){j=x;break;}
        int lb=1+(j!=0);
        bool interior[3]={true,true,true};vector<Row> active;
        for(int i=0;i<(int)rh.size();i++){
            int s[3];auto[a,b,c,d]=rh[i];
            for(int w=0;w<3;w++){
                int*h=H.data()+w*V;s[w]=h[a]+h[b]-h[c]-h[d];ck(s[w]>=0,"hive");
            }
            if(!s[0]&&!s[1]&&!s[2])active.push_back(rr[i]);
            else for(int w=0;w<3;w++)if(!s[w])interior[w]=false;
        }
        int I=interior[0]+interior[1]+interior[2];
        if(close(active,k,j)&&!(lb==2&&I)){
            int code=4*lb+I;
            static set<int> sampled;
            if(sampled.insert(code).second){
                int got=cb(n,L.data(),M.data(),N.data(),H.data(),code);
                ck(got==code,"sample cross-check");
            }
            return code;
        }
        o[3]++;return cb(n,L.data(),M.data(),N.data(),H.data(),-1);
    }
};
double now(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}
extern "C" int run(int area,int skip,double sec,int*o,CB cb){
    try{
        int n=area-8;Geom g(n);P orig(9,1);
        double deadline=now()+sec;int status=0,index=0;
        auto gen=[&](auto&&gen,int i,int extra)->void{
            if(status)return;
            if(i<8){
                for(int e=0;e<=extra&&!status;e++){orig[i]=1+e;gen(gen,i+1,extra-e);}
                return;
            }
            if(index++<skip)return;
            if(now()>deadline){status=1;return;}
            orig[8]=1+extra;o[0]++;
            auto src=dp(orig,false);if(src.empty())return;o[1]++;
            P l(9),v(9);int b=0;
            for(int t=8;t>=0;t--){l[t]=b;v[t]=b+orig[t];b+=orig[t]-1;}
            P L=tr(l),N=tr(v);L.resize(n);ck((int)N.size()==n,"conjugate rank");
            P rows(n);for(int t=0;t<n;t++)rows[t]=N[t]-L[t];
            auto dst=dp(rows,true);
            set<int>want;for(auto&i:src)want.insert(ids.at(tr(parts[i.first])));
            ck(dst.size()==want.size(),"conjugation cardinality");
            for(auto&item:dst){
                ck(want.erase(item.first)==1,"conjugation content or duplicate");
                P M=parts[item.first];M.resize(n);
                int code=g.classify(L,M,N,item.second,o,cb);
                if(code<0){status=-1;return;}
                o[2]++;o[16+code]++;
                if(code/4>=3||(code/4==2&&code%4)){status=2;return;}
            }
        };
        gen(gen,0,area-9);return status;
    }catch(const exception&e){fprintf(stderr,"error: %s\n",e.what());return -1;}
}
'''

@lru_cache(None)
def geom(n):
    def ix(i,j):return j*(j+1)//2+i
    rows=[]
    for j in range(2,n+1):
        for i in range(1,j):
            a,b,c,d=ix(i,j),ix(i-1,j-1),ix(i-1,j),ix(i,j-1)
            rows.extend(((a,b,c,d),(b,d,ix(i-1,j-2),a),(d,a,b,ix(i+1,j))))
    Q=np.zeros((len(rows),ix(n,n)+1),dtype=np.int64)
    for k,row in enumerate(rows):Q[k,list(row)]=[1,1,-1,-1]
    ixin=[ix(i,j) for j in range(2,n) for i in range(1,j)]
    return Q,ixin,Q[:,ixin]

def exact(x):
    fs=[Fraction(float(z)).limit_denominator(10**6) for z in x]
    k=lcm(*(f.denominator for f in fs))
    return np.array([int(f*k) for f in fs],dtype=object)

def lr(B,M):
    L,mu,N=B;tar=tuple(M*x for x in mu)
    @lru_cache(None)
    def f(r,c,p,prev,tail):
        if r==len(N):return int(p==tar)
        if c==M*(N[r]-L[r]):return f(r+1,0,p,tail,())
        ans=0
        for i in range(r+1):
            if p[i]==tar[i] or (i and p[i-1]==p[i]):continue
            if (c and i>tail[-1]) or (r and c<M and i<=prev[c]):continue
            ans+=f(r,c+1,p[:i]+(p[i]+1,)+p[i+1:],prev,(tail+(i,))[-M:])
        return ans
    return f(0,0,(0,)*len(mu),(),())

IP=C.POINTER(C.c_int)
CB=C.CFUNCTYPE(C.c_int,C.c_int,IP,IP,IP,IP,C.c_int)
@CB
def fallback(n,l,m,nu,h,sample):
    try:
        B=tuple(tuple(ptr[:n]) for ptr in (l,m,nu))
        Q,ixin,R=geom(n)
        H=np.array(h[:3*Q.shape[1]],dtype=np.int64).reshape(3,-1)
        sl=H@Q.T
        tight=sl[0]==0
        A=R[tight];k,p=A.shape
        lp=linprog(np.r_[np.zeros(p),-np.ones(k)],
                   A_ub=hstack((-csr_matrix(A),eye(k)),format="csr"),b_ub=np.zeros(k),
                   bounds=[(None,None)]*p+[(0,1)]*k,method="highs-ds")
        assert lp.success
        v=exact(lp.x[:p]);y=exact(-lp.ineqlin.marginals)
        s=A@v
        assert min(s)>=0 and min(y)>=0 and not any(A.T@y) and np.array_equal(s==0,y>0)
        fixed=tight.copy();fixed[tight]=s==0
        E=Matrix(R[fixed].tolist()) if fixed.any() else Matrix.zeros(0,p)
        d=int(p-E.to_DM().rank())
        assert np.all(sl[:,fixed]==0)
        I=int(np.all(sl[:,~fixed]>0,axis=1).sum())
        if sample>=0 or d>=3 or (d==2 and I):
            c=lr(B,1);assert c==3
            print("sample" if sample>=0 else "HIT","(lambda,mu,nu)",B,
                  "exact base",c,"dimension",d,"interior",I,
                  "three internal hive vectors",H[:,ixin].tolist(),flush=True)
            if d<=2:
                c2=lr(B,2)
                assert c2==(5 if d==1 else 6+I)
                print("exact doubled LR count",c2,flush=True)
            else:
                t=1+max(abs(x) for x in R@v)
                center=t*H[0].astype(object);center[ixin]+=v
                assert min((Q@center)[~fixed])>0
                ds=[]
                for b in E.nullspace()[:3]:
                    z=np.zeros(len(center),dtype=object)
                    den=lcm(*(int(x.q) for x in b));z[ixin]=[int(x*den) for x in b]
                    ds.append(z)
                assert len(ds)==3
                g=1+max(abs(x) for z in ds for x in Q@z)
                pts=[g*center]+[g*center+z for z in ds]
                assert all(min(Q@z)>=0 for z in pts)
                print("four rational hives, order (j=0..n, i=0..j), denominator",g*t,
                      "numerators",[z.tolist() for z in pts],flush=True)
        return 4*d+I
    except Exception:
        traceback.print_exc()
        return -1

start=time.monotonic()
with TemporaryDirectory(prefix="conjribbon_") as tmp:
    path=Path(tmp);(path/"check.cpp").write_text(cpp)
    cc=shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-std=c++17","-O3","-shared","-fPIC",str(path/"check.cpp"),"-o",str(path/"check.so")],check=True)
    lib=C.CDLL(str(path/"check.so"))
    lib.init.argtypes=[C.c_int];lib.init.restype=None;lib.init(22)
    lib.run.argtypes=[C.c_int,C.c_int,C.c_double,IP,CB];lib.run.restype=C.c_int
    total=0
    for area in range(9,23):
        remaining=248-(time.monotonic()-start)
        if remaining<=0:break
        out=(C.c_int*1024)()
        status=lib.run(area,0,remaining,out,fallback)
        hist={(i//4,i%4):out[i+16] for i in range(1008) if out[i+16]}
        total+=out[2]
        print("rank,area",area-8,area,"source indices [0,end)",out[0],"status",status,
              "shapes with c=3",out[1],"distinct triples",out[2],"(d,I)",hist,
              "LP fallbacks",out[3],"cumulative",total,"elapsed",round(time.monotonic()-start,1),flush=True)
        assert status>=0
        if status:break
```
