```python
from pathlib import Path
from tempfile import TemporaryDirectory
import ctypes as C
import shutil, subprocess, time, traceback
from functools import lru_cache
from fractions import Fraction
from math import lcm
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import hstack, csr_matrix, eye
from sympy import Matrix

# At the centroid of the three integer hives, their difference space U is
# lineality of the tight-row cone. Pin dim(U) coordinates injective on U.
# The resulting cone is {0} iff the affine dimension equals dim(U).
cpp=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <vector>
using namespace std;
using P=vector<int>;
using W=array<unsigned char,32>;
static void req(bool b,const char*s){if(!b)throw runtime_error(s);}
struct Rec{unsigned c=0;array<W,3>w{};};
static vector<P> part,state;
static map<P,int> id;
static P pid,last;
static vector<array<P,2>> nexts;
static vector<Rec> buf,ends;
static int first;
static void gp(int a,int mx,P&p){
    if(!a){id[p]=part.size();part.push_back(p);return;}
    for(int i=min(a,mx);i;i--){p.push_back(i);gp(a-i,i,p);p.pop_back();}
}
extern "C" void init(int maxa){
    P p;for(int a=1;a<=maxa;a++)gp(a,a,p);
    state.resize(part.size());
    for(int k=0;k<(int)part.size();k++){
        const P&s=part[k];state[k].resize(s.size(),-1);
        for(int i=0;i<(int)s.size();i++)if(i+1==(int)s.size()||s[i]>s[i+1]){
            state[k][i]=pid.size();pid.push_back(k);last.push_back(i);
        }
    }
    nexts.resize(pid.size());
    for(int k=0;k<(int)part.size();k++){
        const P&s=part[k];if(accumulate(s.begin(),s.end(),0)==maxa)continue;
        for(int i=0;i<=(int)s.size();i++)if(!i||i==(int)s.size()||s[i-1]>s[i]){
            P t=s;if(i==(int)s.size())t.push_back(1);else t[i]++;
            int d=state[id.at(t)][i];
            for(int j:state[k])if(j>=0)nexts[j][i>last[j]].push_back(d);
        }
    }
    first=state[id.at(P{1})][0];buf.resize(pid.size());ends.resize(part.size());
}
static P tr(const P&p){
    P q;for(int j=1;!p.empty()&&j<=p[0];j++){
        int k=0;while(k<(int)p.size()&&p[k]>=j)k++;q.push_back(k);
    }return q;
}
static void merge(Rec&a,const Rec&b,bool words,int t,int i){
    if(words&&a.c+b.c<=3)for(unsigned j=0;j<b.c;j++){
        a.w[a.c+j]=b.w[j];if(t>=0)a.w[a.c+j][t]=i;
    }a.c=min(4u,a.c+b.c);
}
static vector<pair<int,Rec>> dp(const P&r,bool words){
    int a=0;unsigned cuts=0;
    for(int x:r){a+=x;cuts|=1u<<a;}
    P cur{first},out;buf[first].c=1;buf[first].w[0][0]=0;
    for(int t=1;t<a;t++){
        out.clear();
        for(int s:cur){
            for(int d:nexts[s][(cuts>>t)&1]){
                if(!buf[d].c)out.push_back(d);
                merge(buf[d],buf[s],words,t,last[d]);
            }buf[s].c=0;
        }cur.swap(out);
    }
    out.clear();for(int s:cur){
        int k=pid[s];if(!ends[k].c)out.push_back(k);
        merge(ends[k],buf[s],words,-1,0);buf[s].c=0;
    }
    vector<pair<int,Rec>> v;
    for(int k:out){if(ends[k].c==3)v.emplace_back(k,ends[k]);ends[k].c=0;}
    return v;
}
using Row=array<int,4>;
using B=array<uint64_t,3>;
static bool has(const B&b,int x){return (b[x>>6]>>(x&63))&1;}
static void put(B&b,int x){b[x>>6]|=uint64_t(1)<<(x&63);}
using CB=int(*)(int,const int*,const int*,const int*,const int*);
struct Geom{
    int n,V,p=1;
    P ix,H;
    vector<Row> rh,rr;
    static int ind(int i,int j){return j*(j+1)/2+i;}
    Geom(int n):n(n),V(ind(n,n)+1),ix(V),H(3*V){
        for(int j=2;j<n;j++)for(int i=1;i<j;i++)ix[ind(i,j)]=p++;
        req(p<=192,"order bitset");
        for(int j=2;j<=n;j++)for(int i=1;i<j;i++){
            int a=ind(i,j),b=ind(i-1,j-1),c=ind(i-1,j),d=ind(i,j-1);
            rh.push_back({a,b,c,d});rh.push_back({b,d,ind(i-1,j-2),a});
            rh.push_back({d,a,b,ind(i+1,j)});
        }
        for(Row r:rh){for(int&x:r)x=ix[x];rr.push_back(r);}
    }
    // ord[x][y] proves v_x <= v_y. Every update is transitivity, or a
    // cancellation in v_a+v_b >= v_c+v_d. Quotient only by proved ties.
    bool close(const vector<Row>&active,int k,int j,P&cls){
        vector<B> ord(p,B{});
        for(int x=0;x<p;x++)put(ord[x],x);
        put(ord[0],k);put(ord[k],0);put(ord[0],j);put(ord[j],0);
        auto link=[&](int a,int b){
            if(has(ord[a],b))return false;
            put(ord[a],b);return true;
        };
        bool change=true;
        while(change){
            for(int w=0;w<p;w++)for(int x=0;x<p;x++)if(has(ord[x],w))
                for(int t=0;t<3;t++)ord[x][t]|=ord[w][t];
            change=false;
            for(const Row&r:active){
                int a=r[0],b=r[1],c=r[2],d=r[3];
                if(has(ord[a],c))change|=link(d,b);
                if(has(ord[a],d))change|=link(c,b);
                if(has(ord[b],c))change|=link(d,a);
                if(has(ord[b],d))change|=link(c,a);
            }
        }
        int count=0;for(int x=0;x<p;x++){
            int y=0;while(y<x&&!(has(ord[x],y)&&has(ord[y],x)))y++;
            cls[x]=y==x?count++:cls[y];
        }
        return count==1;
    }
    // Fourier--Motzkin proves that a homogeneous cone is {0}: project away
    // a variable bounded on both sides, then prove the projection is {0}.
    // Cap row growth and coefficients; a cap is never a certificate.
    static bool fm(set<P>s,int v){
        while(v){
            if(s.empty())return false;
            P pos(v),neg(v);
            for(const P&r:s)for(int j=0;j<v;j++){pos[j]+=r[j]>0;neg[j]+=r[j]<0;}
            int pivot=0;
            for(int j=0;j<v;j++){
                if(!pos[j]||!neg[j])return false;
                if((long long)pos[j]*neg[j]<(long long)pos[pivot]*neg[pivot])pivot=j;
            }
            if((long long)pos[pivot]*neg[pivot]>12000)return false;
            vector<P> hi,lo;set<P> t;
            for(P r:s){
                swap(r[pivot],r.back());int a=r.back();
                if(a>0)hi.push_back(r);
                else if(a<0)lo.push_back(r);
                else{r.pop_back();t.insert(r);}
            }
            for(const P&a:hi)for(const P&b:lo){
                P c(v-1);int g=0;
                for(int j=0;j<v-1;j++){
                    long long x=(long long)a.back()*b[j]-(long long)b.back()*a[j];
                    if(x>10000000||x< -10000000)return false;
                    c[j]=x;g=gcd(g,c[j]);
                }
                if(g){for(int&x:c)x/=g;t.insert(c);}
            }
            if(t.size()>4000)return false;
            s.swap(t);v--;
        }
        return true;
    }
    int classify(const P&L,const P&M,const P&N,const Rec&r,CB cb,int*o){
        for(int w=0;w<3;w++){
            int*h=H.data()+w*V,pos=0,lam=0;P used(n,0);h[0]=0;
            for(int j=1;j<=n;j++){
                for(int t=0;t<N[j-1]-L[j-1];t++){
                    int i=r.w[w][pos++];req(i<j,"ballot");used[i]++;
                }
                lam+=L[j-1];int s=lam;h[ind(0,j)]=s;
                for(int i=1;i<=j;i++){s+=used[i-1];h[ind(i,j)]=s;}
            }req(used==M,"content");
        }
        P u(p),v(p),cand;
        for(int i=0;i<V;i++){
            int k=ix[i];u[k]=H[V+i]-H[i];v[k]=H[2*V+i]-H[i];
            req(k||(!u[k]&&!v[k]),"boundary");
            if(u[k]||v[k])cand.push_back(k);
        }
        req(!cand.empty(),"distinct");
        int k=cand[0],j=0;for(int x:cand)if(u[k]*v[x]!=v[k]*u[x]){j=x;break;}
        int lb=1+(j!=0);bool interior[3]={true,true,true};vector<Row> active;
        for(int i=0;i<(int)rh.size();i++){
            int s[3];auto [a,b,c,d]=rh[i];
            for(int w=0;w<3;w++){
                int*h=H.data()+w*V;s[w]=h[a]+h[b]-h[c]-h[d];req(s[w]>=0,"hive");
            }
            if(!s[0]&&!s[1]&&!s[2])active.push_back(rr[i]);
            else for(int w=0;w<3;w++)if(!s[w])interior[w]=false;
        }
        int I=interior[0]+interior[1]+interior[2];
        P cls(p);
        bool singleton=close(active,k,j,cls);
        if(singleton)o[4]++;
        else{
            int free=*max_element(cls.begin(),cls.end());
            o[6]=max(o[6],free);
            set<P>s;
            for(auto[a,b,c,d]:active){
                P row(free+1);row[cls[a]]++;row[cls[b]]++;row[cls[c]]--;row[cls[d]]--;
                row.erase(row.begin());int g=0;for(int x:row)g=gcd(g,x);
                if(g){for(int&x:row)x/=g;s.insert(row);}
            }
            if((singleton=fm(s,free)))o[5]++;
        }
        if(singleton&&!(lb==2&&I))return 4*lb+I;
        o[3]++;return cb(n,L.data(),M.data(),N.data(),H.data());
    }
};
static double now(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}
extern "C" int run(int area,int skip,double sec,int*o,CB cb){
    try{
        int rank=area-8;Geom g(rank);P orig(9,2);
        double end=now()+sec;int status=0,index=0;set<pair<unsigned,int>> seen;
        auto gen=[&](auto&&gen,int i,int extras)->void{
            if(status)return;
            if(i<8){
                for(int e=0;e<=extras&&!status;e++){orig[i]=2+e;gen(gen,i+1,extras-e);}
                return;
            }
            if(index++<skip)return;
            if(now()>end){status=1;return;}
            orig[8]=2+extras;o[0]++;
            auto src=dp(orig,false);if(src.empty())return;o[1]++;
            P l(9),v(9);int b=0;
            for(int k=8;k>=0;k--){l[k]=b;v[k]=b+orig[k];b+=orig[k]-1;}
            P L=tr(l),N=tr(v);L.resize(rank);req((int)N.size()==rank,"rank");
            P rows(rank);for(int k=0;k<rank;k++)rows[k]=N[k]-L[k];
            auto dst=dp(rows,true);
            set<int>want;for(auto&i:src)want.insert(id.at(tr(part[i.first])));
            req(want.size()==dst.size(),"conjugation");
            unsigned mask=0;int t=0;for(int e:orig){t+=e;mask|=1u<<t;}
            for(auto&item:dst){
                req(want.erase(item.first)==1,"conjugate target");
                req(seen.emplace(mask,item.first).second,"duplicate");
                P M=part[item.first];M.resize(rank);
                int code=g.classify(L,M,N,item.second,cb,o);
                if(code<0){status=-1;return;}o[2]++;o[16+code]++;
                if(code/4>=3||(code/4==2&&code%4)){status=2;return;}
            }
        };gen(gen,0,area-18);return status;
    }catch(const exception&e){fprintf(stderr,"%s\n",e.what());return -1;}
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
CB=C.CFUNCTYPE(C.c_int,C.c_int,IP,IP,IP,IP)
@CB
def fallback(n,l,m,nu,h):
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
        if d>=3 or (d==2 and I):
            c=lr(B,1);assert c==3
            print("HIT",B,"base LR count",c,"dimension",d,"interior",I,"base hives",H.tolist(),flush=True)
            if d==2:
                c2=lr(B,2);assert c2==6+I
                print("doubled LR count",c2,flush=True)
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
    lib.init.argtypes=[C.c_int];lib.init.restype=None;lib.init(27)
    lib.run.argtypes=[C.c_int,C.c_int,C.c_double,IP,CB];lib.run.restype=C.c_int
    for area,skip in [(24,0),(25,4086),(26,0),(27,0)]:
        remaining=253-(time.monotonic()-start)
        if remaining<=0:break
        out=(C.c_int*1024)()
        status=lib.run(area,skip,remaining,out,fallback)
        hist={(i//4,i%4):out[i+16] for i in range(1008) if out[i+16]}
        print("rank,area",area-8,area,"source shape indices [start,end)",(skip,skip+out[0]),
              "status",status,"shapes with c=3",out[1],"triples",out[2],
              "(d,I)",hist,"order/FM/LP",out[4],out[5],out[3],
              "max vars after order closure",out[6],"elapsed",round(time.monotonic()-start,1),flush=True)
        assert status>=0
        if status:break
```
