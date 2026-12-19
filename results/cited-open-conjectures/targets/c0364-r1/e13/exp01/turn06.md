```python
from pathlib import Path
from tempfile import TemporaryDirectory
from functools import lru_cache
from fractions import Fraction
from math import lcm, comb
import ctypes as C
import shutil, subprocess, time, traceback
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import hstack, csr_matrix, eye
from sympy import Matrix

# Finish the missing area-22 suffix. At area 23 use reversal orbits:
# rotation of a skew diagram in its bounding rectangle replaces (L,N) by
# (N^c,L^c), preserving every stretched LR coefficient by GL duality.
# Rotation commutes with transposition. Thus d and I also agree on each pair.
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
using U=unsigned __int128;
using Row=array<int,4>;
using CB=int(*)(int,const int*,const int*,const int*,const int*);
void ck(bool b,const char*s){if(!b)throw runtime_error(s);}
struct Rec{int c=0;U w[3]{};};
vector<P> part,state;map<P,int> ids;
P pid,last;vector<array<P,2>> trans;vector<Rec> buf,ends;int root;
void gen(int a,int m,P&p){
    if(!a){ids[p]=part.size();part.push_back(p);return;}
    for(int i=min(a,m);i;i--){p.push_back(i);gen(a-i,i,p);p.pop_back();}
}
extern "C" void init(){
    P p;for(int a=1;a<=23;a++)gen(a,a,p);
    state.resize(part.size());
    for(int k=0;k<(int)part.size();k++){
        auto&s=part[k];state[k].assign(s.size(),-1);
        for(int i=0;i<(int)s.size();i++)if(i+1==(int)s.size()||s[i]>s[i+1]){
            state[k][i]=pid.size();pid.push_back(k);last.push_back(i);
        }
    }
    trans.resize(pid.size());
    for(int k=0;k<(int)part.size();k++){
        auto&s=part[k];if(accumulate(s.begin(),s.end(),0)==23)continue;
        for(int i=0;i<=(int)s.size();i++)if(!i||i==(int)s.size()||s[i-1]>s[i]){
            P q=s;if(i==(int)s.size())q.push_back(1);else q[i]++;
            int d=state[ids.at(q)][i];for(int j:state[k])if(j>=0)trans[j][i>last[j]].push_back(d);
        }
    }
    root=state[ids.at(P{1})][0];buf.resize(pid.size());ends.resize(part.size());
}
P tr(const P&p){
    P q;for(int j=1;!p.empty()&&j<=p[0];j++){
        int i=0;while(i<(int)p.size()&&p[i]>=j)i++;q.push_back(i);
    }return q;
}
void merge(Rec&a,const Rec&b,bool words,int letter){
    if(words&&a.c+b.c<=3)for(int j=0;j<b.c;j++)
        a.w[a.c+j]=letter<0?b.w[j]:(b.w[j]<<4)|unsigned(letter);
    a.c=min(4,a.c+b.c);
}
vector<pair<int,Rec>> dp(const P&r,bool words){
    int a=0,mask=0;for(int x:r){a+=x;mask|=1<<a;}
    P cur{root},out;buf[root].c=1;buf[root].w[0]=0;
    for(int t=1;t<a;t++){
        out.clear();
        for(int s:cur){
            for(int d:trans[s][(mask>>t)&1]){
                if(!buf[d].c)out.push_back(d);
                merge(buf[d],buf[s],words,last[d]);
            }buf[s].c=0;
        }cur.swap(out);
    }
    out.clear();for(int s:cur){
        int k=pid[s];if(!ends[k].c)out.push_back(k);
        merge(ends[k],buf[s],words,-1);buf[s].c=0;
    }
    vector<pair<int,Rec>> ans;
    for(int k:out){if(ends[k].c==3)ans.emplace_back(k,ends[k]);ends[k].c=0;}
    return ans;
}
struct Geometry{
    int n,V,p=1;
    P ix,H;vector<Row>rh,rr;
    static int idx(int i,int j){return j*(j+1)/2+i;}
    Geometry(int n):n(n),V(idx(n,n)+1),ix(V),H(3*V){
        for(int j=2;j<n;j++)for(int i=1;i<j;i++)ix[idx(i,j)]=p++;
        ck(p<=128,"order size");
        for(int j=2;j<=n;j++)for(int i=1;i<j;i++){
            int a=idx(i,j),b=idx(i-1,j-1),c=idx(i-1,j),d=idx(i,j-1);
            rh.push_back({a,b,c,d});rh.push_back({b,d,idx(i-1,j-2),a});rh.push_back({d,a,b,idx(i+1,j)});
        }
        for(Row r:rh){for(int&x:r)x=ix[x];rr.push_back(r);}
    }
    bool pinned(const vector<Row>&active,int k,int j){
        // Bit 0 proves nonnegativity; bit 1 proves nonpositivity.
        unsigned char bounds[128]={};
        bounds[0]=bounds[k]=bounds[j]=3;
        for(;;){
            int changes=0;
            auto add=[&](int x,int b){if(!(bounds[x]&b)){bounds[x]|=b;changes++;}};
            for(auto[a,b,c,d]:active){
                if((bounds[c]&bounds[d])&1){
                    if(bounds[a]&2)add(b,1);if(bounds[b]&2)add(a,1);
                }
                if((bounds[a]&bounds[b])&2){
                    if(bounds[c]&1)add(d,2);if(bounds[d]&1)add(c,2);
                }
            }
            if(!changes)break;
        }
        if(all_of(bounds,bounds+p,[](int b){return b==3;}))return true;
        U ord[128],bit[128];
        for(int x=0;x<p;x++)ord[x]=bit[x]=U(1)<<x;
        for(int x=0;x<p;x++){
            if(bounds[x]&1)ord[0]|=bit[x];if(bounds[x]&2)ord[x]|=1;
        }
        for(;;){
            for(int w=0;w<p;w++)for(int x=0;x<p;x++)if(ord[x]&bit[w])ord[x]|=ord[w];
            bool change=false;
            auto link=[&](int a,int b){if(!(ord[a]&bit[b])){ord[a]|=bit[b];change=true;}};
            for(auto[a,b,c,d]:active){
                if(ord[a]&bit[c])link(d,b);if(ord[a]&bit[d])link(c,b);
                if(ord[b]&bit[c])link(d,a);if(ord[b]&bit[d])link(c,a);
            }
            if(!change)break;
        }
        for(int x=1;x<p;x++)if(!(ord[x]&1)||!(ord[0]&bit[x]))return false;
        return true;
    }
    int classify(const P&L,const P&M,const P&N,const Rec&r,int*o,CB cb){
        int A=accumulate(M.begin(),M.end(),0);
        for(int w=0;w<3;w++){
            int word[24];U z=r.w[w];for(int t=A-1;t>=0;t--){word[t]=z&15;z>>=4;}
            int*h=H.data()+w*V,pos=0,lam=0;P used(n,0);h[0]=0;
            for(int j=1;j<=n;j++){
                for(int t=0;t<N[j-1]-L[j-1];t++){
                    int i=word[pos++];ck(i<j,"ballot bound");used[i]++;
                }
                lam+=L[j-1];h[idx(0,j)]=lam;
                for(int i=1;i<=j;i++)h[idx(i,j)]=h[idx(i-1,j)]+used[i-1];
            }ck(used==M,"boundary content");
        }
        P u(p),v(p),cand;
        for(int t=0;t<V;t++){
            int x=ix[t];u[x]=H[t+V]-H[t];v[x]=H[t+2*V]-H[t];
            ck(x||(!u[x]&&!v[x]),"fixed boundary");if(u[x]||v[x])cand.push_back(x);
        }
        ck(!cand.empty(),"distinct hives");
        int k=cand.front(),j=0;for(int x:cand)if(u[k]*v[x]!=v[k]*u[x]){j=x;break;}
        int d=1+int(j!=0),interior=7,support=0;
        vector<Row> active;
        for(int i=0;i<(int)rh.size();i++){
            auto[a,b,c,e]=rh[i];int mask=0;
            for(int w=0;w<3;w++){
                int*h=H.data()+w*V,s=h[a]+h[b]-h[c]-h[e];ck(s>=0,"rhombus");
                if(s)mask|=1<<w;
            }
            if(mask){interior&=mask;support|=1<<mask;}else active.push_back(rr[i]);
        }
        int I=__builtin_popcount(interior);
        if(!pinned(active,k,j)||(d==2&&I)){o[3]++;return cb(n,L.data(),M.data(),N.data(),H.data());}

        // Extra direct check: supporting rhombi cut out exactly the integer
        // segment or triangle. Primitive directions/minors certify its lattice.
        bool whole=false;
        if(d==2){
            int gcdmin=0;
            for(int i:cand){
                for(int t:cand)gcdmin=gcd(gcdmin,u[i]*v[t]-v[i]*u[t]);
                if(gcdmin==1)break;
            }
            whole=(gcdmin==1&&(support&2)&&(support&4)&&(support&16));
        }else{
            int coords[3]={0,u[k],v[k]},order[3]={0,1,2};
            sort(order,order+3,[&](int a,int b){return coords[a]<coords[b];});
            int f=order[0],mid=order[1],t=order[2],g=0;
            bool midpt=true;
            for(int a=0;a<V;a++){
                g=gcd(g,H[mid*V+a]-H[f*V+a]);
                midpt&=(2*H[mid*V+a]==H[f*V+a]+H[t*V+a]);
            }
            whole=(midpt&&g==1&&(support&(1<<(7^(1<<f))))&&(support&(1<<(7^(1<<t)))));
        }
        if(whole)o[4]++;else o[5]++;
        return 4*d+I;
    }
};
double now(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}
extern "C" int run(int A,int skip,int reverse,double seconds,int*o,CB cb){
    try{
        int n=A-8,index=0,status=0;P orig(9,1);Geometry geom(n);double end=now()+seconds;
        auto rec=[&](auto&&rec,int i,int e)->void{
            if(status)return;
            if(i<8){for(int x=0;x<=e&&!status;x++){orig[i]=1+x;rec(rec,i+1,e-x);}return;}
            if(index++<skip)return;if(now()>end){status=1;return;}
            orig[8]=1+e;o[0]++;
            P rev(orig.rbegin(),orig.rend());if(reverse&&rev<orig)return;
            int mult=1+(reverse&&orig!=rev);o[6]+=mult;
            auto src=dp(orig,false);if(src.empty())return;
            P l(9),v(9);int b=0;
            for(int t=8;t>=0;t--){l[t]=b;v[t]=b+orig[t];b+=orig[t]-1;}
            P L=tr(l),N=tr(v);L.resize(n);ck((int)N.size()==n,"rank");
            P rows(n);for(int t=0;t<n;t++)rows[t]=N[t]-L[t];
            auto dst=dp(rows,true);set<int>want;
            for(auto&z:src)want.insert(ids.at(tr(part[z.first])));
            ck(dst.size()==want.size(),"conjugation cardinality");
            for(auto&z:dst){
                ck(want.erase(z.first)==1,"conjugate target");P M=part[z.first];M.resize(n);
                int code=geom.classify(L,M,N,z.second,o,cb);
                if(code<0){status=-1;return;}
                o[1]++;o[2]+=mult;o[16+code]+=mult;
                if(code/4>=3||(code/4==2&&code%4)){status=2;return;}
            }
        };
        rec(rec,0,A-9);return status;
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
            print("HIT (lambda,mu,nu)",B,"exact base",c,"dimension",d,"interior",I,
                  "three internal hive vectors",H[:,ixin].tolist(),flush=True)
            if d==2:
                c2=lr(B,2);assert c2==6+I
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
    lib.init.argtypes=[];lib.init.restype=None;lib.init()
    lib.run.argtypes=[C.c_int,C.c_int,C.c_int,C.c_double,IP,CB];lib.run.restype=C.c_int
    for area,skip,reverse in [(22,191935,0),(23,0,1)]:
        remaining=253-(time.monotonic()-start)
        if remaining<=0:break
        out=(C.c_int*1024)()
        status=lib.run(area,skip,reverse,remaining,out,fallback)
        hist={(i//4,i%4):out[i+16] for i in range(1008) if out[i+16]}
        print("rank,area",area-8,area,"source indices visited",(skip,skip+out[0]),
              "source shapes covered incl. reversals",out[6],"status",status,
              "base-three triples directly processed / covered",out[1],out[2],
              "(d,I) incl. reversals",hist,"LP fallbacks",out[3],
              "direct whole-segment/triangle certificates / inconclusive",out[4],out[5],
              "elapsed",round(time.monotonic()-start,1),flush=True)
        assert status>=0
        if status:break
        assert skip+out[0]==comb(area-1,8) and out[6]==comb(area-1,8)-skip
        if area==22:
            seg=5856+hist.get((1,1),0)
            tri=2392564+hist.get((2,0),0)
            print("completed area 22: segments",seg,"planar I=0",tri,
                  "cumulative areas 9..22:",16876+seg,3235144+tri,flush=True)
```
