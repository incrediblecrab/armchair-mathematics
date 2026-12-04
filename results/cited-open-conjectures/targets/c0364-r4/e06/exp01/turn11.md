```python
# A scale-15 outsider must either leave the base plane or cross one of
# the three edges within it. Both events depend only on which rhombi
# still touch the base triangle, not on the magnitudes of larger slacks.
import os, shutil, subprocess, tempfile
from ctypes.util import find_library
from itertools import permutations
import numpy as np

nodes=[(i,j) for j in range(8) for i in range(j+1)]
idx={v:k for k,v in enumerate(nodes)}
ins=[v for v in nodes if 0<v[0]<v[1]<7]
I=[idx[v] for v in ins]
R=[]
for j in range(7):
    for i in range(j):
        R.append(tuple(idx[v] for v in ((i,j),(i+1,j+1),(i+1,j),(i,j+1))))
    for i in range(1,j+1):
        R.append(tuple(idx[v] for v in ((i,j),(i-1,j),(i-1,j-1),(i,j+1))))
        R.append(tuple(idx[v] for v in ((i,j),(i,j+1),(i-1,j),(i+1,j+1))))
F=np.zeros((63,36),dtype=np.int8)
for r,(a,b,c,d) in enumerate(R):
    F[r,[a,b]]=1;F[r,[c,d]]=-1
D=F[:,I]
eid={frozenset((a,b)):r for r,(a,b,c,d) in enumerate(R)}
eq=[]
for i,j in ins:
    z=[eid[frozenset((idx[i,j],idx[i+x,j+y]))] for x,y in
       ((1,0),(1,1),(0,1),(-1,0),(-1,-1),(0,-1))]
    for k in range(3):
        a,b,c,d=[z[(t+k)%6] for t in (0,1,3,4)]
        assert np.array_equal(F[a]+F[b],F[c]+F[d])
        eq.append((a,b,c,d))
N=32768
B=((np.arange(N)[:,None]>>np.arange(15))&1).astype(np.int8)
W=np.vstack((B,-B));dw=W@D.T
def pack(a):
    return np.packbits(np.pad(a,((0,0),(0,1))),axis=1,bitorder="little").copy().view("<u8").ravel()
m1,m2=pack(dw<=-1),pack(dw<=-2)
cov=np.zeros(2*N,dtype=bool);cov[[0,N]]=True
mins=[]
for i in np.argsort(np.maximum(0,-dw).sum(axis=1),kind="stable"):
    if not cov[i]:
        mins.append(int(i))
        cov|=((m1&m1[i])==m1[i])&((m2&m2[i])==m2[i])
K=sorted(set(mins)|{i^N for i in mins})
assert len(K)==4108
T=[]
for perm in permutations(range(3)):
    t=[]
    for i,j in ins:
        b=(i,j-i,7-j);x,y,z=(b[k] for k in perm)
        t.append(ins.index((x,x+y)))
    ids=B.astype(np.int32)@(1<<np.array(t,dtype=np.int32))
    T.append(np.concatenate((ids,ids+N)))
raw=b"".join(a.tobytes() for a in (m1,m2,np.array(T,dtype=np.int32),np.array(K,dtype=np.int32),
    np.array(R,dtype=np.int32),np.array(eq,dtype=np.int32),np.array(I,dtype=np.int32)))

src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
extern "C" {void* Z3_mk_config();void Z3_del_config(void*);void* Z3_mk_context(void*);
void Z3_del_context(void*);const char* Z3_eval_smtlib2_string(void*,const char*);}
using U=uint64_t;using X=array<int,15>;using H=array<int,36>;using S=array<int,63>;
using E=array<int,4>;using Pair=pair<int,int>;
constexpr int N=32768,M=65536,INF=1<<27;
U m1[M],m2[M];int T[6][M],K[4108],ii[15],mi[M],ip[36];bool basis[M];
E R[63],eqs[45];
auto start=chrono::steady_clock::now();
double sec(){return chrono::duration<double>(chrono::steady_clock::now()-start).count();}
int inv(int u){return u^N;}
int dif(int v,int u){
    int a=v%N,b=u%N;
    if((v^u)&N)return (a&b)?-1:((a|b)|(v&N));
    if(!(b&~a))return (a^b)|(v&N);
    if(!(a&~b))return (a^b)|(inv(v)&N);
    return -1;
}
unsigned code(int u,int v){if(u>v)swap(u,v);return (unsigned(u)<<16)|unsigned(v);}
unsigned rep(int u,int v){unsigned k=code(u,v);for(auto&t:T)k=min(k,code(t[u],t[v]));return k;}
int val(int u,int k){return ((u>>k)&1)*((u&N)?-1:1);}
int slope(int u,int r){
    U bit=U(1)<<r;return !!(m1[inv(u)]&bit)+!!(m2[inv(u)]&bit)-!!(m1[u]&bit)-!!(m2[u]&bit);
}
int der(const H&h,const E&r){return h[r[0]]+h[r[1]]-h[r[2]]-h[r[3]];}
int id(int i,int j){return j*(j+1)/2+i;}
template<class A>void show(const A&a){cout<<"[";for(int x:a)cout<<x<<",";cout<<"]";}
struct SMT{
    void*z=nullptr;
    string run(const string&s){return Z3_eval_smtlib2_string(z,s.c_str());}
    void put(const string&s){string r=run(s);if(r.find_first_not_of("\n \t\r")!=string::npos){cerr<<r<<endl;abort();}}
    void reset(){if(z)Z3_del_context(z);void*c=Z3_mk_config();z=Z3_mk_context(c);Z3_del_config(c);}
    ~SMT(){if(z)Z3_del_context(z);}
} Z,G;
void init(){
    Z.reset();G.reset();ostringstream s,g;
    s<<"(set-logic QF_LIA)\n(declare-const off Bool)\n";
    for(int r=0;r<63;r++)s<<"(declare-const s"<<r<<" Int)\n";
    for(auto [a,b,c,d]:eqs)s<<"(assert (= (+ s"<<a<<" s"<<b<<") (+ s"<<c<<" s"<<d<<")))\n";
    g<<"(set-option :produce-unsat-cores true)\n(set-logic QF_LRA)\n";
    for(int k=0;k<15;k++)g<<"(declare-const y"<<k<<" Real)\n";
    g<<"(assert (or";for(int k=0;k<15;k++)g<<" (distinct y"<<k<<" 0)";g<<"))\n";
    for(int r=0;r<63;r++){
        g<<"(declare-const b"<<r<<" Bool)\n(assert (=> b"<<r<<" (>= (+ 0";
        for(int j=0;j<4;j++)if(ip[R[r][j]]>=0){
            int k=ip[R[r][j]];if(j<2)g<<" y"<<k;else g<<" (- y"<<k<<")";}
        g<<") 0)))\n";
    }
    for(int k=0;k<15;k++)g<<"(declare-const p"<<k<<" Bool)\n(assert (=> p"<<k<<" (= y"<<k<<" 0)))\n";
    Z.put(s.str());G.put(g.str());
}
S model(){
    ostringstream q;q<<"(get-value (";for(int r=0;r<63;r++)q<<" s"<<r;q<<"))";
    string text=Z.run(q.str());for(char&c:text)if(c=='('||c==')')c=' ';
    istringstream f(text);S out{};string name;int v,n=0;
    while(f>>name>>v){assert(name=="s"+to_string(n)&&v>=0&&v<100000);out[n++]=v;}
    assert(n==63);return out;
}
map<string,long long>diag;
struct Shape{
    X u{},v{},extra{};S L{},du{},dv{};int p=-1,q=-1,det=0,count=0;
    bool found=false,full=false;U common=0,edge[3]{};int uid,vid;
    vector<vector<Pair>> stored;
    Shape(int a,int b):uid(a),vid(b){
        for(int k=0;k<15;k++){u[k]=val(a,k);v[k]=val(b,k);}
        for(int j=0;j<15&&!det;j++)for(int i=0;i<j&&!det;i++){
            p=i;q=j;det=u[p]*v[q]-u[q]*v[p];}
        assert(abs(det)==1);
        for(int r=0;r<63;r++){
            du[r]=slope(a,r);dv[r]=slope(b,r);L[r]=max({0,-du[r],-dv[r]});
            int x=L[r],y=x+du[r],z=x+dv[r];U t=U(1)<<r;
            if(!x&&!y&&!z)common|=t;
            if(x&&!y&&!z)edge[0]|=t;
            if(!x&&y&&!z)edge[1]|=t;
            if(!x&&!y&&z)edge[2]|=t;
        }
    }
    bool expected(const X&x,int m){
        int a=(x[p]*v[q]-x[q]*v[p])/det,b=(u[p]*x[q]-u[q]*x[p])/det;
        if(a<0||b<0||a+b>m)return false;
        for(int k=0;k<15;k++)if(x[k]!=a*u[k]+b*v[k])return false;
        return true;
    }
    void visit(const S&s,H l,H h,int m){
        for(;;){
            bool ch=false;
            for(int r=0;r<63;r++){
                auto [a,b,c,d]=R[r];int z=m*s[r]+h[a]+h[b]-l[c]-l[d];
                if(z<0)return;
                for(int k:{a,b})if(h[k]-z>l[k]){l[k]=h[k]-z;ch=true;}
                for(int k:{c,d})if(l[k]+z<h[k]){h[k]=l[k]+z;ch=true;}
            }
            if(!ch)break;
        }
        int k=-1;for(int t:ii)if(l[t]<h[t]&&(k<0||h[t]-l[t]<h[k]-l[k]))k=t;
        if(k<0){
            X x;for(int j=0;j<15;j++)x[j]=l[ii[j]];
            ++count;if(!expected(x,m)){extra=x;found=true;}return;
        }
        for(int t=l[k];t<=h[k]&&(full||!found);t++){H ll=l,hh=h;ll[k]=hh[k]=t;visit(s,ll,hh,m);}
    }
    bool scan(const S&s,int m,bool all=false){
        int c=(*max_element(s.begin(),s.end())+1)/2;H l{},h{};
        for(int k:ii){l[k]=-182*m*c;h[k]=182*m*c;}
        count=0;found=false;full=all;visit(s,l,h,m);
        if(!found)assert(count==(m+1)*(m+2)/2);return found;
    }
    S need(const X&x){
        H f{};for(int k=0;k<15;k++)f[ii[k]]=x[k];
        S s=L;for(int r=0;r<63;r++)s[r]=max(s[r],-der(f,R[r]));return s;
    }
    bool fourth(const S&s){
        for(auto &cl:stored){bool ok=true;for(auto [r,t]:cl)if(s[r]<t){ok=false;break;}if(ok)return true;}
        if(!scan(s,1))return false;
        S g=need(extra);vector<Pair>cl;
        for(int r=0;r<63;r++)if(g[r]>L[r])cl.emplace_back(r,g[r]);
        stored.push_back(cl);return true;
    }
    bool balance(S&lo,S&hi){
        for(int pass=0;pass<70;pass++){
            bool ch=false;
            for(auto e:eqs)for(int turn=0;turn<2;turn++){
                auto [a,b,c,d]=e;
                if(hi[c]!=INF && hi[d]!=INF && lo[a]+lo[b]>hi[c]+hi[d])return false;
                for(int k:{a,b}){int j=k==a?b:a;
                    if(hi[j]!=INF){int t=lo[c]+lo[d]-hi[j];if(t>lo[k]){lo[k]=t;ch=true;}}
                    if(hi[c]!=INF&&hi[d]!=INF){int t=hi[c]+hi[d]-lo[j];if(t<hi[k]){hi[k]=t;ch=true;}}
                    if(hi[k]<lo[k])return false;}
                rotate(e.begin(),e.begin()+2,e.end());}
            if(!ch||*max_element(lo.begin(),lo.end())>30)break;
        }
        return true;
    }
    bool propagate(S&lo,S&hi,int passes,bool look){
        for(int it=0;it<passes;it++){
            if(!balance(lo,hi)||fourth(lo))return false;
            bool ch=false;
            for(int r=0;r<63;r++)if(lo[r]<hi[r]){
                S l=lo,h=hi;++l[r];
                if((look&&!balance(l,h))||fourth(l)){hi[r]=lo[r];ch=true;}
            }
            if(!ch)break;
        }
        return balance(lo,hi)&&!fourth(lo);
    }
    U tight(const S&s){U b=0;for(int r=0;r<63;r++)if(s[r]==L[r])b|=U(1)<<r;return b;}
    // The centroid permits both signs of u,v as tangent directions.
    // Subtract their unique combination that zeros the pivot coordinates.
    // A nonzero remainder satisfies D_r y>=0 on every common tight row.
    pair<bool,U> pinned(U mask){
        mask&=common;
        if(__builtin_popcountll(mask)<13)return {false,0};
        ostringstream s;s<<"(check-sat-assuming (p"<<p<<" p"<<q;
        for(U m=mask;m;m&=m-1)s<<" b"<<__builtin_ctzll(m);
        s<<"))";string ans=G.run(s.str());
        if(ans.find("unsat")==string::npos){assert(ans.find("sat")!=string::npos);return {false,0};}
        string txt=G.run("(get-unsat-core)");for(char&c:txt)if(c=='('||c==')')c=' ';
        string name;istringstream ss(txt);U core=0;
        while(ss>>name)if(name[0]=='b')core|=U(1)<<stoi(name.substr(1));
        assert(core&&!(core&~mask));return {true,core};
    }
    void cert(const S&s){
        H f;f.fill(-1000000);f[0]=f[1]=f[2]=0;
        for(int j=0;j<36;j++)for(int r=0;r<63;r++){
            int miss=0,k=-1,rem=s[r],sign=0;
            for(int t=0;t<4;t++){int v=R[r][t],sg=t<2?1:-1;
                if(f[v]==-1000000){++miss;k=v;sign=sg;}else rem-=sg*f[v];}
            if(miss==1)f[k]=sign*rem;
        }
        for(int r=0;r<63;r++)assert(der(f,R[r])==s[r]);
        int a=max({0,f[id(0,6)]-f[id(0,7)],f[id(6,6)]-f[id(7,7)]}),
            b=max(0,f[id(6,7)]-f[id(7,7)]);
        for(int j=0;j<=7;j++)for(int i=0;i<=j;i++)f[id(i,j)]+=a*j+b*i;
        array<int,7>la,mu,nu;for(int j=1;j<=7;j++){
            la[j-1]=f[id(0,j)]-f[id(0,j-1)];mu[j-1]=f[id(j,7)]-f[id(j-1,7)];
            nu[j-1]=f[id(j,j)]-f[id(j-1,j-1)];}
        assert(!scan(s,1)&&count==3);
        cout<<"COUNTEREXAMPLE partitions ";for(auto a:{la,mu,nu}){assert(a[6]>=0&&is_sorted(a.rbegin(),a.rend()));show(a);}
        set<X> base;for(auto x:{X{},u,v}){for(int k=0;k<15;k++)x[k]+=f[ii[k]];base.insert(x);}
        cout<<" ordered base ";for(auto x:base)show(x);cout<<endl;
        for(int m=2;m<=15;m++)if(scan(s,m,true)){
            for(int k=0;k<15;k++)extra[k]+=m*f[ii[k]];
            cout<<"first failure M="<<m<<" exact H="<<count<<" outside=";show(extra);cout<<endl;exit(0);}
        abort();
    }
    string query(int maxmodels,int ms){
        S lo=L,hi;hi.fill(INF);
        if(!propagate(lo,hi,8,true))return "incompatible";
        U fixed=tight(hi);auto [pin,core]=pinned(fixed);
        bool es[3];int ne=0;
        for(int e=0;e<3;e++){
            es[e]=!(fixed&edge[e]);
            if(es[e]){
                S l=lo,h=hi;
                for(U m=edge[e];m;m&=m-1){int r=__builtin_ctzll(m);l[r]=max(l[r],L[r]+1);}
                es[e]=propagate(l,h,6,true);
            }
            ne+=es[e];
        }
        if(pin&&!ne)return "triangle by forced rows";
        // Look ahead on each remaining common row: an impossible release
        // is a certified equality at every compatible base-three boundary.
        if(!pin){
            for(U m=common&~fixed;m;m&=m-1){
                int r=__builtin_ctzll(m);if(lo[r]!=L[r])continue;
                S l=lo,h=hi;++l[r];
                if(!propagate(l,h,5,true)){hi[r]=L[r];fixed|=U(1)<<r;}
            }
            if(!propagate(lo,hi,6,true))return "lookahead incompatible";
            fixed=tight(hi);pin=pinned(fixed).first;
            for(int e=0;e<3;e++)if(es[e]&&(fixed&edge[e])){es[e]=false;--ne;}
            if(pin&&!ne)return "triangle by lookahead";
        }
        ostringstream f;f<<"(push)\n";
        for(int r=0;r<63;r++){
            f<<"(assert (>= s"<<r<<" "<<lo[r]<<"))\n";
            if(hi[r]!=INF)f<<"(assert (<= s"<<r<<" "<<hi[r]<<"))\n";}
        if(pin)f<<"(assert (not off))\n";
        f<<"(assert (or off";
        for(int e=0;e<3;e++)if(es[e]){
            f<<" (and true";for(U m=edge[e];m;m&=m-1){int r=__builtin_ctzll(m);f<<" (> s"<<r<<" "<<L[r]<<")";}f<<")";}
        f<<"))\n";
        // Short no-fourth clauses from every indicator displacement at
        // each base vertex. Omit rows already covered by the lower bound.
        set<vector<Pair>> shortcuts;
        for(int o=0;o<3;o++){
            int a=o==0?-1:o==1?uid:vid;U z1=0,z2=0,no1=0,no2=0;
            S ds{};if(o)ds=(o==1?du:dv);
            for(int r=0;r<63;r++){
                U bit=U(1)<<r;int l=lo[r]+ds[r],h=hi[r]+ds[r];
                if(l<1)z1|=bit;if(l<2)z2|=bit;if(h<1)no1|=bit;if(h<2)no2|=bit;}
            int d=dif(vid,uid),e1,e2;
            if(o==0){e1=uid;e2=vid;}else if(o==1){e1=inv(uid);e2=d;}
            else{e1=inv(vid);e2=d<0?-1:inv(d);}
            for(int w=1;w<M;w++)if(w!=N&&w!=e1&&w!=e2&&!(m1[w]&no1)&&!(m2[w]&no2)){
                U t2=m2[w]&z2,need=(m1[w]&z1)|t2;
                if(__builtin_popcountll(need)>3)continue;
                vector<Pair>cl;
                for(U m=need;m;m&=m-1){int r=__builtin_ctzll(m);
                    cl.emplace_back(r,((t2>>r)&1?2:1)-ds[r]);}
                shortcuts.insert(cl);
            }
        }
        for(auto&cl:shortcuts){
            f<<"(assert (or false";for(auto [r,k]:cl)f<<" (< s"<<r<<" "<<k<<")";f<<"))\n";}
        Z.put(f.str());
        auto forbidcore=[&](U core){
            ostringstream z;z<<"(assert (or (not off)";
            for(U m=core&~fixed;m;m&=m-1){int r=__builtin_ctzll(m);z<<" (> s"<<r<<" 0)";}
            z<<"))";Z.put(z.str());
        };
        if(!pin){
            auto pair=pinned(tight(lo));
            if(pair.first)forbidcore(pair.second);
        }
        string status="budget";
        for(int it=0;it<maxmodels;it++){
            string ans=Z.run("(set-option :timeout "+to_string(ms)+")\n(check-sat)");
            if(ans.find("unsat")!=string::npos){status="SMT UNSAT";break;}
            if(ans.find("unknown")!=string::npos){status="timeout";break;}
            assert(ans.find("sat")!=string::npos);
            S s=model();U tightnow=tight(s);bool crosses=false;
            for(int e=0;e<3;e++)if(es[e]&&!(edge[e]&tightnow))crosses=true;
            if(!crosses){
                auto [ok,core]=pinned(tightnow);
                if(ok){forbidcore(core);++diag["plane cores"];continue;}
            }
            if(!scan(s,1)){assert(scan(s,15));cert(s);}
            S g=need(extra);
            for(int r=0;r<63;r++)if(g[r]>lo[r]){
                S t=g;t[r]=lo[r];if(scan(t,1))g=need(extra);}
            ostringstream cut;cut<<"(assert (or false";
            for(int r=0;r<63;r++)if(g[r]>lo[r])cut<<" (< s"<<r<<" "<<g[r]<<")";
            cut<<"))";Z.put(cut.str());++diag["fourth cuts"];
        }
        Z.put("(pop)");return status;
    }
};
template<class T> void rd(T*p,size_t n){if(fread(p,sizeof(T),n,stdin)!=n)abort();}
int main(){
    rd(m1,M);rd(m2,M);for(auto&t:T)rd(t,M);rd(K,4108);
    for(auto&r:R)rd(r.data(),4);for(auto&r:eqs)rd(r.data(),4);rd(ii,15);
    fill(ip,ip+36,-1);for(int k=0;k<15;k++)ip[ii[k]]=k;
    for(int u:K)basis[u]=true;
    for(int i=0;i<M;i++){mi[i]=i;for(auto&t:T)mi[i]=min(mi[i],t[i]);}
    vector<Pair>todo;
    for(int i=0;i<4108;i++){
        int u=K[i];if(mi[u]!=u)continue;
        U un=m1[u],un2=m2[u],up=m1[inv(u)],up2=m2[inv(u)];
        for(int j=i+1;j<4108;j++){
            int v=K[j];if(v==inv(u)||mi[v]<u)continue;
            unsigned key=code(u,v);if(rep(u,v)!=key)continue;
            int d=dif(v,u);
            if(d>=0&&basis[d]&&(rep(inv(u),d)<key||rep(inv(v),inv(d))<key))continue;
            U vn=m1[v],vn2=m2[v],vp=m1[inv(v)],vp2=m2[inv(v)];
            U gt=(up2&~vp2)|(up&~vp)|(~un&vn)|(~un2&vn2);
            U lt=(vp2&~up2)|(vp&~up)|(~vn&un)|(~vn2&un2);
            if(!(un&vn)||!(up&gt)||!(vp&lt))continue;
            Shape s(u,v);if(!s.scan(s.L,1)&&!s.scan(s.L,15))todo.emplace_back(u,v);
        }
    }
    assert(todo.size()==13267);
    for(int round=0;round<3&&!todo.empty();round++){
        vector<Pair>pending;map<string,int>stats;int i=0;
        for(auto [u,v]:todo){
            if(sec()>248)break;if(i%160==0)init();
            Shape s(u,v);string ans=s.query(round==0?35:round==1?180:1000,round==0?80:round==1?400:1500);
            ++stats[ans];++i;if(ans=="timeout"||ans=="budget")pending.emplace_back(u,v);
        }
        pending.insert(pending.end(),todo.begin()+i,todo.end());
        cout<<"round "<<round<<" processed "<<i<<"/"<<todo.size()<<" ";
        for(auto[k,v]:stats)cout<<k<<"="<<v<<" ";cout<<"pending="<<pending.size()<<" ";
        for(auto[k,v]:diag)cout<<k<<"="<<v<<" ";cout<<"seconds="<<sec()<<endl;
        if(sec()>248||round==2){
            if(pending.size()<2500){cout<<"pending IDs";for(auto[u,v]:pending)cout<<" "<<u<<":"<<v;cout<<endl;}
            break;
        }
        todo.swap(pending);
    }
}
'''
compiler=shutil.which("g++") or shutil.which("clang++")
lib=find_library("z3")
assert compiler and lib
with tempfile.TemporaryDirectory() as td:
    path=os.path.join(td,"tangent.cpp")
    with open(path,"w") as f:f.write(src)
    exe=os.path.join(td,"tangent")
    subprocess.run([compiler,"-std=c++17","-O3","-march=native",path,"-o",exe,"-l:"+lib],check=True)
    subprocess.run([exe],input=raw,check=True,timeout=273)
```
