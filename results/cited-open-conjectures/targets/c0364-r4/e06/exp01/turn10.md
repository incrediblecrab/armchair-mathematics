```python
# Use exact global slack compatibility, not just local deficit branching.
# Give the 6,384 minimum-slack witnesses priority. For those shapes any
# compatible integral slack with just three base hives is a counterexample.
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
extern "C" {
void* Z3_mk_config();void Z3_del_config(void*);
void* Z3_mk_context(void*);void Z3_del_context(void*);
const char* Z3_eval_smtlib2_string(void*,const char*);
}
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
    void reset(){
        if(z)Z3_del_context(z);
        void*c=Z3_mk_config();z=Z3_mk_context(c);Z3_del_config(c);
        ostringstream s;s<<"(set-logic QF_LIA)\n";
        for(int r=0;r<63;r++)s<<"(declare-const s"<<r<<" Int)\n";
        for(int k=0;k<15;k++)s<<"(declare-const y"<<k<<" Int)\n";
        for(auto [a,b,c,d]:eqs)s<<"(assert (= (+ s"<<a<<" s"<<b<<") (+ s"<<c<<" s"<<d<<")))\n";
        for(int r=0;r<63;r++){
            s<<"(define-fun dy"<<r<<" () Int (+ 0";
            for(int j=0;j<4;j++)if(ip[R[r][j]]>=0){
                int k=ip[R[r][j]];if(j<2)s<<" y"<<k;else s<<" (- y"<<k<<")";
            }
            s<<"))\n";
        }
        put(s.str());
    }
    S model(){
        ostringstream q;q<<"(get-value (";for(int r=0;r<63;r++)q<<" s"<<r;q<<"))";
        string text=run(q.str());for(char&c:text)if(c=='('||c==')')c=' ';
        istringstream f(text);S out{};string name;int v,n=0;
        while(f>>name>>v){assert(name=="s"+to_string(n)&&v>=0&&v<100000);out[n++]=v;}
        assert(n==63);return out;
    }
    ~SMT(){if(z)Z3_del_context(z);}
} Z;
long long satmodels=0,sentcuts=0;map<string,int> diag;
struct Shape{
    X u{},v{},extra{};S L{};int p=-1,q=-1,det=0,count=0;bool found=false,full=false;
    vector<vector<Pair>> stored;
    Shape(int a,int b){
        for(int k=0;k<15;k++){u[k]=val(a,k);v[k]=val(b,k);}
        for(int j=0;j<15&&!det;j++)for(int i=0;i<j&&!det;i++){
            p=i;q=j;det=u[p]*v[q]-u[q]*v[p];
        }
        assert(abs(det)==1);for(int r=0;r<63;r++)L[r]=max({0,-slope(a,r),-slope(b,r)});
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
        int c=(*max_element(s.begin(),s.end())+1)/2;
        H l{},h{};for(int k:ii){l[k]=-182*m*c;h[k]=182*m*c;}
        count=0;found=false;full=all;visit(s,l,h,m);
        if(!found)assert(count==(m+1)*(m+2)/2);return found;
    }
    S need(const X&x){H f{};for(int k=0;k<15;k++)f[ii[k]]=x[k];
        S s=L;for(int r=0;r<63;r++)s[r]=max(s[r],-der(f,R[r]));return s;}
    bool fourth(const S&s){
        for(auto &cl:stored){bool ok=true;for(auto [r,t]:cl)if(s[r]<t){ok=false;break;}if(ok)return true;}
        if(!scan(s,1))return false;
        S g=need(extra);vector<Pair>cl;
        for(int r=0;r<63;r++)if(g[r]>L[r])cl.emplace_back(r,g[r]);
        stored.push_back(cl);return true;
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
        cout<<"COUNTEREXAMPLE partitions ";for(auto a:{la,mu,nu}){assert(a[6]>=0&&is_sorted(a.rbegin(),a.rend()));show(a);}
        set<X> base;for(auto x:{X{},u,v}){for(int k=0;k<15;k++)x[k]+=f[ii[k]];base.insert(x);}
        cout<<" ordered base ";for(auto x:base)show(x);cout<<endl;
        assert(!scan(s,1)&&count==3);
        for(int m=2;m<=15;m++)if(scan(s,m,true)){
            for(int k=0;k<15;k++)extra[k]+=m*f[ii[k]];
            cout<<"first failure M="<<m<<" exact H="<<count<<" outside=";show(extra);cout<<endl;exit(0);
        }
        abort();
    }
    // Exact interval hull propagation; INF is never used as a finite upper bound.
    bool balance(S&lo,S&hi){
        for(int pass=0;pass<70;pass++){
            bool ch=false;
            for(auto e:eqs)for(int turn=0;turn<2;turn++){
                auto [a,b,c,d]=e;
                if(hi[c]!=INF && hi[d]!=INF && lo[a]+lo[b]>hi[c]+hi[d])return false;
                for(int k:{a,b}){int j=k==a?b:a;
                    if(hi[j]!=INF){int t=lo[c]+lo[d]-hi[j];if(t>lo[k]){lo[k]=t;ch=true;}}
                    if(hi[c]!=INF&&hi[d]!=INF){int t=hi[c]+hi[d]-lo[j];if(t<hi[k]){hi[k]=t;ch=true;}}
                    if(hi[k]<lo[k])return false;
                }
                rotate(e.begin(),e.begin()+2,e.end());
            }
            if(!ch||*max_element(lo.begin(),lo.end())>30)break;
        }
        return true;
    }
    string query(bool outside,int maxmodels,int ms){
        S lo=L,hi;hi.fill(INF);
        for(int pass=0;pass<6;pass++){
            if(!balance(lo,hi))return "balance";
            if(*max_element(lo.begin(),lo.end())>30)break;
            if(fourth(lo))return "fourth";
            bool ch=false;
            for(int r=0;r<63;r++)if(lo[r]<hi[r]){
                S t=lo;t[r]++;
                if(fourth(t)){hi[r]=lo[r];ch=true;}
            }
            if(!ch)break;
        }
        if(!balance(lo,hi))return "balance";
        ostringstream f;f<<"(push)\n";
        for(int r=0;r<63;r++){
            f<<"(assert (>= s"<<r<<" "<<lo[r]<<"))\n";
            if(hi[r]!=INF)f<<"(assert (<= s"<<r<<" "<<hi[r]<<"))\n";
            if(!outside)f<<"(assert (>= (+ (* 15 s"<<r<<") dy"<<r<<") 0))\n";
        }
        if(!outside){
            auto mul=[](int a,const string&v){return !a?string("0"):(a==1?v:"(- "+v+")");};
            string yp="y"+to_string(p),yq="y"+to_string(q);
            f<<"(define-fun aa () Int (+ "<<mul(v[q]/det,yp)<<" "<<mul(-v[p]/det,yq)<<"))\n"
             <<"(define-fun bb () Int (+ "<<mul(-u[q]/det,yp)<<" "<<mul(u[p]/det,yq)<<"))\n";
            f<<"(assert (or (< aa 0) (< bb 0) (> (+ aa bb) 15)";
            for(int k=0;k<15;k++)if(k!=p&&k!=q)
                f<<" (distinct y"<<k<<" (+ "<<mul(u[k],"aa")<<" "<<mul(v[k],"bb")<<"))";
            f<<"))\n";
        }
        Z.put(f.str());
        string status="budget";
        for(int it=0;it<maxmodels;it++){
            string ans=Z.run("(set-option :timeout "+to_string(ms)+")\n(check-sat)");
            if(ans.find("unsat")!=string::npos){status="SMT UNSAT";break;}
            if(ans.find("unknown")!=string::npos){status="timeout";break;}
            assert(ans.find("sat")!=string::npos);
            ++satmodels;S s=Z.model();
            for(auto [a,b,c,d]:eqs)assert(s[a]+s[b]==s[c]+s[d]);
            if(!scan(s,1)){assert(scan(s,15));cert(s);}
            S g=need(extra);
            for(int r=0;r<63;r++)if(g[r]>lo[r]){
                S t=g;t[r]=lo[r];
                if(scan(t,1))g=need(extra);
            }
            ostringstream cut;cut<<"(assert (or false";int n=0;
            for(int r=0;r<63;r++)if(g[r]>lo[r]){cut<<" (< s"<<r<<" "<<g[r]<<")";++n;}
            cut<<"))";Z.put(cut.str());++sentcuts;
            if(!n){status="fourth";break;}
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
    vector<Pair>group[2];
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
            Shape s(u,v);if(!s.scan(s.L,1))group[s.scan(s.L,15)?0:1].emplace_back(u,v);
        }
    }
    assert(group[0].size()==6384&&group[1].size()==13267);
    for(int g=0;g<2;g++){
        vector<Pair>todo=group[g];
        for(int round=0;round<(g?1:2)&&!todo.empty();round++){
            vector<Pair>pending;map<string,int>stats;int i=0;
            for(auto [u,v]:todo){
                if(sec()>247)break;
                if(i%128==0)Z.reset();
                Shape s(u,v);string ans=s.query(g==0,round?80:8,round?180:35);
                ++stats[ans];++i;
                if(ans=="timeout"||ans=="budget")pending.emplace_back(u,v);
            }
            cout<<"group "<<g<<" (0=minimum outside), round "<<round<<" processed "<<i<<"/"<<todo.size()
                <<" status ";for(auto [k,v]:stats)cout<<k<<"="<<v<<" ";
            cout<<"unresolved including unprocessed "<<todo.size()-i+pending.size()
                <<" cumulative models/cuts "<<satmodels<<"/"<<sentcuts<<" seconds "<<sec()<<endl;
            if(!pending.empty()){cout<<"first pending ";for(int j=0;j<min(16,int(pending.size()));j++)
                cout<<pending[j].first<<":"<<pending[j].second<<" ";cout<<endl;}
            if(i!=int(todo.size()))break;
            todo.swap(pending);
        }
    }
}
'''
compiler=shutil.which("g++") or shutil.which("clang++")
lib=find_library("z3")
assert compiler and lib
with tempfile.TemporaryDirectory() as td:
    path=os.path.join(td,"global.cpp")
    with open(path,"w") as f:f.write(src)
    exe=os.path.join(td,"global")
    subprocess.run([compiler,"-std=c++17","-O3","-march=native",path,"-o",exe,"-l:"+lib],check=True)
    subprocess.run([exe],input=raw,check=True,timeout=273)
```
