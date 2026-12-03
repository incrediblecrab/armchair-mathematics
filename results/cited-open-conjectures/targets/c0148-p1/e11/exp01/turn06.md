```python
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from shutil import which

# Exact GMP arithmetic for the same Schur recurrence. Close whole degrees,
# including thin sources, so equal-prefix factorization can be used inductively.
src = r'''
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <tuple>
#include <vector>
using namespace std;
using Z=mpz_class;
using Clock=chrono::steady_clock;
const auto start_time=Clock::now();
double seconds(){return chrono::duration<double>(Clock::now()-start_time).count();}
void require(bool b){if(!b){cerr<<"exactness check failed\n";exit(2);}}
struct P {
    vector<int> a,pre;
    int L=0,gap=0,N=0,A=0,distinct=0;
};
struct Term {int e,h,f,sg;};
struct Edge {int i;vector<Term> ts;};
struct Spec {int f; long k; int sg;};
struct SEdge {int i;vector<Spec> ts;};
bool dominates(const P& x,const P& w){
    if(x.L>w.L || x.a[0]<w.a[0])return false;
    for(int j=1;j<x.L;j++)if(x.pre[j]<w.pre[j])return false;
    return true;
}
bool strict(const P& x,const P& w){
    if(x.L>=w.L)return false;
    for(int j=0;j<x.L;j++)if(x.pre[j]<=w.pre[j])return false;
    return true;
}
vector<Term> entry(const P& w,const P& x){
    int L=w.L,r=L+1;
    array<int,36> left{};
    int nleft=1,right=0;
    for(int j=0;j<L-1;j++){
        int h=w.a[j]+1,a=x.a[j+1],b=x.a[j];
        bool k=a<=h&&h<=b, dr=a<h&&h<=b+1;
        if(!k&&!dr)break;
        left[j+1]=left[j]+(dr?(k?1:r):0);nleft++;
    }
    vector<Term> out;
    for(int i=L-1;i>=0;i--){
        if(i<nleft){
            int z=left[i]+right, F=z/r, f=z%r;
            int e=w.a[i]-i+F;
            require(e>=0&&f<=x.distinct);
            out.push_back({e,F,f,(i+F)%2?-1:1});
        }
        if(i){
            int h=w.a[i],a=x.a[i],b=x.a[i-1];
            bool k=a<=h&&h<=b, dr=a<h&&h<=b+1;
            if(!k&&!dr)break;
            right+=dr?(k?1:r):0;
        }
    }
    return out;
}
void pr(const P& x){
    cout<<"(";
    for(int j=0;j<x.L;j++)cout<<(j?",":"")<<x.a[j];
    cout<<")";
}
struct Degree {
    int n;
    vector<P> p;
    vector<vector<Edge>> rows;
    vector<bool> made;
    map<vector<int>,int> index;
    Degree(int nn):n(nn){
        vector<int>a(n); gen(a,0,n,n);
        rows.resize(p.size());made.resize(p.size(),false);
    }
    void gen(vector<int>&a,int j,int rem,int hi){
        if(rem){
            for(int t=min(rem,hi);t;t--){a[j]=t;gen(a,j+1,rem-t,t);}
            a[j]=0;return;
        }
        P u;u.a=a;u.L=j;u.pre.resize(n);
        partial_sum(a.begin(),a.end(),u.pre.begin());
        for(int i=0;i<j;i++){
            int t=i+1<j?a[i+1]:0;
            u.gap=max(u.gap,a[i]-t);
            u.N+=i*a[i];u.A+=a[i]*(a[i]-1)/2;
            u.distinct+=a[i]>t;
        }
        index[a]=p.size();p.push_back(u);
    }
    void rawrow(int j){
        if(made[j])return;
        for(int i=0;i<j;i++)if(dominates(p[i],p[j])){
            auto ts=entry(p[j],p[i]);
            if(!ts.empty())rows[j].push_back({i,move(ts)});
        }
        made[j]=true;
    }
    bool test(int d){
        int S=p.size();
        vector<int> orbit(S);
        for(auto&u:p){
            vector<int>b=u.a;
            for(int i=0;i<n;i++)b[i]+=d*i;
            sort(b.begin(),b.end());
            for(int i=0;i<n;i++)b[i]-=d*i;
            orbit[index.at(b)]++;
        }
        vector<vector<int>> hooks(S);
        Z maxnorm=1;
        for(int i=0;i<S;i++){
            auto&v=p[i];require((v.gap<=d)==(orbit[i]>0));
            if(!orbit[i])continue;
            Z norm=1;
            for(int k=0;k<v.L;k++)for(int j=1;j<=v.a[k];j++){
                int l=1;
                while(k+l<v.L&&v.a[k+l]>=j)l++;
                int a=v.a[k]-j,h=d*l-a;
                require(h>0);hooks[i].push_back(h);
                norm*=j==1?d:max(d,abs(h-1));
            }
            if(norm>maxnorm)maxnorm=norm;
        }
        Z bound;mpz_fac_ui(bound.get_mpz_t(),n);
        bound*=maxnorm;bound<<=n;
        long B=mpz_sizeinbase(bound.get_mpz_t(),2)+2;
        Z Q=Z(1)<<B;
        vector<Z> powers(1+n*(d+1)),br(1+n*d);
        for(size_t j=0;j<powers.size();j++)powers[j]=Z(1)<<(B*j);
        for(size_t j=1;j<br.size();j++)br[j]=br[j-1]+powers[j-1];
        vector<Z> eig(S);
        for(int i=0;i<S;i++)for(int j=0;j<n;j++)eig[i]+=powers[p[i].a[j]+d*j];
        vector<vector<SEdge>> sr(S);
        vector<bool> done(S,false);
        auto specrow=[&](int j){
            if(done[j])return;
            rawrow(j);
            for(auto&ed:rows[j]){
                map<pair<int,int>,int> mp;
                for(auto&t:ed.ts)mp[{t.e+d*t.h,t.f}]+=t.sg;
                vector<Spec> ts;
                for(auto& [key,sg]:mp)if(sg)ts.push_back({key.second,B*key.first,sg});
                if(!ts.empty())sr[j].push_back({ed.i,move(ts)});
            }
            done[j]=true;
        };
        long long roots=0,irreducible=0,wide=0,zeros=0,support=0;
        int deepest=0,maxlen=0;
        Z den,rhs,tmp,check;
        for(int root=0;root<S;root++)if(orbit[root]){
            if(seconds()>267){
                cout<<"incomplete degree excluded n="<<n<<" d="<<d
                    <<" finished_sources="<<roots<<" strict="<<irreducible<<endl;
                return false;
            }
            roots++;
            auto&v=p[root];
            int H=d*(n+v.N),D=H+v.A-n,offset=H;
            Z diag=1,mask=0;
            for(int h:hooks[root]){diag*=br[h];offset-=h;}
            require(offset>=0);diag<<=B*offset;
            for(int j=0;j<=D;j++)mpz_setbit(mask.get_mpz_t(),B*j+B-1);
            vector<vector<Z>> val(S);
            for(int j=root;j<S;j++)if(dominates(v,p[j])){
                auto&w=p[j]; support+=orbit[root];
                auto&f=val[j];f.resize(1+w.distinct);
                Z&s=f[0];
                if(j==root)s=diag;
                else{
                    specrow(j);
                    rhs=0;
                    for(auto&ed:sr[j]){
                        auto&old=val[ed.i];if(old.empty())continue;
                        for(auto&t:ed.ts){
                            mpz_mul_2exp(tmp.get_mpz_t(),old[t.f].get_mpz_t(),t.k);
                            if(t.sg==1)rhs+=tmp;
                            else if(t.sg==-1)rhs-=tmp;
                            else mpz_addmul_si_compat(rhs,tmp,t.sg);
                        }
                    }
                    den=eig[root]-eig[j];require(den!=0);
                    mpz_divexact(s.get_mpz_t(),rhs.get_mpz_t(),den.get_mpz_t());
                    check=s*den;require(check==rhs);
                }
                for(int k=1;k<=w.distinct;k++)f[k]=f[k-1]-(f[k-1]<<(B*(d+1)));
                if(n==4&&v.a[0]==3&&v.L==2&&w.a[0]==2&&w.L==2){
                    Z exp=br[d]*br[d]*br[d+1]*br[2*d-2];
                    exp<<=B*(H+2-5*d);require(s==exp);
                }
                if(!strict(v,w))continue;
                irreducible++;wide+=(v.a[0]>=5&&v.L>=4);
                deepest=max(deepest,w.N-v.N);maxlen=max(maxlen,w.L);
                if(s==0){zeros++;continue;}
                require(mpz_sizeinbase(s.get_mpz_t(),2)<=static_cast<unsigned long>(B*(D+1)));
                mpz_and(tmp.get_mpz_t(),s.get_mpz_t(),mask.get_mpz_t());
                if(s<0||tmp!=0){
                    Z z=s,c;
                    for(int e=0;z!=0;e++){
                        mpz_fdiv_r_2exp(c.get_mpz_t(),z.get_mpz_t(),B);
                        if(c>=Q/2)c-=Q;
                        if(c<0){
                            cout<<"CANDIDATE for independent generic verification: ";
                            pr(v);cout<<" ";pr(w);cout<<" d="<<d<<" exponent="<<e-H<<" coefficient="<<c<<endl;
                            exit(4);
                        }
                        z-=c;z>>=B;
                    }
                    require(false);
                }
            }
        }
        if(n==23&&d==2)require(wide==36292);
        cout<<n<<" "<<d<<" "<<roots<<" "<<irreducible<<" "<<wide<<" "<<zeros
            <<" "<<support<<" "<<(1LL*S*S-support)<<" "<<deepest<<" "<<maxlen<<endl;
        return true;
    }
    static void mpz_addmul_si_compat(Z&a,const Z&b,int k){
        if(k>0)mpz_addmul_ui(a.get_mpz_t(),b.get_mpz_t(),k);
        else mpz_submul_ui(a.get_mpz_t(),b.get_mpz_t(),-k);
    }
};
int main(){
    vector<int> sizes={4,23};
    for(int n=1;n<=30;n++)if(n!=4&&n!=23)sizes.push_back(n);
    for(int n:sizes){
        Degree degree(n);
        for(int d:{2,3,4})if(!degree.test(d))return 0;
    }
}
'''
with TemporaryDirectory() as tmp:
    exe = str(Path(tmp) / 'strict_search')
    cc = which('g++') or which('clang++')
    if not cc:
        print("No native C++ compiler; no additional search performed.")
    else:
        build = run([cc,'-O3','-std=c++17','-x','c++','-','-o',exe,'-lgmpxx','-lgmp'],
                    input=src, text=True, capture_output=True)
        if build.returncode:
            print("GMP build unavailable:", build.stderr[:1500])
        else:
            ans = run([exe], capture_output=True, text=True, timeout=278)
            print("n d representatives strict width>=5_and_length>=4 zeros sorted_support outside maxdist maxlength")
            print(ans.stdout, end='')
            if ans.returncode:
                print("exit", ans.returncode, ans.stderr[:1500])
            rows = [list(map(int,l.split())) for l in ans.stdout.splitlines()
                    if l and l[0].isdigit()]
            for d in (2,3,4):
                sel = {r[0]:r for r in rows if r[1]==d}
                top = 0
                while top+1 in sel:
                    top += 1
                print("d", d, "complete consecutively through", top,
                      "totals (strict,zero,sorted support,outside):",
                      [sum(sel[n][j] for n in range(1,top+1)) for j in (3,5,6,7)])
```
