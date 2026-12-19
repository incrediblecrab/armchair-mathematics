```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

ns = [8205,8213,8200,8199,8202,8212,8201,8204,8198,8194,8196,8203,
      8215,8195,8197,8217,8206,8214,8216,8207,8225,8224,8241,8226,
      8240,8227,8250,8228,8229,8251,8249,8255,8248,8254,8267,8246]

# Partition by the FIRST nonzero folded coordinate, not by support size.
# The difference search is necessary for every asymmetric profile.
# The binary search handles the entire D=0 branch, with F(0)=0.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <memory>
#include <utility>
#include <vector>
#include <boost/multiprecision/cpp_int.hpp>
using namespace std;
using boost::multiprecision::cpp_int;
using UV=array<int,2>;
using Clock=chrono::steady_clock;
int mod(long long a,int p){return (a%=p)<0?a+p:a;}
bool prime(int p){if(p<2)return false;for(int i=2;i*i<=p;i++)if(p%i==0)return false;return true;}
struct Block{
    int split;
    vector<UV> L;
    vector<pair<int,int>> R;
};
struct Layer{
    int p,h,begin;
    vector<UV> w;
    shared_ptr<Block> block;
};
struct Search{
    int n,m,base,j0;
    bool diff;
    vector<Layer> layers;
    vector<pair<int,int>> nz;
    vector<pair<int,int>> witness;
    vector<cpp_int> binom;
    long long budget,leaves=0;
    Clock::time_point deadline;

    Search(int n_,bool d):n(n_),m((n-int(d&&n%2==0)*2)/2),
        base(d?3:2),j0(((n%2)!=int(d))?1:0),diff(d){
        int begin=0;
        auto add=[&](int p,int h,bool actual){
            if(h<begin)return;
            Layer l{p,h,begin,{},nullptr};
            vector<int> inv(h+2,1);
            for(int i=2;i<=h+1;i++)inv[i]=p-(long long)(p/i)*inv[p%i]%p;
            int w=1;
            for(int k=0;k<=h;k++){
                int x=mod(2*k-n,p);
                int y=mod((long long)w*(j0?x:1),p);
                if(!diff&&2*k!=n)y=mod(2*y,p);
                l.w.push_back({y,mod((long long)y*x%p*x,p)});
                w=mod(-(long long)w*((actual?n:h)-k)%p*inv[k+1],p);
            }
            layers.push_back(move(l));begin=h+1;
        };
        for(int p=n;p>n/2;p--)if(prime(p)&&n-p<=m)add(p,n-p,false);
        add(12289,m,true);
        binom.emplace_back(1);
        for(int k=0;k<m;k++)binom.push_back(binom.back()*(n-k)/(k+1));
    }
    vector<UV> half(const Layer& l,int a,int b){
        vector<UV> v{{0,0}};
        for(int k=a;k<b;k++){
            int t=v.size();v.resize(t*base);
            for(int j=0;j<t;j++)for(int digit=1;digit<base;digit++){
                int s=digit==1?1:-1;
                v[digit*t+j]={mod(v[j][0]+s*l.w[k][0],l.p),
                              mod(v[j][1]+s*l.w[k][1],l.p)};
            }
        }
        return v;
    }
    shared_ptr<Block> makeblock(Layer& l,int a){
        if(a==l.begin&&l.block)return l.block;
        int g=l.h+1-a;
        if(g>(diff?20:34))return nullptr;
        auto b=make_shared<Block>();
        int right=g<=(diff?6:9)?g:(g+1)/2;
        b->split=l.h+1-right;
        b->L=half(l,a,b->split);
        auto r=half(l,b->split,l.h+1);
        for(int i=0;i<(int)r.size();i++)b->R.emplace_back(r[i][0]*l.p+r[i][1],i);
        sort(b->R.begin(),b->R.end());
        if(a==l.begin)l.block=b;
        return b;
    }
    void append(int k,int code){
        while(code){
            int d=code%base;code/=base;
            if(d)nz.emplace_back(k,d==1?1:-1);
            k++;
        }
    }
    bool exact(){
        leaves++;
        cpp_int v=0,w=0;
        for(auto [k,d]:nz){
            int x=2*k-n;
            cpp_int t=binom[k]*((k%2)?-d:d);
            if(j0)t*=x;
            if(!diff&&2*k!=n)t*=2;
            v+=t;w+=t*x*x;
        }
        if(v!=0||w!=0)return false;
        witness=nz;return true;
    }
    // Return 0 only for exhaustive failure; 2 means incomplete.
    int dfs(int li,int a){
        if(li==(int)layers.size())return exact()?1:0;
        if(budget<=0||Clock::now()>=deadline)return 2;
        Layer& l=layers[li];
        auto b=makeblock(l,a);
        if(!b)return 2;
        int x=0,y=0;
        for(auto [k,d]:nz){
            x=mod(x-d*l.w[k][0],l.p);y=mod(y-d*l.w[k][1],l.p);
        }
        int status=0;
        for(int i=0;i<(int)b->L.size();i++){
            if(--budget<=0||((i&2047)==0&&Clock::now()>=deadline))return 2;
            auto [u,v]=b->L[i];
            int want=mod(x-u,l.p)*l.p+mod(y-v,l.p);
            auto it=lower_bound(b->R.begin(),b->R.end(),make_pair(want,-1));
            for(;it!=b->R.end()&&it->first==want;it++){
                int old=nz.size();
                append(a,i);append(b->split,it->second);
                int r=dfs(li+1,l.h+1);
                nz.resize(old);
                if(r==1)return 1;
                if(r==2){
                    status=2;
                    if(budget<=0||Clock::now()>=deadline)return 2;
                }
            }
        }
        return status;
    }
    void run(){
        int excluded=0,unknown=0,found=0;
        vector<int> unresolved;
        for(int li=0;li<(int)layers.size();li++){
            auto& l=layers[li];
            for(int a=max(l.begin,int(!diff));a<=l.h;a++){
                nz={{a,1}};
                budget=350000;
                deadline=Clock::now()+chrono::milliseconds(65);
                int r=dfs(li,a+1);
                if(r==0)excluded++;
                if(r==2){unknown++;unresolved.push_back(a);}
                if(r==1){
                    found++;
                    cout<<(diff?"two-moment D witness":"FOUR-MOMENT PROFILE")<<" n="<<n<<" first="<<a<<" folded:";
                    for(auto [k,d]:witness)cout<<" "<<k<<":"<<d;
                    cout<<endl;
                    if(!diff){
                        vector<int> support;
                        for(auto [k,d]:witness){
                            support.push_back(k);
                            if(2*k!=n)support.push_back(n-k);
                        }
                        sort(support.begin(),support.end());
                        cout<<"support";for(auto k:support)cout<<" "<<k;cout<<endl;
                        for(int j=0;j<=n;j++){
                            cpp_int M=0;
                            for(auto k:support){
                                cpp_int t=binom[min(k,n-k)]*((k%2)?-1:1);
                                for(int u=0;u<j;u++)t*=k;
                                M+=t;
                            }
                            if(M!=0){cout<<"first nonzero M_"<<j<<" = "<<M<<endl;break;}
                            assert(j>=0);
                        }
                    }
                    break;
                }
            }
            if(found)break;
        }
        cout<<n<<(diff?" difference":" symmetric")<<" first-coordinates excluded "<<excluded
            <<" unresolved "<<unknown<<" exact-witness "<<found<<" integer leaves "<<leaves<<" first unknowns";
        for(int i=0;i<min(16,(int)unresolved.size());i++)cout<<" "<<unresolved[i];
        cout<<endl;
    }
};
int main(){
    int n,d;
    while(cin>>n>>d){Search s(n,d);s.run();}
}
'''
with TemporaryDirectory() as td:
    path=Path(td)/"solve.cpp"
    path.write_text(src)
    exe=str(Path(td)/"solve")
    subprocess.run(["g++","-std=c++17","-O3",str(path),"-o",exe],check=True)
    jobs=[(n,0) for n in ns]+[(n,1) for n in (8205,8213,8194,8248)]
    subprocess.run([exe],input="".join(f"{n} {d}\n" for n,d in jobs),text=True,check=True)
```
