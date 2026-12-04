```python
import os, shutil, subprocess, tempfile
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="lr_conjugate_"))
print("WORK", work, flush=True)
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdlib>
#include <iostream>
#include <map>
#include <unordered_map>
#include <vector>
using namespace std;
using P=vector<int>;
using Key=unsigned long long;
int sizep(const P&a){int s=0;for(int x:a)s+=x;return s;}
int part(const P&a,int i){return i<(int)a.size()?a[i]:0;}
P trim(P a){while(!a.empty()&&!a.back())a.pop_back();return a;}
P rep(const P&a){P b;for(int x:a){b.push_back(x);b.push_back(x);}return b;}
P trans(const P&a){P b;for(int j=1;j<=part(a,0);++j){int k=0;for(int x:a)k+=x>=j;b.push_back(k);}return b;}
P twice(P a){for(int &x:a)x*=2;return a;}
void pp(const P&a){cout<<"(";for(int x:a)cout<<x<<",";cout<<")";}
struct Cell{int r,c,up,right,below;};
struct LR {
    int n,h,m=0,total=0;
    array<Cell,64> cell{};
    array<int,64> val{},used{},want{};
    unordered_map<Key,int> hist;
    bool show=false;
    LR(const P&v,const P&l):n(v.size()),h(n){
        int idx[54][54];for(auto&row:idx)fill(row,row+54,-1);
        for(int r=0;r<n;r++)for(int c=v[r];c>part(l,r);--c){
            int d=r;while(d+1<n&&v[d+1]>=c)++d;
            cell[m]={r,c,r?idx[r-1][c]:-1,idx[r][c+1],d-r};
            idx[r][c]=m++;
        }
    }
    template<bool fixed> void dfs(int k,Key key){
        if(k==m){
            if constexpr(fixed){
                ++total;
                if(show){cout<<" TABLEAU ";for(int r=0;r<n;r++){if(r)cout<<"/";cout<<"[";
                    for(int i=m-1;i>=0;--i)if(cell[i].r==r)cout<<val[i]<<",";
                    cout<<"]";}cout<<"\n";}
            }else{int&q=hist[key];if(q<4)++q;}
            return;
        }
        Cell e=cell[k];
        int lo=e.up<0?1:val[e.up]+1;
        int hi=min(e.r+1,h-e.below);
        if(e.right>=0)hi=min(hi,val[e.right]);
        if constexpr(fixed){
            if(e.right<0){
                // The t-th i must be in a strictly earlier row than the t-th (i+1).
                int rowsleft=n-e.r;
                for(int i=1;i+rowsleft<=h;++i)if(used[i]<want[i+rowsleft])return;
            }
        }
        for(int i=lo;i<=hi;++i){
            if(i>1 && used[i]>=used[i-1])continue;
            if constexpr(fixed){if(used[i]==want[i])continue;}
            ++used[i];val[k]=i;
            if constexpr(fixed){dfs<true>(k+1,0);}else{dfs<false>(k+1,key+(1ULL<<(5*(i-1))));}
            --used[i];
            if constexpr(fixed){if(total>=7)return;}
        }
    }
    int count(const P&mu,bool display=false){
        h=mu.size();show=display;
        if(sizep(mu)!=m)return 0;
        for(int i=1;i<=h;i++)want[i]=mu[i-1];
        dfs<true>(0,0);return total;
    }
};
void partitions(int s,int top,int n,P&pre,vector<P>&out){
    if(n==0){if(s==0)out.push_back(pre);return;}
    for(int x=min(top,s-n+1);x>=1&&x*n>=s;--x){
        pre.push_back(x);partitions(s-x,x,n-1,pre,out);pre.pop_back();
    }
}
long long bins[8]{},ordered[8]{},checks=0,skews=0;
void scan(const P&v,P&l,int r,int rem){
    if(r<(int)v.size()){
        int mx=min(v[r],r?l[r-1]:v[r]);
        for(int x=mx;x>=0;--x){l[r]=x;scan(v,l,r+1,rem-x);}
        return;
    }
    if(rem<3||2*rem>sizep(v))return;
    ++skews;
    P a=trim(l);
    LR base(v,a);base.dfs<false>(0,0);
    for(auto kv:base.hist)if(kv.second==3){
        P b;Key u=kv.first;while(u){b.push_back(u&31);u>>=5;}
        if(2*rem==sizep(v)&&b>a)continue;
        int c=LR(rep(v),rep(a)).count(rep(b));
        ++bins[c];ordered[c]+=a==b?1:2;
        if((bins[5]+bins[6])%1024==1 || (c!=5&&c!=6)){
            P V=trans(v),A=trans(a),B=trans(b);
            int b1=LR(V,A).count(B);
            int b2=LR(twice(V),twice(A)).count(twice(B));
            if(b1!=3||b2!=c){cerr<<"Mismatch in independent conjugate enumeration\n";exit(2);}
            ++checks;
        }
        if(c!=5&&c!=6){
            cout<<"EXCEPTION capped_at_7="<<c<<" source ";pp(a);pp(b);pp(v);
            P V=trans(v),A=trans(a),B=trans(b);
            cout<<" conjugate ";pp(A);pp(B);pp(V);cout<<"\nbase\n";
            LR(V,A).count(B,true);cout<<"stretch two\n";
            LR(twice(V),twice(A)).count(twice(B),true);
            exit(0);
        }
    }
}
void stats(){
    cout<<" unique_hist=";for(int i=0;i<8;i++)if(bins[i])cout<<i<<":"<<bins[i]<<",";
    cout<<" ordered_hist=";for(int i=0;i<8;i++)if(ordered[i])cout<<i<<":"<<ordered[i]<<",";
    cout<<" independent_checks="<<checks<<" skews="<<skews<<"\n"<<flush;
}
int main(int argc,char**argv){
    int start=argc>1?atoi(argv[1]):0,seconds=argc>2?atoi(argv[2]):225,idx=0;
    auto t=chrono::steady_clock::now();
    for(int s=1;s<=26;s++){
        for(int n:{5,6}){
            vector<P> outer;P p;partitions(s,s,n,p,outer);
            for(const P&v:outer)if(v[0]>=9){
                if(idx++<start)continue;
                P l(n);scan(v,l,0,s);
                if(chrono::duration<double>(chrono::steady_clock::now()-t).count()>seconds){
                    cout<<"RESUME "<<idx<<" current_size="<<s;stats();return 0;
                }
            }
        }
        if(s>=16&&idx>start){cout<<"through_size="<<s<<" next_index="<<idx;stats();}
    }
    cout<<"COMPLETE next_index="<<idx;stats();
}
'''
cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
if cc:
    (work / "scan.cc").write_text(src)
    subprocess.run([cc, "-O3", "-std=c++17", str(work/"scan.cc"), "-o", str(work/"scan")], check=True)
    subprocess.run([str(work/"scan"), "0", "225"], check=True)
else:
    print("No C++ compiler; use Python enumeration in next run.")
```
