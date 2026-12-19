```python
import itertools, shutil, subprocess, tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using A=array<int,12>;
using P=array<int,12>;
vector<P> perms;
bool qsum(const A&m,int q){
    int h=q/2;
    for(int i=0;i<4;i++)
        if(m[3*i]/h+m[3*i+1]/h+m[3*i+2]/h>=2) return true;
    for(int c=0;c<3;c++) for(int d=c;d<3;d++){
        if(c==d){
            if(min(m[6+c],m[9+c])>=h) return true;
        }else if(min(m[6+c],m[9+d])+min(m[6+d],m[9+c])>=h) return true;
    }
    return false;
}
int ceildiv(int a,int b){return a>=0?(a+b-1)/b:a/b;}
int floordiv(int a,int b){return -ceildiv(-a,b);}
bool three(const A&m,int q){
    int cap[16][3]={}, h=q/2;
    for(int s=1;s<16;s++){
        int i=__builtin_ctz(s);
        for(int c=0;c<3;c++)cap[s][c]=cap[s&(s-1)][c]+m[3*i+c];
    }
    const int slope[4]={2,-2,-1,1};
    for(int v=0;v<=6;v++)for(int w=0;v+w<=6;w++){
        int C[3]={(6-v-w)*h,v*h,w*h}, upper[16]={};
        if(C[0]>cap[15][0]||C[1]>cap[15][1]||C[2]>cap[15][2])continue;
        for(int s=1;s<15;s++)for(int c=0;c<3;c++)upper[s]+=min(C[c],cap[s][c]);
        for(int j=0;j<=3;j++)for(int b=0;b<=6;b++){
            int base[4]={(3-j-b)*q,b*q,j*q,0};
            int lo=0,hi=j*q;
            auto cut=[&](int a,int rhs){
                if(a>0)hi=min(hi,floordiv(rhs,a));
                else if(a<0)lo=max(lo,ceildiv(-rhs,-a));
                else if(rhs<0)hi=-1;
            };
            for(int i=0;i<4&&lo<=hi;i++)cut(-slope[i],base[i]);
            for(int s=1;s<15&&lo<=hi;s++){
                int a=0,z=0;
                for(int i=0;i<4;i++)if(s>>i&1){a+=slope[i];z+=base[i];}
                cut(a,upper[s]-z);
            }
            if(lo<=hi)return true;
        }
    }
    return false;
}
struct Node{A m;int sum,stab;};
int main(){
    array<int,3> c={0,1,2};
    do{for(int flip=0;flip<2;flip++){
        P p;for(int i=0;i<4;i++)for(int t=0;t<3;t++)
            p[3*i+t]=3*(i^flip)+c[t];
        perms.push_back(p);
    }}while(next_permutation(c.begin(),c.end()));
    vector<vector<pair<int,int>>> orbit(4096);
    auto masks=[&](int stab)->const vector<pair<int,int>>&{
        auto &out=orbit[stab];
        if(!out.empty())return out;
        for(int bits=0;bits<4096;bits++){
            bool keep=true;int eq=0;
            for(int k=0;k<12&&keep;k++)if(stab>>k&1){
                int alt=0;for(int e=0;e<12;e++)alt|=((bits>>perms[k][e])&1)<<e;
                if(alt<bits)keep=false;
                if(alt==bits)eq|=1<<k;
            }
            if(keep)out.push_back({bits,eq});
        }
        return out;
    };
    vector<Node> prev={Node{A{},0,4095}};
    auto start=chrono::steady_clock::now();
    for(int q=2;q<=128;q*=2){
        vector<Node> next;map<int,long long> hist;
        int target=6*q-11;
        for(size_t n=0;n<prev.size();n++){
            auto &parent=prev[n];
            if(2*parent.sum+12<target)continue;
            for(auto [bits,stab]:masks(parent.stab)){
                int sum=2*parent.sum+__builtin_popcount((unsigned)bits);
                if(sum<target)continue;
                A m;for(int i=0;i<12;i++)m[i]=2*parent.m[i]+((bits>>i)&1);
                if(qsum(m,q)||three(m,q))continue;
                hist[sum]++; next.push_back({m,sum,stab});
                if(q>=16&&sum>=6*q-4){
                    cout<<"CANDIDATE "<<q<<" total "<<sum<<":";
                    for(int x:m)cout<<" "<<x;
                    cout<<endl;return 0;
                }
            }
            if(next.size()>1800000 || chrono::duration<double>(chrono::steady_clock::now()-start).count()>215){
                cout<<"incomplete q="<<q<<" parents done "<<n+1<<"/"<<prev.size()
                    <<" surviving orbits "<<next.size()<<endl;return 0;
            }
        }
        cout<<"q="<<q<<" complete orbit histogram (length: count), cutoff "<<target<<":";
        for(auto [s,f]:hist)cout<<" "<<s<<":"<<f;
        cout<<endl;
        if(next.empty()){cout<<"empty frontier; all larger dyadic q excluded by flooring"<<endl;break;}
        prev.swap(next);
    }
}
'''
compiler = shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
if compiler:
    with tempfile.TemporaryDirectory() as d:
        path = Path(d)
        (path/"grid.cpp").write_text(src)
        subprocess.run([compiler, "-O3", "-std=c++17", str(path/"grid.cpp"), "-o", str(path/"grid")], check=True)
        subprocess.run([str(path/"grid")], check=True, timeout=250)
else:
    print("No C++ compiler. Use NumPy batch implementation on the next turn.")
```
