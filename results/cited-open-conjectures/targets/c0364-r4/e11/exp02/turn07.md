```python
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

# Target the portion not covered by the |B|<=23 census: both straight
# blocks have size >=24, q,d>=4, and at least two columns cross the seam.
# Count endpoints by LR words. For the mixed count use a different
# recursion: remove successively the horizontal strips of each letter,
# largest first, checking the lattice condition between adjacent strips.
src = r'''
#include <algorithm>
#include <chrono>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>
using namespace std;
using V=vector<int>;
using H=map<V,int>;
using LL=long long;
int sum(const V& x){return accumulate(x.begin(),x.end(),0);}
void show(const V& x){cout<<"(";for(auto a:x)cout<<a<<",";cout<<")";}
auto start=chrono::steady_clock::now();
double sec(){return chrono::duration<double>(chrono::steady_clock::now()-start).count();}

H endpoints(const V& D,const V& I){
    int n=D.size(),k=0;
    vector<V> id(n,V(D[0]+1,-1));
    V up,rt,row;
    for(int i=0;i<n;i++)for(int j=D[i];j>I[i];j--){
        up.push_back(i?id[i-1][j]:-1);
        rt.push_back(j<D[i]?k-1:-1);
        row.push_back(i);id[i][j]=k++;
    }
    V word(k),used(n);H out;
    auto rec=[&](auto&& self,int t)->void{
        if(t==k){
            V b=used;while(!b.empty()&&!b.back())b.pop_back();
            if(b.size()>2){int& m=out[b];m=min(3,m+1);}
            return;
        }
        int lo=up[t]<0?0:word[up[t]]+1, hi=rt[t]<0?row[t]:word[rt[t]];
        for(int x=lo;x<=hi;x++){
            if(x && used[x]==used[x-1])continue;
            word[t]=x;++used[x];self(self,t+1);--used[x];
        }
    };
    rec(rec,0);return out;
}

struct Strips{
    const V &I,&B;
    int n,ans=0,cap;
    Strips(const V& D,const V& I,const V& B,int cap=3):I(I),B(B),n(I.size()),cap(cap){
        strip(D,V(n),int(B.size())-1);
    }
    void strip(const V& D,const V& high,int j){
        if(!j){
            int above=0,h=0;
            for(int i=0;i<n;i++){
                if(i+1<n && I[i]<D[i+1])return;
                h+=high[i];if(above<h)return;
                above+=D[i]-I[i];
            }
            if(above==B[0])++ans;
            return;
        }
        V lo(n),hi(n),suf(n+1),mins(n+1),X(n),rem(n);
        for(int i=n;i-->0;){
            hi[i]=D[i]-max(I[i],i+1<n?D[i+1]:0);
            // After this strip, at most j boxes can remain in any column.
            // In particular the first i-j rows' inner boundary limits row i.
            lo[i]=i>=j?max(0,D[i]-I[i-j]):0;
            if(hi[i]<lo[i])return;
            suf[i]=suf[i+1]+hi[i];mins[i]=mins[i+1]+lo[i];
        }
        if(B[j]>suf[0] || B[j]<mins[0])return;
        auto fill=[&](auto&& self,int i,int left,int h)->void{
            if(i==n){strip(X,rem,j-1);return;}
            h+=high[i];
            // Every larger letter up to and including row i must be
            // matched by this letter in a strictly earlier row.
            if(B[j]-left<h)return;
            int a=max(lo[i],left-suf[i+1]),b=min(hi[i],left-mins[i+1]);
            for(int t=a;t<=b && ans<cap;t++){
                X[i]=D[i]-t;rem[i]=t;
                self(self,i+1,left-t,h);
            }
        };
        fill(fill,0,B[j],0);
    }
};
void parts(int left,int mx,V& cur,vector<V>& out){
    if(!left){out.push_back(cur);return;}
    for(int x=min(mx,left);x;x--){cur.push_back(x);parts(left-x,x,cur,out);cur.pop_back();}
}

int main(){
    vector<vector<V>> ps(43);
    for(int k=1;k<=40;k++){V v;parts(k,k,v,ps[k]);}
    for(int size=24;size<=40;size++){
        LL cases=0,common=0,hits[2]={},audit=0;
        auto log=[&](const char* status){
            cout<<status<<" |B|="<<size<<" cases="<<cases<<" common="<<common
                <<" hits(1:2,2:1)="<<hits[0]<<","<<hits[1]<<" endpoint_rechecks="<<audit
                <<" seconds="<<int(sec())<<endl;
        };
        for(int k=1;k<=size;k++)for(const V& U:ps[k]){
            int q=U.size();
            if(q<4 || q>6 || U.back()<2)continue;
            for(const V& v:ps[size+1-k]){
                if(v.size()<3 || v[0]<6)continue;
                for(int s=2;s<=min(U.back(),v[0]-4);s++){
                    if(sec()>242){log("PARTIAL");return 0;}
                    int d=v[0]-s;
                    V D=U;for(int& x:D)x+=d;
                    D.insert(D.end(),v.begin(),v.end());
                    int n=D.size(),u=D[0];
                    if(n*u-sum(D)<24)continue;
                    V P(n),Q(n);fill(P.begin(),P.begin()+q,d);Q=P;++P[0];++Q[q];
                    V T=D,W=P;for(int i=0;i<n;i++){T[i]*=2;W[i]+=Q[i];}
                    H a=endpoints(D,P),b=endpoints(D,Q);++cases;
                    for(auto& [B,e]:a){
                        auto it=b.find(B);if(it==b.end())continue;
                        int f=it->second;++common;
                        if(e+f!=3)continue;
                        if((hits[0]+hits[1])%97==0){
                            if(Strips(D,P,B).ans!=e || Strips(D,Q,B).ans!=f){
                                cout<<"ENDPOINT AUDIT FAILED"<<endl;return 1;
                            }
                            audit+=2;
                        }
                        V twice=B;for(int& x:twice)x*=2;
                        int L=Strips(T,W,twice).ans;
                        if(L!=2){
                            int exact=Strips(T,W,twice,2147483647).ans;
                            V A;for(auto i=D.rbegin();i!=D.rend();i++)if(*i<u)A.push_back(u-*i);
                            V tau(n,u-d);fill(tau.begin(),tau.begin()+n-q,u);
                            V inner(A.size(),B[0]+1),outer=A;
                            for(int& x:outer)x+=B[0]+1;
                            inner.push_back(B[0]);inner.resize(A.size()+1+B.size());
                            outer.push_back(B[0]+1);outer.insert(outer.end(),B.begin(),B.end());
                            cout<<"EXCEPTION endpoints="<<e<<","<<f<<" L="<<exact<<" A=";show(A);
                            cout<<" B=";show(B);cout<<" tau=";show(tau);cout<<" inner=";show(inner);
                            cout<<" outer=";show(outer);
                            for(int M=1;M<=2;M++){
                                V l=inner,m=tau,o=outer;
                                for(auto& x:l)x*=M;for(auto& x:m)x*=M;for(auto& x:o)x*=M;
                                cout<<" H("<<M<<")="<<Strips(o,l,m,2147483647).ans;
                            }
                            cout<<endl;return 0;
                        }
                        ++hits[e-1];
                    }
                }
            }
        }
        log("COMPLETE");
    }
}
'''
with TemporaryDirectory() as td:
    path = Path(td)
    (path / "seam.cpp").write_text(src)
    subprocess.run(["g++", "-std=c++17", "-O3", str(path / "seam.cpp"),
                    "-o", str(path / "seam")], check=True)
    subprocess.run([str(path / "seam")], check=True, timeout=278)
```
